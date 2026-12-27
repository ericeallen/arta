# 9 Soundness

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. The theorem statements come from `Soundness.lean` and `Metatheory.lean` in the private
metatheory at commit 3736ceef6, with the corrected Marks hypotheses of Appendix C. The printer
at that commit has no theorem output, so each statement here is transcribed by hand as a rule in the notation of
Chapter 5. The statement of the named Lean theorem governs. The comments are written by hand.*

Chapters 5 and 6 say when a proof is accepted. This chapter states what an acceptance guarantees,
and what the guarantee rests on. Two theorems are proved in Lean. Under the hypotheses below,
T1⁺ gives the assembled term the derivation's goal as its type in the verifier. T2, the outline
theorem, locates at each position a subterm proving that position's goal in its context. Every
reason is met, every continuation uses what it must and every closer stays within its bounds.
Section 9.3 distinguishes the checker's typing from the verifier's. The kernel makes a separate
check (§9.4).

## 9.1 Hypotheses

The theorems are stated for an arbitrary source checker J, verifier H, language L, signature Σ
and universe context U. J and H are any judgments and any verifier that satisfy the clauses of
Judgments and Host (Appendix C); the stronger contracts FullJudgments and FullHost are not
assumed. A derivation is one of Chapter 5, whose premises consult J. Two hypotheses relate the
parameters:

- **Sound J H** (Appendix C, Sound): in a well-formed signature, the checker's typing and
  conversion imply the verifier's, and every term the verifier types is convertible with the
  weak-head form that a rule exposed.
- **Setup H L Σ U** (Appendix C, Setup): Σ is well formed and closed, declares the rule and host
  constants of [Chapter 3, §3.6](3-abstract-syntax.md#36-rule-and-host-constants) at every universe level in scope, and contains the language's core and
  the theories of its closers.

A judgment is *valid* when its context is a well-formed telescope and its goal is a proposition
(Valid). Each theorem also requires, in the verifier, that the root's context be a well-formed
telescope and that its expected type be a proposition or, for a justification, an argument or a
component, a type. In Lean, an Interpretation packages H, J, Sound J H and the well-formedness of
Σ.

## 9.2 T1⁺

T1⁺ has six clauses, one for each derivation judgment and one for the validity of a proof's
immediate premises. The first is printed in full.

(T1⁺(P)) A proof of G assembles a host term of type G.

```text
sound   Sound J H
setup   Setup H L Σ U
wf   H ⟦WFtel(Σ; U; Γ)⟧
goal   H ⟦Σ; U; Γ ⊢ G : Prop⟧
derivation   Γ ⊢ p ⇐ G ⇝ e
──────────────────────────────
H ⟦Σ; U; Γ ⊢ e : G⟧
```

The other clauses share the premises sound, setup and wf. They differ in the judgment derived, in
what the goal premise requires of its expected type, and in the conclusion. Every typing in the
table is the verifier's, in Σ; U; Γ:

| Clause | Lean theorem | Derived judgment | Expected type | Conclusion |
|---|---|---|---|---|
| (P) | T1_P | Γ ⊢ p ⇐ G ⇝ e | G : Prop | e : G |
| (O) | T1_O | Γ ⊢ₒ R ; J ⇐ ψ ⇝ e | ψ : Prop | e : ψ |
| (J) | T1_J | Γ ⊢ⱼ j ⇐ ψ ⇝ e | ψ : Sort u | e : ψ |
| (A) | T1_A | Γ ⊢ₐ a ⇐ A ⇝ e | A : Sort u | e : A |
| (B) | T1_component | Γ ⊢ᵦ b ⇐ A ⇝ e | A : Sort u | e : A |
| (I) | T1_I | Γ ⊢ p ⇐ G ⇝ e | G : Prop | each immediate premise of its last rule is valid |

A rule's immediate premises are its proof and obligation premises: the block of O-Block; the
obligation and the continuation of Have, Suffices and Choose; the obligation of Show; the
continuation of Let, Suppose, Take and LetDef; every part of Split; and the side obligation and
every arm of Cases (ImmediateValidity). (I) states their validity for the last rule of a proof, and
the induction behind it states it for O-Block as well.

**Comments.**

**One induction.** All six clauses are corollaries of one theorem, `simultaneous`, proved by
induction over the derivation family of Chapter 5. It concludes, for every derivation, the typing of
its assembled term and the validity of its immediate premises. Each case establishes that its
premises are valid before it applies their induction hypotheses, because a premise's context and
goal are built by the rule (a telescope extended by a fact, a product opened at a variable, a field
instantiated at earlier values), and a hypothesis applies only to a valid judgment.

**From the checker to the verifier.** The premises of a derivation are the source checker's
judgments, and the conclusions are the verifier's. Sound is the only bridge between the two: each
typing or conversion premise that a case uses passes to the verifier by preservation or agreement,
and each weak-head exposure by Sound's exposure clause. A reading at an expected type is typed by
H6_expected, or by its own premise if it is supplied, and then carried over by preservation. So
T1⁺ asks nothing more of the checker than Sound: a checker that refuses too much cannot falsify it,
and neither can a reader that reads a formula other than as its author meant it.

**Data as well as proofs.** (J), (A) and (B) hold at any sort. A justification may assemble a term
of any type, and an argument or a component may be data, as A-Hole supplies. Only a proof or an
obligation requires a proposition.

**Closers and the order of Σ.** J-Closer's case is the one that uses the signature-order clauses
of Appendix C. The closer's term is typed in a restricted signature, a closed subsequence of Σ in
declaration order; X4 makes that signature well formed, Sound carries the typing to the verifier
there, H2_sigType extends it to Σ, and H2_type extends the restricted telescope to Γ. Chapter 7
says how a book's declarations give Σ that order.

## 9.3 T2

T2 is stated over the positions of a derivation. A *position* is the root, or a position followed
by one immediate premise of its node, as (I) lists them. It reaches a *node*: a judgment with its
context Γπ, its goal Gπ and its term eπ, together with the judgment's derivation. Each rule places
its premises' terms at literal positions in its own ([Chapter 5, §5.1](5-sentences.md#51-judgments)), so each step from a node to a
premise passes through a one-hole context of the node's term (Appendix D, TermContext). The steps'
contexts compose into the position's *location* in the root term, and the binders they cross are
its *binders*.

(T2) At every position of an accepted proof, the subterm at its location proves its goal, its
reason is met, its continuation uses what it must, and every closer it owns stays within its
bounds.

```text
interpretation   Sound J H, and Σ is well formed in H
setup   Setup H L Σ U
wf   H ⟦WFtel(Σ; U; Γ)⟧
proposition   H ⟦Σ; U; Γ ⊢ G : Prop⟧
derivation   Γ ⊢ p ⇐ G ⇝ e
─────────────────────────────────────────────────────────────
(a), (b) and (c) hold at every position of derivation, in H
```

This is the theorem verifiedOutline. At a position π whose node has context Γπ, goal Gπ and term
eπ, its three conclusions are these.

**(a) The position is sound** (PositionSound, T2_a). Five assertions hold, each for the verifier's
typing: (*i*) Γπ is well formed; (*ii*) Gπ is a proposition in Σ; U; Γπ; (*iii*) with equation
marks erased, Γπ is Γ followed by π's binders; (*iv*) the subterm of e at π's location, with
its loose bound variables opened at the names of π's binders, is eπ; and (*v*) eπ has type Gπ in
Σ; U; Γπ.

**(b) Reasons are met and continuations use their facts** (ReasonMet, ContinuationUsed, T2_b). If
the node is an obligation for the reason R, then R is met by eπ in Σ; U; Γπ (Language.met). If its
rule is Have, the continuation's term meets HaveMode.Met (Figure 5.5). If it is Choose, the
continuation's term uses x or h. When Cases has targets, some arm's term uses a hypothesis that
E declares (Figure 5.7).

**(c) Closers stay within their bounds** (CloserBounds, T2_c). Let the node be an obligation whose
justification calls a closer κ[ts], at its top or nested in its arguments and components. Let eκ be
the call's term and ψ the call's own goal: Gπ for a call at the top, and for a nested one the type
that its argument or component must have. K, the restricted telescope Γ″ and the bracketed results
are as CloserInstance defines them (Appendix D). Then (*i*) every fact of Γπ that occurs in eκ is in
K or is *carried*, kept in Γ″ because ψ or another kept entry mentions it; (*ii*) every result that
occurs in eκ is in the closure of the bracketed results, in the closure of Σ₀ and the constants that
ψ and Γ″ mention, or in the closure of κ's theory; (*iii*) eκ uses every fact in K; and (*iv*) eκ
uses every bracketed result.

**Comments.**

**Two forms.** The theorem named T2 states (a), (b) and (c) in the checker's own typing, under
three hypotheses: that typing is scoped, so that a typed term has no loose bound variable, its free
names are in its telescope and its constants in its signature (Scoping); it satisfies (P), (O) and
(I) (SoundnessStatement); and the root's context is a well-formed telescope whose equation marks
name earlier definitions (Judgments.RootContext), with a goal that is a proposition. verifiedOutline
instantiates the same outline argument at the verifier. There T1⁺ supplies the three node laws, H1
supplies scoping, and X4 with Sound scopes each closer's term in its restricted signature, so
verifiedOutline needs no hypothesis beyond T1⁺'s.

**What each clause adds.** (a) attaches every node to a literal subterm of the assembled term, and
says that the subterm proves the node's goal in the node's context. A reader of an accepted proof
may therefore take each sentence's claim as proved at its own place, with the facts in scope there.
(b) is read off the premises of the rules and needs no hypothesis: in Lean, T2_b takes none. (c)
bounds a closer from both sides, as J-Closer's premises do, at every position of the proof and not
only at the root. An obligation owns the calls in its justification but not those in a block, which
the block's own obligations own, so the bounds are always those of the obligation that wrote the
call.

**Positions, not sentences.** T2 speaks of the positions of a core derivation. A surface sentence
becomes one or more core positions through its translation (Chapter 6), such as a chain's links or
a kept fact, and T2 holds at each of them. Given a translation and a derivation of its core
proof, T1⁺ and the verifier form of T2 apply under the same hypotheses. The private mechanization of
Chapter 6 at commit ceb2e8af3, later than this edition's pin, states that corollary as
Translates.sound.

## 9.4 What the theorems rest on

**Hypotheses.** T1⁺ and verifiedOutline assume Judgments, Host, Sound and Setup. The checker
form of T2 has the separate hypotheses of §9.3. The metatheory declares no axiom and contains
no sorry. Its build treats every warning as an error. In the private metatheory, `Audit.lean`
prints the axiom dependencies of T1⁺ and the theorem named T2. The example in
`ArtaHostTest/Witness.lean` also prints those of `verifiedOutline`.

**A host exists.** The metatheory builds a host that checks scope. In a good signature and
context it assigns every well-scoped term every well-scoped type and equates any two well-scoped
terms. The source checker uses the same typing and equality. To prove False → False, the example
supposes h : False and derives k : False by h with Have in remark mode. Cases applies the
registered eliminator for P → P with P set to False. It has no targets and one arm, which
shows False by k. The build applies T1⁺, T2 and verifiedOutline to this derivation. This proves
that their hypotheses can hold together.

This checker gives every scoped term the type Prop as well, so it credits no use and classifies
no type as data. Have in argument or restating mode, Choose, Let, a hole and Cases with targets
have no derivation here. No reason that names a fact or says “hence” is met.

**A second checker.** The verifier stays the same. In `ArtaHostTest/SmallerChecker.lean` the
checker gives a variable only its recorded type or False, an application only False, and a sort
only the next sort. Now Have can introduce k in argument mode because the arm uses k. A second
proof opens a product with Let and uses its induction hypothesis in Cases. The build applies T1⁺
and verifiedOutline to both proofs. The checker form of T2 is illustrated only by the first
checker. The verifier can even assign False itself the type False. These examples give no
evidence that Lean satisfies the contract.

**The kernel's check.** Show can justify a claim φ by e and convert φ to the goal G. Its term is
e alone. The verifier can compose conversions by H4_trans. The kernel can accept e at φ and
accept a variable of type φ at G, yet refuse e at G when it compares the types directly.
Chapter 8 therefore requires the kernel to check the assembled term.

**What remains open for Lean.** Among the assumptions discussed in Appendix C are the following.

1. **Unique typing**, which would give H4b, is Conjecture 7 of Carneiro's *Lean4Lean* (TYPES 2025).
2. **Telescope strengthening**, X3, is its Conjecture 10, with the typed form in Corollary 11(2).
3. **X4** is open for closed subsignatures that contain opaque entries without bodies.

Conversion (H4a), transitivity with the common type left implicit (H4_trans) and beta reduction
of a typed application (H4_beta) also require justification. The Prop clause of X2(a), application
generation X2(c) and substitution into a let type X5 remain assumptions. H6 is a contract on the
reader (Chapter 4). For a proof that calls a closer, X4 supplies the well-formed restricted
signature in the closer case of T1⁺ and in clause (c) of verifiedOutline. The checker form of
T2 uses scoping directly.

**What the theorems do not say.** They are theorems about the rules of this Definition and about a
host that meets Appendix C. They do not say that the engine implements the rules, that Lean's
kernel is correct, or that a statement says what its source says. Chapter 8 lists what an
acceptance by `arta check` rests on beyond these theorems.
