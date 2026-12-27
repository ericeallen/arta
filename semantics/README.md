# The Core Semantics of Arta

Eric Allen\
Two Sigma

<!-- BEGIN ARTA TRACKS -->
Arta has two tracks. Arta Lean checks by running your file's Lean, so it is for authors you trust. The Arta engine
reads the text against a fixed grammar and runs none of the author's code, so it is safe for strangers' proofs.

- **Arta Lean** checks a file of theorems and proofs that you write, with `arta-lean check FILE`. It also checks a
  new proof of an indexed theorem, one whose statement has been reviewed, with `arta-lean check FILE --theorem T`.
  Arta Lean is for cooperative authors. Checking an author file runs its Lean code. Use only files you trust.
- **The Arta engine** checks an exported Lean proof of an indexed theorem against its statement page, with
  `arta check PAGE --theorem T --export FILE`. It checks no other theorems. It does not read written proofs yet.

[How to use each track](../README.md#arta-lean-and-the-arta-engine)
<!-- END ARTA TRACKS -->

## 1. Introduction

In Arta, an author writes a proof for Lean 4 [[7]](#ref-7) in the sentences of a textbook. The author can give the *justification* of a claim on a line beginning with `:=`, which the rendered page folds away, or as an indented proof. Lean's kernel checks the term assembled from the sentences and their justifications. The Arta checker also checks the citations and connectives. For example, “By 6.12” requires that the result numbered 6.12 occur in the term that justifies the sentence, and “Hence” requires that some fact already in scope occur in it.

In this document, we state the rules of Arta's core calculus and explain them on a published proof of Bessel's inequality. An accepted derivation records the choices needed to assemble one term. Under the assumptions of [Section 6](#6-soundness-and-the-outline-theorem), the accompanying Lean development proves that the term has the stated type (soundness) and identifies within it the subterm for each proof or obligation in the derivation (the outline theorem). Lean prints the grammar, rules, auxiliary definitions and host assumptions from the declarations used in these proofs. [Grammar](../metatheory/generated/syntax.md) · [Rules](../metatheory/generated/rules.md) · [Definitions](../metatheory/generated/definitions.md) · [Host assumptions](../metatheory/generated/host.md)

From the repository root, run `python3 semantics/check_quotes.py` with Python 3.10 or later to check every quotation against its printed section and every Lean line link against its declaration. [Quotation checker](check_quotes.py)

Arta has two layers. An author writes the sentences of the surface language, such as “Let $`u = \ldots`$”, “We claim that $`\ldots`$” and “Hence $`\langle\!\langle w, u\rangle\!\rangle = 0`$”. A sentence can elaborate to several steps of the core calculus. The calculus has ten proof constructs, each with one typing rule. A justification is a written term, an application, a tuple, a block of sentences, or a call to a declared library procedure.

[Section 2](#2-bessels-inequality-sentence-by-sentence) follows Bessel's proof from its sentences to the assembled term. [Section 3](#3-the-abstract-syntax) gives the core grammar and [Section 4](#4-the-rules) gives all its rules. [Section 5](#5-the-checker-and-leans-kernel) describes the checker, and [Section 6](#6-soundness-and-the-outline-theorem) states the scope of the two theorems.

## 2. Bessel's inequality, sentence by sentence

In this section, we follow one published proof from its text to the core proof that it elaborates to. [Figure 1](#figure-1-bessels-proof-text) is the file [`proof.arta.lean`](../examples/bessel_6_26/proof.arta.lean) of the example [`bessel_6_26`](../examples/bessel_6_26/README.md) in the repository. Its theorem is Bessel's inequality, numbered 6.26 in the listing, and its sentences cite 6.12, the Pythagorean theorem of Axler's *Linear Algebra Done Right* [[1]](#ref-1), and 6.24, the norm of an orthonormal linear combination. On the rendered page ([`rendered.html`](../examples/bessel_6_26/rendered.html) in the same folder), the formulas are set as mathematics. A mark in the margin reveals a justification written after `:=`. The indented proof on lines 10 to 15 stays visible when these justifications are folded away.

### Figure 1. Bessel's proof text

```text
 1  Theorem 6.26 bessel (Bessel’s inequality)
 2    Let m ∈ ℕ and e : Fin m → V and v ∈ V
 3    Suppose e is orthonormal
 4    Then (∑ k, ‖⟪v, e k⟫‖ ^ 2) ≤ ‖v‖ ^ 2
 5  Proof
 6    Let u = ∑ k, ⟪v, e k⟫ • e k
 7    Let w = v - u
 8    We have v = u + w
 9      := (add_difference v u).symm
10    We claim that ∀ k, ⟪w, e k⟫ = 0
11      Let k ∈ Fin m
12      Then ⟪w, e k⟫ = ⟪v, e k⟫ - ⟪u, e k⟫
13                      := rw [inner_sub_first v u (e k)]
14                    = 0, as desired
15                      := simp only [u, inner_orthonormal_combination
                                   (fun k ↦ ⟪v, e k⟫) k
                                   ‹IsOrthonormal e›, sub_self (⟪v, e k⟫)]
16    Hence ⟪w, u⟫ = 0
17      := simp only [u, inner_sum_second Finset.univ w (fun k ↦ ⟪v, e k⟫ • e k),
                (inner_basic (F := F) (V := V)).2.2.2.2, this,
                (fun a : F ↦ ScalarField.multiplicative_commutativity a (0 : F)),
                Arta.Almanac.RealOrComplex.zero_mul (F := F),
                sum_zero (A := F) (Finset.univ : Finset (Fin m)),
                @sum_equal (Fin m) F _]
18    Hence ⟪u, w⟫ = 0
19      := rw [inner_conjugate_symmetry (F := F) (V := V), this, conjugate_zero (F := F)]
20    By 6.12, ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2
21                       := rw [‹v = u + w›, pythagoras this]
22                     ≥ ‖u‖ ^ 2
23                       := nlinarith []
24                     = ∑ k, ‖⟪v, e k⟫‖ ^ 2, as desired using 6.24
25                       := norm_sq_orthonormal_combination ‹IsOrthonormal e› _
```

The text of [`examples/bessel_6_26/proof.arta.lean`](../examples/bessel_6_26/proof.arta.lean), with its line numbers. The justifications at lines 15 and 17 are broken to fit the page.

**The statement.** The heading gives the proof its starting context and its goal. Following de Bruijn [[4]](#ref-4), we call the ordered list of entries in such a context a *telescope*. A later type can refer to an earlier entry. For example, the type of $e$ refers to $m$ in the telescope of Bessel's proof,

$$
\Gamma_B \mkern5mu =\mkern5mu  \ldots,\ m : \mathbb{N},\ e : \mathtt{Fin}\ m \to V,\ v : V,\space
h_e : \mathtt{IsOrthonormal}\ e,
$$

where the dots stand for the scalar field $F$, the space $V$ and the instances that make $V$ an inner product space over $F$. The goal is $`G_B = (\sum_k \lVert \langle\!\langle v, e\,k\rangle\!\rangle\rVert^2) \le \lVert v\rVert^2`$. An entry $x:A$ without a definition is a *fact* if $A$ is a proposition and a *variable* otherwise. Here $`h_e`$ is a fact whose label the elaborator generates because the text gives it no name. We write $`h_1`$, $`a_1`$, $`b_1`$ and so on for other generated labels.

### Figure 2. Bessel's core proof

| Lines | Core proof |
| --- | --- |
| 6 | $`\mathsf{let}\ u = \textstyle\sum_k \langle\!\langle v, e\,k\rangle\!\rangle \bullet e\,k\ \mathsf{naming\ equation}\ u_{\mathit{def}}\mathpunct{.}\,`$ |
| 7 | $`\mathsf{let}\ w = v - u\ \mathsf{naming\ equation}\ w_{\mathit{def}}\mathpunct{.}\,`$ |
| 8–9 | $`\mathsf{have}^{\mathsf{arg}}\ (\mathsf{plain}; \emptyset; \emptyset)\ h_1 : v = u + w\ \ \mathsf{by}\ \ \mathtt{(add\_difference\ v\ u).symm}\mathpunct{.}\,`$ |
| 10 | $`\mathsf{have}^{\mathsf{arg}}\ (\mathsf{plain}; \emptyset; \emptyset)\ h_2 : \forall k,\ \langle\!\langle w, e\,k\rangle\!\rangle = 0\ \ \mathsf{by}\ \ \{`$ |
| 11 | $`\quad \mathsf{let}\ k : \mathtt{Fin}\ m\mathpunct{.}\,`$ |
| 12–15 | $`\quad \mathsf{show}\ (\mathsf{plain}; \emptyset; \emptyset)\ \langle\!\langle w, e\,k\rangle\!\rangle = 0\ \ \mathsf{by}\ \ \{`$ |
| 12–13 | $`\qquad \mathsf{have}^{\mathsf{arg}}\ (\mathsf{plain}; \emptyset; \emptyset)\ a_1 : \langle\!\langle w, e\,k\rangle\!\rangle = \langle\!\langle v, e\,k\rangle\!\rangle - \langle\!\langle u, e\,k\rangle\!\rangle`$<br>$`\quad \mathsf{by}\ \ \mathtt{rw}[\mathtt{inner\_sub\_first}\ v\ u\ (e\,k)]\mathpunct{.}\,`$ |
| 14–15 | $`\qquad \mathsf{have}^{\mathsf{arg}}\ (\mathsf{plain}; \emptyset; \emptyset)\ a_2 : \langle\!\langle v, e\,k\rangle\!\rangle - \langle\!\langle u, e\,k\rangle\!\rangle = 0`$<br>$`\quad \mathsf{by}\ \ \mathtt{simp\ only}[u,`$<br>$`\qquad\quad \mathtt{inner\_orthonormal\_combination}\ \ldots\ k\ \text{‹}\mathtt{IsOrthonormal}\ e\text{›},\ \mathtt{sub\_self}\ (\langle\!\langle v,e\,k\rangle\!\rangle)]\mathpunct{.}\,`$ |
|  | $`\qquad \mathsf{show}\ (\mathsf{plain}; a_1, a_2; \emptyset)\ \langle\!\langle w, e\,k\rangle\!\rangle = 0\ \ \mathsf{by}\ \ \mathtt{trans}[a_1, a_2]\ \}\ \}\mathpunct{.}\,`$ |
| 16–17 | $`\mathsf{have}^{\mathsf{arg}}\ (\mathsf{hence}; \emptyset; \emptyset)\ h_3 : \langle\!\langle w, u\rangle\!\rangle = 0\ \ \mathsf{by}\ \ \mathtt{simp\ only}[u, \ldots, \mathsf{this}, \ldots]\mathpunct{.}\,`$ |
| 18–19 | $`\mathsf{have}^{\mathsf{arg}}\ (\mathsf{hence}; \emptyset; \emptyset)\ h_4 : \langle\!\langle u, w\rangle\!\rangle = 0\ \ \mathsf{by}\ \ \mathtt{rw}[\ldots, \mathsf{this}, \ldots]\mathpunct{.}\,`$ |
| 20–25 | $`\mathsf{show}\ (\mathsf{plain}; \emptyset; \mathtt{pythagoras})\ G_B\ \ \mathsf{by}\ \ \{`$ |
| 20–21 | $`\quad \mathsf{have}^{\mathsf{arg}}\ (\mathsf{plain}; \emptyset; \emptyset)\ b_1 : \lVert v\rVert^2 = \lVert u\rVert^2 + \lVert w\rVert^2`$<br>$`\quad \mathsf{by}\ \ \mathtt{rw}[\text{‹}v = u + w\text{›}, \mathtt{pythagoras}\ \mathsf{this}]\mathpunct{.}\,`$ |
| 22–23 | $`\quad \mathsf{have}^{\mathsf{arg}}\ (\mathsf{plain}; \emptyset; \emptyset)\ b_2 : \lVert u\rVert^2 + \lVert w\rVert^2 \ge \lVert u\rVert^2\ \ \mathsf{by}\ \ \mathtt{nlinarith}[\,]\mathpunct{.}\,`$ |
| 24 | $`\quad \mathsf{have}^{\mathsf{arg}}\ (\mathsf{plain}; \emptyset; \mathtt{norm\_sq\_orthonormal\_combination})\ b_3 : \lVert u\rVert^2 = \textstyle\sum_k \lVert \langle\!\langle v, e\,k\rangle\!\rangle\rVert^2`$ |
| 25 | $`\qquad\qquad \mathsf{by}\ \ \mathtt{norm\_sq\_orthonormal\_combination}\ \text{‹}\mathtt{IsOrthonormal}\ e\text{›}\ \_\mathpunct{.}\,`$ |
|  | $`\quad \mathsf{show}\ (\mathsf{plain}; b_1, b_2, b_3; \emptyset)\ G_B\ \ \mathsf{by}\ \ \mathtt{trans}[b_1, b_2, b_3]\ \}`$ |

The core proof $`p_B`$ that the sentences of [Figure 1](#figure-1-bessels-proof-text) elaborate to, with the lines that each construct stands for. A dot ends a construct and binds what it introduces in the constructs after it. The triple after a keyword is the construct's reason. We abbreviate the `simp only` lists on lines 15 and 17 and the `rw` list on line 19.

**The core proof.** [Figure 2](#figure-2-bessels-core-proof) gives the core proof $`p_B`$, with each justification following the word $`\mathsf{by}`$. The triple after a keyword is the *reason* for that step. It gives the connective ($`\mathsf{plain}`$ or $`\mathsf{hence}`$) and two lists, the facts cited and the results or definitions cited. We write $`\emptyset`$ for an empty list. A reason paired with a justification is an *obligation*. The printed *leads*, such as “We have”, “We claim that” and “Then”, drop out in the translation.

**Lines 6 and 7.** “Let $`u = \sum_k \langle\!\langle v, e\,k\rangle\!\rangle \bullet e\,k`$” defines $u$ and becomes $`\mathsf{let}\ u = \ldots\ \mathsf{naming\ equation}\ u_{\mathit{def}}`$. It adds two entries to the telescope: the definition $`u : V := \sum_k \langle\!\langle v, e\,k\rangle\!\rangle \bullet e\,k`$, and a fact $`u_{\mathit{def}} : u = \sum_k \langle\!\langle v, e\,k\rangle\!\rangle \bullet e\,k`$, which is marked as the equation of $u$. The sentence has no justification and no reason. “Let $w = v - u$” works the same way.

**Lines 8 and 9.** “We have $v = u + w$” is an intermediate claim, so it becomes $`\mathsf{have}`$, justified by the written term `(add_difference v u).symm`. The mark $`\mathsf{arg}`$ says that the claim is a step of the argument, not an aside, and the rule for $`\mathsf{have}`$ then requires the label $`h_1`$ to occur in the term of what follows. It does, because the justification at line 21 quotes the fact as $`\text{‹}v = u + w\text{›}`$.

**Lines 10 to 15.** “We claim that $`\forall k,\ \langle\!\langle w, e\,k\rangle\!\rangle = 0`$” is followed by an indented block, which becomes a block justification $`\{\ldots\}`$; inside the block, the claim is the goal. “Let $`k \in \mathtt{Fin}\ m`$” becomes $`\mathsf{let}\ k : \mathtt{Fin}\ m`$, which introduces $k$ and leaves the goal $`\langle\!\langle w, e\,k\rangle\!\rangle = 0`$. The chain “Then $`\langle\!\langle w, e\,k\rangle\!\rangle = \langle\!\langle v, e\,k\rangle\!\rangle - \langle\!\langle u, e\,k\rangle\!\rangle = 0`$, as desired” becomes a $`\mathsf{show}`$, the construct that proves the goal itself, justified by a block with one claim for each link and a last step that composes them. The second link is read from its text and the previous link's right side, so its formula $`\langle\!\langle v, e\,k\rangle\!\rangle - \langle\!\langle u, e\,k\rangle\!\rangle = 0`$ is supplied by the elaboration, not written. Each link is justified by a call of a *closer*, a library procedure that searches for a term (here `rw` and `simp only`), and the composing step calls the closer `trans`. On line 15 the orthonormality hypothesis is an argument to `inner_orthonormal_combination` inside the brackets.

**Lines 16 to 19.** “Hence” becomes the connective $`\mathsf{hence}`$ of the sentence's reason, which requires some fact of the telescope to occur in the justifying term. In “Hence $`\langle\!\langle w, u\rangle\!\rangle = 0`$”, the reference $`\mathsf{this}`$ among the closer's arguments resolves to $`h_2`$, the last fact that is not the equation of a definition, and the closer's term must mention every fact that its arguments name. In the next sentence, $`\mathsf{this}`$ resolves to $`h_3`$.

**Lines 20 to 25.** The last chain elaborates like the first. Its leading citation “By 6.12” becomes the reason of the whole chain, so the result `pythagoras` must occur somewhere in the block's term. It occurs in the term of link $`b_1`$. The third link ends with “using 6.24”, so its own reason cites 6.24. The closer call `nlinarith []` names no facts. Its term can use the library constants permitted by the rule for closers ([Section 4.3](#43-closers)). “As desired” makes the chain a $`\mathsf{show}`$: the elaboration supplies the composite of the links, put in the form $`\le`$, and the rule for $`\mathsf{show}`$ compares it with the goal $`G_B`$, which here it equals.

**The assembled term.** A $`\mathsf{have}`$ binds its intermediate claim in the term of the continuation. A $`\mathsf{show}`$ returns the term of its obligation. For $`p_B`$, $`\Gamma_B`$ and $`G_B`$, the checker assembles

$$
\begin{array}{l}
e_B \mkern5mu =\mkern5mu  \mathsf{let}\ u{:}V := \textstyle\sum_k \langle\negthinspace \langle v, e\thinspace k\rangle\negthinspace \rangle \bullet e\thinspace k;\ \mathtt{note}\ (\mathtt{Eq.refl}\ u)\ \bigl(\lambda u_{\mathit{def}}\mathpunct{.}\thinspace \cr
\qquad \mathsf{let}\ w{:}V := v - u;\ \mathtt{note}\ (\mathtt{Eq.refl}\ w)\ \bigl(\lambda w_{\mathit{def}}\mathpunct{.}\thinspace \cr
\qquad \mathtt{note}\ e_1\ (\lambda h_1\mathpunct{.}\thinspace  \mathtt{note}\ e_2\ (\lambda h_2\mathpunct{.}\thinspace  \mathtt{note}\ e_3\ (\lambda h_3\mathpunct{.}\thinspace  \mathtt{note}\ e_4\ (\lambda h_4\mathpunct{.}\thinspace  e_5))))\bigr)\bigr),
\end{array}
$$

where $`e_1`$ to $`e_4`$ are the terms of the four claims, $`e_2`$ is $`\lambda k{:}\mathtt{Fin}\ m\mathpunct{.}\, \mathtt{note}\ e_{a_1}\ (\lambda a_1\mathpunct{.}\, \mathtt{note}\ e_{a_2}\ (\lambda a_2\mathpunct{.}\, e_{\mathtt{trans}}))`$, and $`e_5`$ is the term of the last block. The constant $`\mathtt{note} : \varphi \to (\varphi \to G) \to G`$ records an intermediate claim, and [Figure 3](#figure-3-the-core-grammar-and-constants) gives its full type. The heading in [Figure 1](#figure-1-bessels-proof-text) supplies $`\Gamma_B`$ and $`G_B`$. Each proof or obligation in the core derivation has a position in $`e_B`$. For example, the block for lines 10 to 15 contributes $`e_2`$, and its first link contributes $`e_{a_1}`$ inside $`e_2`$. The kernel checks the theorem obtained by abstracting $`e_B`$ over $`\Gamma_B`$. [Section 4](#4-the-rules) gives the rules used at these positions.

## 3. The abstract syntax

In this section, we give the abstract syntax of the core calculus and pair each of its constructs with a textbook sentence of the concrete syntax. The constructs carry the textbook words of the sentences that they come from, such as $`\mathsf{let}`$, $`\mathsf{suppose}`$, $`\mathsf{have}`$ and $`\mathsf{take}`$. [Figure 3](#figure-3-the-core-grammar-and-constants) gives the grammar, four *rule constants*, which the rules use to assemble terms, and the constants of Lean's library that the rules name. In the figure, $`\Sigma`$ is the signature available to the proof and $`\Sigma_0`$ is the part available to every closer ([Section 4.3](#43-closers)). The operation $`\mathrm{whnf}`$ reveals the head of a type, for example an existential.

### Figure 3. The core grammar and constants

[Setup](#setup) requires the signature $`\Sigma`$ to declare the four rule constants $`\mathtt{note}`$, $`\mathtt{suffices}`$, $`\mathtt{choose}`$ and $`\mathtt{take}`$. To make them available to every closer, the library must also put them in $`\Sigma_0`$, for example by listing them among its core results. The host constants named in the rules belong to $`\Sigma`$, including $`\mathtt{Not}`$ and $`\mathtt{False}`$, which we use to read $`\neg\varphi`$. A dot separates a binder from its body. In a constant's type, braces mark implicit parameters. An application may display them, as in $`\mathtt{Exists}\ A\ P`$ and $`\mathtt{Eq}\ A\ x\ d`$. Split and Take use the head of the goal exposed by weak-head reduction ($`\mathrm{whnf}`$). [Closer signatures](#43-closers) · [Split](#split) · [Take](#take) · [`Builtin.type`](../metatheory/Arta/Syntax.lean#L215)

<!-- BEGIN GENERATED generated/syntax.md#Abstract syntax -->

Each group of productions gives the types of its metavariables below the alternatives. Braces enclose a proof block or a list of branches. The brackets in κ[ts] belong to the closer syntax. A core let-definition names its equation explicitly. In Cases the for-list may be empty. The side field is some J or none. When it is none the stored reason R is unused and both the reason and by-clause disappear in surface syntax.

Fact references have already been resolved to names. The surface form `this` selects the last unmarked fact, and a quoted formula selects the last fact with that reading up to bound names, without unfolding. A marked fact still counts for hence and can be named in a closer’s brackets. The parser selects J-App only for an application with a closer argument. Other applications enter as terms.

Have and Suppose bind h in the continuation. Choose binds x there and in its property, and h in the continuation. Let binds x in its continuation, where a let-definition also binds its equation label. Split binds each label in the following parts, and each case arm binds its own names. [Inference rules][rules] · [Library and telescope definitions][definitions]

<!-- END GENERATED -->

#### [Proof](../metatheory/Arta/Syntax.lean#L114)

<!-- BEGIN GENERATED generated/syntax.md#Proof -->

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

<!-- END GENERATED -->

#### [HaveMode](../metatheory/Arta/Syntax.lean#L37)

<!-- BEGIN GENERATED generated/syntax.md#HaveMode -->

The mode m determines whether the continuation must use the intermediate claim.

```text
HaveMode ::= arg
           | remark
```

<!-- END GENERATED -->

#### [Reason](../metatheory/Arta/Syntax.lean#L31)

<!-- BEGIN GENERATED generated/syntax.md#Reason -->

A reason R records its connective, the named facts and the citations.

```text
Reason ::= (word; facts; citations)

  word : Word
  facts : List Name
  citations : List Citation
```

<!-- END GENERATED -->

#### [Input](../metatheory/Arta/Syntax.lean#L8)

<!-- BEGIN GENERATED generated/syntax.md#Input -->

Supplied readings are deliberately distinct from written parse trees.

```text
Input ::= written s
        | supplied e

  s : String
  e : Term
```

<!-- END GENERATED -->

#### [JustificationForm](../metatheory/Arta/Syntax.lean#L107)

<!-- BEGIN GENERATED generated/syntax.md#JustificationForm -->

An obligation accepts a justification j or a proof block {p}.

```text
JustificationForm ::= j
                    | {p}

  j : Justification
  p : Proof
```

<!-- END GENERATED -->

#### [SplitPart](../metatheory/Arta/Syntax.lean#L58)

<!-- BEGIN GENERATED generated/syntax.md#SplitPart -->

A split part binds its label in the following parts and proves the corresponding field.

```text
SplitPart P ::= label : proof

  P : Type
  label : Name
  proof : P
```

<!-- END GENERATED -->

#### [CaseArm](../metatheory/Arta/Syntax.lean#L68)

<!-- BEGIN GENERATED generated/syntax.md#CaseArm -->

A case arm names its case and binds the listed names in its proof, in order.

```text
CaseArm P ::= caseName binders · proof

  P : Type
  caseName : Name
  binders : List Name
  proof : P
```

<!-- END GENERATED -->

#### [Word](../metatheory/Arta/Syntax.lean#L15)

<!-- BEGIN GENERATED generated/syntax.md#Word -->

The connective tells whether the step must use some preceding fact.

```text
Word ::= plain
       | hence
```

<!-- END GENERATED -->

#### [Citation](../metatheory/Arta/Syntax.lean#L22)

<!-- BEGIN GENERATED generated/syntax.md#Citation -->

A citation names a library result, a data constant, or a local definition.

```text
Citation ::= result r
           | data f
           | definition x

  r f x : Name
```

<!-- END GENERATED -->

#### [Justification](../metatheory/Arta/Syntax.lean#L80)

<!-- BEGIN GENERATED generated/syntax.md#Justification -->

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

<!-- END GENERATED -->

#### [Head](../metatheory/Arta/Syntax.lean#L44)

<!-- BEGIN GENERATED generated/syntax.md#Head -->

An application head c is a local fact or a library result at a universe instance.

```text
Head ::= h
       | r.⟨us⟩

  h r : Name
  us : List Level
```

<!-- END GENERATED -->

#### [Argument](../metatheory/Arta/Syntax.lean#L91)

<!-- BEGIN GENERATED generated/syntax.md#Argument -->

An application argument a is a term, a data hole or a closer call.

```text
Argument ::= t
           | _
           | κ[ts]

  t : Input
  κ : Name
  ts : List Input
```

<!-- END GENERATED -->

#### [Component](../metatheory/Arta/Syntax.lean#L100)

<!-- BEGIN GENERATED generated/syntax.md#Component -->

A tuple component b is a term or a justification.

```text
Component ::= t
            | j

  t : Input
  j : Justification
```

<!-- END GENERATED -->

#### Rule and host constants

<!-- BEGIN GENERATED generated/syntax.md#Rule and host constants -->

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
<!-- END GENERATED -->

The grammar has three parts. In a reason $`(w;\ell;\rho)`$, $w$ is the connective and the other two components are lists. The first lists facts of the telescope. The second cites library results, data constants or local definitions. Either list may be empty ($`\emptyset`$). A justification $J$ is either a block $`\{p\}`$ of sentences or a justification $j$ proper, which is a written term $t$, an application $`c\,\bar{a}`$ of a fact or result to arguments, a tuple $`\langle\bar{b}\rangle`$, or a closer call $`\kappa[\bar{t}\,]`$. A proof $p$ is one of the ten constructs. The constructs $`\mathsf{have}`$, $`\mathsf{show}`$, $`\mathsf{suffices}`$ and $`\mathsf{choose}`$ carry an obligation. A $`\mathsf{cases}`$ carries one when the library principle for its case split (the eliminator) requires a side premise. In $`\mathsf{have}^m`$, $m$ is the mode. In an application $`c\,\bar a`$, the head $c$ is a fact $h$ or a result $r$ whose name is absent from the list of declared eliminators. As metavariables, we use $`\varphi`$, $`\psi`$ and $G$ for formulas ($G$ for a goal), $A$ for types, $a$, $d$ and $e$ for terms, $x$, $y$ and $k$ for variables, $h$ for the labels of facts, $r$ for results, $`\kappa`$ for closers, $E$ for eliminators, $`\Gamma`$ and $`\Delta`$ for telescopes, and $`\Sigma`$ for signatures ([Section 4.1](#41-reasons-and-the-occurrence-test)).

[Table 1](#table-1-textbook-sentences-and-core-constructs) pairs each construct with a sentence that elaborates to it. The sentences are of the surface language, and those with a line number occur in [Figure 1](#figure-1-bessels-proof-text). One sentence may elaborate to several constructs: a chain becomes a block of claims, and the composite formula and the formulas of later links are *supplied* by the elaboration, not written. The proof constructs follow those of earlier declarative proof languages. Mizar [[5]](#ref-5) uses $`\mathsf{let}`$ to introduce a variable and $`\mathsf{take}`$ to supply a witness. Isar [[8]](#ref-8) distinguishes an intermediate claim, $`\mathsf{have}`$, from a claim that discharges a goal, $`\mathsf{show}`$.

### Table 1. Textbook sentences and core constructs

In the Cases row, $`\bar{b}`$ lists the written parameters of $E$, and $s$ is either $`\mathsf{some}\ J`$ for a side premise or $`\mathsf{none}`$. In the Term column, $k$ is the constructor of the type being split or built. For case analysis, $`\hat g`$ lists the arguments to the eliminator $E$ in declaration order. $`\langle\Delta\rangle`$ lists the variables and facts of the generalized telescope in order, skipping definitions.

| Textbook sentence | Core construct | Rule | Term |
| --- | --- | --- | --- |
| We have $`\varphi`$ (8). We claim that $`\varphi`$ (10). Hence $`\varphi`$ (16). | $`\mathsf{have}^{\mathsf{arg}}\ R\ h{:}\varphi\ \mathsf{by}\ J\mathpunct{.}\, p`$ | [Have](#have) | $`\mathtt{note}\ e_1\ (\lambda h\mathpunct{.}\, e_2)`$ |
| Remark: $`\varphi`$. | $`\mathsf{have}^{\mathsf{remark}}\ R\ h{:}\varphi\ \mathsf{by}\ J\mathpunct{.}\, p`$ | [Have](#have) | as above |
| $`\varphi`$, as desired (14, 24). The desired result follows. | $`\mathsf{show}\ R\ \varphi\ \mathsf{by}\ J`$ | [Show](#show) | $e$ |
| It suffices to show $`\varphi`$. | $`\mathsf{suffices}\ R\ \varphi\ \mathsf{by}\ J\mathpunct{.}\, p`$ | [Suffices](#suffices) | $`\mathtt{suffices}\ e_1\ e_2`$ |
| Let $`k \in \mathtt{Fin}\ m`$ (11). | $`\mathsf{let}\ x{:}A\mathpunct{.}\, p`$ | [Let](#let) | $`\lambda x{:}A\mathpunct{.}\, e`$ |
| Let $`u = \ldots`$ (6). | $`\mathsf{let}\ x = a\ \mathsf{naming\ equation}\ h\mathpunct{.}\, p`$ | [LetDef](#letdef) | $`\mathsf{let}\ x{:}A := d;\ \ldots`$ |
| Suppose $`\varphi`$. | $`\mathsf{suppose}\ h{:}\varphi\mathpunct{.}\, p`$ | [Suppose](#suppose) | $`\lambda h{:}\varphi\mathpunct{.}\, e`$ |
| By (2), there is $`b \in B`$ such that $`g\,b = c`$. | $`\mathsf{choose}\ R\ x{:}A,\ h{:}\varphi\ \mathsf{by}\ J\mathpunct{.}\, p`$ | [Choose](#choose) | $`\mathtt{choose}\ e_1\ (\lambda x\,h\mathpunct{.}\, e_2)`$ |
| Take $x = a$. | $`\mathsf{take}\ a\mathpunct{.}\, p`$ | [Take](#take) | $`\mathtt{take}\ d\ e`$ |
| (a) $`\ldots`$ (b) $`\ldots`$, the parts of a conjunction. | $`\mathsf{split}\ \{h_i : p_i\}`$ | [Split](#split) | $`\ldots\ k\,\bar{d}\,h_1 \ldots h_n`$ |
| We consider the cases of $h$. We use induction on $n$, for every $m$. | $`\mathsf{cases}\ \bar{x}\ \mathsf{for}\ \bar{v}\ \mathsf{via}\ E\ \bar{b}\ (\mathsf{reason}\ R,\ \mathsf{side}\ s)\ \{\mathit{arms}\}`$ | [Cases](#cases) | $`(E\,\hat{g})\ \langle\Delta\rangle`$ |
| Suppose, for a contradiction, that $`\neg\varphi`$, at goal $`\varphi`$. Suppose not. | $`\mathsf{suffices}\ (\mathsf{plain}; \emptyset; r)\ \neg\neg\varphi\ \mathsf{by}\ r\mathpunct{.}\,`$<br> $`\mathsf{suppose}\ h{:}\neg\varphi\mathpunct{.}\, p`$ | [Suffices](#suffices), [Suppose](#suppose) | $`\mathtt{suffices}\ r\ (\lambda h{:}\neg\varphi\mathpunct{.}\, e)`$ |
| Suppose, for a contradiction, that $`\varphi`$, at goal $`\neg\varphi`$. | $`\mathsf{suppose}\ h{:}\varphi\mathpunct{.}\, p`$ | [Suppose](#suppose) | $`\lambda h{:}\varphi\mathpunct{.}\, e`$ |
| *Justification* |  |  |  |
| $:=$ a Lean term (9, 25). | $t$ | [J-Term](#j-term) | its reading |
| $:=$ an application with a closer argument, headed by a fact or a result other than a declared eliminator. | $`c\,\bar{a}`$ | [J-App](#j-app) | $`c\,\bar{e}`$ |
| $`:= \langle b_1, \ldots, b_n\rangle`$. | $`\langle\bar{b}\rangle`$ | [J-Tuple](#j-tuple) | $`k\,\bar{d}\,\bar{e}`$ |
| $:=$ `simp only […]` (15, 17), `nlinarith []` (23). | $`\kappa[\bar{t}\,]`$ | [J-Closer](#j-closer) | the closer's term |
| An indented block (10 to 15). | $`\{\,p\,\}`$ | [O-Block](#o-block) | the block's term |
| *Reason* |  |  |  |
| Hence (16, 18). By 6.12 (20). Using 6.24 (24). | $`(w; \ell; \rho)`$ | [O-Just](#o-just), [O-Block](#o-block) | none |

Textbook sentences and the core constructs that they elaborate to. Numbers in parentheses are lines of [Figure 1](#figure-1-bessels-proof-text). “By (2), there is $`\ldots`$” and “Take $x = a$” are from the example of [Section 4.5](#45-binders-definitions-witnesses-and-parts). In the rows for proof by contradiction, $r$ is the library's classical result $`\neg\neg\varphi \to \varphi`$ ([Section 4.5](#45-binders-definitions-witnesses-and-parts)).

## 4. The rules

The rules specify how to assemble a term from a core proof and how a sentence's reason constrains that term. We begin with reasons ([Section 4.1](#41-reasons-and-the-occurrence-test)), justifications ([Section 4.2](#42-obligations-and-justifications)) and closers ([Section 4.3](#43-closers)). We then give the rules for proofs ([Section 4.4](#44-claims-and-the-final-claim) and [Section 4.5](#45-binders-definitions-witnesses-and-parts)), ending with case analysis ([Section 4.6](#46-case-analysis-and-induction)).

**The host.** The rules are stated over an abstract typed theory $H$, which stands for Lean's. Each item has a signature $`\Sigma`$ and a count $U$ of universe parameters. The host provides telescopes $`\Gamma`$, terms, a sort $`\mathtt{Prop}`$, typing $`\Sigma;U;\Gamma\vdash a:A`$, and *typed* definitional equality $`\Sigma;U;\Gamma\vdash a\equiv b`$ between terms of one type. We say that $A$ is a *proposition* when $`\Sigma;U;\Gamma\vdash A:\mathtt{Prop}`$, and that $A$ is *data* otherwise. We write $`A \to B`$ for a product whose variable is not free in $B$, and $`\exists x{:}A\mathpunct{.}\, \varphi`$ for $`\mathtt{Exists}\ A\ (\lambda x{:}A\mathpunct{.}\, \varphi)`$. [Appendix A](#a-the-host-assumptions) lists what the rules assume of $H$.

**Judgments.** The proof judgment $`\Gamma \vdash p \Leftarrow G \leadsto e`$ checks a proof $p$ against a goal $G$ and assembles a term $e$. The obligation judgment $`\Gamma \vdash_o R\,;\,J \Leftarrow \psi \leadsto e`$ checks both the justification $J$ and its reason $R$. A justification $j$ at formula $`\psi`$ has judgment $`\Gamma \vdash_j j \Rightarrow e : \psi`$. The remaining two judgments check an application argument $a$ at its domain ($`\Gamma \vdash_a a \Rightarrow e \Leftarrow A`$) or a tuple component $b$ at its field type ($`\Gamma \vdash_\beta b \Rightarrow e \Leftarrow A`$). All five take the telescope, the subject and its expected type as inputs. Their only output is $e$.

### 4.1. Reasons and the occurrence test

The reason of a sentence is a claim about a term, and we want that claim to be decided by inspection of the term, with no search. To say what a reason may cite, we first need the signature.

**Signatures.** A *book* is a document of items, such as definitions and theorems with their proofs; Bessel's inequality is one item. An item is checked in one signature $`\Sigma`$, an ordered list of constants $c : A$ or $c : A := a$, the second kind *transparent*, each typed in the constants before it. A constant is a *result* if $A$ is a proposition and *data* otherwise. In Bessel's proof, `pythagoras` and `norm_sq_orthonormal_combination` are results. Type constants such as $`\mathbb{N}`$, predicates such as `IsOrthonormal`, and logical connectives count as data. For example, $`\mathtt{And}`$ has type $`\mathtt{Prop} \to \mathtt{Prop} \to \mathtt{Prop}`$. For each data constant $f$, the library supplies $`\mathrm{eqn}(f)`$, the list of its *equations*. The library must check that each name in the list denotes a declared result that mentions $f$. [Setup](#setup) leaves the list unconstrained.

**Definitions and their equations.** A telescope holds entries $x : A$ and *definitions* $x : A := d$, such as $u$ in Bessel's proof. A fact may carry a *mark* naming an earlier definition $x$. We call the fact an *equation of* $x$ and write $`\mathrm{eqn}(x)`$ for the set of facts marked for $x$. For example, [LetDef](#letdef) marks $`u_{\mathit{def}}`$ when it introduces $u$. A hypothesis can state the same equality without carrying the mark.

In case analysis, the telescope of entries to copy holds both the definition and its marked equation, or neither ([Section 4.6](#46-case-analysis-and-induction)). When an arm copies the pair, the new mark refers to the new definition. These two rules account for every mark introduced inside a derivation. Restrictions, sub-telescopes and extensions preserve the marks on the entries they keep. A starting telescope may already contain marks, for example at a position inside a larger derivation. The checker must verify that each mark in the starting telescope belongs to a fact stating $x=d$ at type $A$ and names the earlier definition $`x{:}A{:=}d`$. Telescope formation permits arbitrary marks on assumptions. A telescope without marks satisfies the check vacuously.

**Occurrence.** For a term $e$ typed in $`\Gamma`$, $`\mathrm{occ}(e)`$ is the set of entries of $`\Gamma`$ free in $e$ and constants occurring in $e$. We inspect the term as the derivation records it, before reduction or unfolding. A reason $`(w; \ell; \rho)`$ has a connective $w$, a list $`\ell`$ of facts of $`\Gamma`$, and a list $`\rho`$ of results and data constants of $`\Sigma`$ and definitions of $`\Gamma`$; either list may be empty. A data constant or a definition of $`\Gamma`$ in $`\rho`$ is a cited *definition*. The reason is *met by* $e$ when every fact of $`\ell`$ and every result of $`\rho`$ is in $`\mathrm{occ}(e)`$; for every cited definition $f$, either $f$ or a member of $`\mathrm{eqn}(f)`$ is in $`\mathrm{occ}(e)`$; and, if $w$ is $`\mathsf{hence}`$, some fact of $`\Gamma`$ is in $`\mathrm{occ}(e)`$. The connective $`\mathsf{plain}`$ adds no condition. [Defining equation for `Language.met`](#languagemet)

A reason gives a lower bound on what occurs in that term. For example, any fact in scope can meet the condition on $`\mathsf{hence}`$. Even a redundant mention of a cited fact meets the occurrence test, which we decide by inspecting this term. To show that the fact is dispensable, one could exhibit another proof that omits it. The surface language also requires the occurrence test on the normalized term. For example, pruning an unused local definition removes a fact mentioned only in its definiens.

**In Bessel's proof.** The reason of “Hence $`\langle\!\langle w, u\rangle\!\rangle = 0`$” is $`(\mathsf{hence}; \emptyset; \emptyset)`$, and it is met because $`h_2`$ occurs in the term that `simp only` returns. The reason of the last chain is $`(\mathsf{plain}; \emptyset; \mathtt{pythagoras})`$, and it is met by the term of the whole block, in which `pythagoras` occurs through link $`b_1`$. The reason of link $`b_3`$ cites `norm_sq_orthonormal_combination`, which occurs in its term. The [example's README](../examples/bessel_6_26/README.md) records altered copies of the file that Arta Lean refused. In two of them, a reason cites a result absent from the term of its obligation. In the first, line 24 reads “using 6.12”; the term of $`b_3`$ does not mention `pythagoras`, so the reason of $`b_3`$ is not met. In the second, line 20 reads “By `inner_sub_first`”; that result occurs in the term of $`a_1`$, but not in the block of the last chain. With “By 6.24” at line 20, in contrast, the chain's reason is met, through $`b_3`$.

**References.** A sentence refers to a fact by a label; by $`\mathsf{this}`$, the last fact of the telescope that is not the equation of a definition; or by a quotation $`\text{‹}\varphi\text{›}`$, the last fact whose formula is the reading of $`\varphi`$ up to bound names and binder visibility. Thus `‹∀ x : Nat, x = x›` also quotes a fact stated as `∀ {x : Nat}, x = x`. A reference is resolved in the telescope of its sentence, and nothing is unfolded to resolve it. A marked fact is skipped by $`\mathsf{this}`$ only: it still counts as a fact for $`\mathsf{hence}`$, and the brackets of a closer may name it. In Bessel's proof, $`\text{‹}v = u + w\text{›}`$ at line 21 resolves to $`h_1`$.

**Written terms.** The surface checker decides two conditions on the host's parse tree before elaboration. The first, $`\mathrm{raw}(t)`$, governs the terms of a justification. Every node must have a kind on the term allowlist that $`\Sigma`$ declares. A reference such as $`\mathsf{this}`$ or $`\text{‹}\varphi\text{›}`$ must resolve to a fact of the telescope. Every other identifier must resolve to a variable bound within $t$, an entry of the telescope, or, through the opened names $N$, a constant of $`\Sigma`$ other than a declared eliminator. Tactic blocks, option settings and generated names fail this test. The justification on line 13 for the equality on line 12 was originally the tactic block `by simp only [w]; rw [inner_sub_first]`, which fails $`\mathrm{raw}`$. The published text calls a closer. The second condition, $`\mathrm{stated}(t)`$, governs a sentence's written formulas, binder domains, $`\mathsf{cases}`$ parameters and data terms. The surface language requires a stated input to satisfy $`\mathrm{raw}(t)`$, to contain no reference, and to have no identifier that resolves to a fact or result. The rules take `raw` from the library and `statedTree` from the host as independent predicates. The reader must enforce this implication. The author can name a fact or result in a justification. In a stated formula, a fact can still enter the term that the host reads through an implicit proof argument (H6).

**Universes in written terms.** In this release a written term may not name a universe. The rules number an item's universe parameters and give them no names, so a name has nothing to denote. Thus `Type u`, `Type (max u 0)` and `c.{u}` have no reading, even in an item whose universe parameter Lean calls `u`. A written term may still use closed levels, as in `Type 1` and `c.{0}`, and may write `_` for a level that the reading determines, as in `c.{_}`.

### 4.2. Obligations and justifications

An author can name a fact directly in a written justification. For a tactic script, finding out which facts the resulting term uses generally requires running the script. Arta admits a call to a closer under the restriction in [J-Closer](#j-closer). The other forms of justification are a written term, an application headed by a fact or by a result other than a declared eliminator, a tuple, and a block of proof sentences. [Figure 4](#figure-4-obligations-justifications-and-arguments) gives the rules.

#### Figure 4. Obligations, justifications and arguments

Figures 4–6 label all 21 derivation constructors. Figure 4 gives eleven rules for obligations, justifications and arguments. Figure 5 gives nine proof rules, and Figure 6 gives the rule for Cases. For an application argument, [A-Term](#a-term) checks the term at the domain of the binder. For a tuple component $b=t$, [A-ComponentTerm](#a-componentterm) checks the term at the field's type, which can be data. For $b=j$, [A-Just](#a-just) requires a propositional field.

<!-- BEGIN GENERATED generated/rules.md#Inference rules -->

The five turnstiles distinguish a proof (⊢), an obligation (⊢ₒ), a justification (⊢ⱼ), an application argument (⊢ₐ), and a tuple component (⊢ᵦ). Figures 4–6 give each of the 21 derivation rules its own label. A-Term checks a term as an application argument and A-ComponentTerm checks one as a tuple component. Only a tuple component admits A-Just. Read the named premises above each line and the conclusion below it. Metavariables range over the rule. All Arta judgments share a host H, a language L, a signature Σ and the item’s universe context U. A parameter at index i is in scope when i < U.

In `read[mode](input, expected)`, true (stated) and false (raw) select parse-tree checks for written inputs. The expected type is some A or none. B[d/y] opens the body of an erased binder named y for display. A trailing … applies a list of arguments in order. A constant’s .⟨ ⟩ lists its universe instance. [When a reason is met][languagemet] · [Grammar][syntax] · [Definitions and assembly][definitions] · [Host contracts][host]

<!-- END GENERATED -->

The figures elide type and predicate arguments that the printed terms supply. Lean stores bound variables as de Bruijn indices and prints them with fresh names. A formula such as $\varphi$ can stand for its own reading in the prose. For example, Have reads the input `φ` as `F` and adds the hypothesis at `F`. The item supplies $\Sigma$ unless a closer narrows it. The item's universe count $U$ stays fixed even in the restricted signature. We write $G \searrow T$ for `whnf[Σ; U](G) = T`. Each rule name links to its Lean constructor. The premise records and the equations for their assembled terms appear in [Appendix B](#b-definitions-used-by-the-rules).

##### [O-Just](../metatheory/Arta/Rules.lean#L315)

<!-- BEGIN GENERATED generated/rules.md#O-Just -->

A justification discharges the obligation when its term meets the reason.

```text
justifies   Γ ⊢ⱼ j ⇒ e : ψ
meetsReason   R is met by e in Σ; U; Γ
──────────────────────────────────────
Γ ⊢ₒ R ; j ⇐ ψ ⇝ e
```

<!-- END GENERATED -->

##### [O-Block](../metatheory/Arta/Rules.lean#L322)

<!-- BEGIN GENERATED generated/rules.md#O-Block -->

A block discharges the obligation when its proof term meets the reason.

```text
proves   Γ ⊢ p ⇐ ψ ⇝ e
meetsReason   R is met by e in Σ; U; Γ
──────────────────────────────────────
Γ ⊢ₒ R ; {p} ⇐ ψ ⇝ e
```

<!-- END GENERATED -->

##### [J-Term](../metatheory/Arta/Rules.lean#L329)

<!-- BEGIN GENERATED generated/rules.md#J-Term -->

Read the term at the expected type.

```text
readsTerm   Σ; U; Γ ⊢ read[raw](t, some ψ) = e
──────────────────────────────────────────────
Γ ⊢ⱼ t ⇒ e : ψ
```

<!-- END GENERATED -->

##### [J-App](../metatheory/Arta/Rules.lean#L335)

<!-- BEGIN GENERATED generated/rules.md#J-App -->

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

<!-- END GENERATED -->

##### [J-Tuple](../metatheory/Arta/Rules.lean#L345)

<!-- BEGIN GENERATED generated/rules.md#J-Tuple -->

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

<!-- END GENERATED -->

##### [J-Closer](../metatheory/Arta/Rules.lean#L355)

<!-- BEGIN GENERATED generated/rules.md#J-Closer -->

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

<!-- END GENERATED -->

##### [A-Term](../metatheory/Arta/Rules.lean#L364)

<!-- BEGIN GENERATED generated/rules.md#A-Term -->

Read the explicit argument at its expected type.

```text
readsArgument   Σ; U; Γ ⊢ read[raw](t, some A) = e
──────────────────────────────────────────────────
Γ ⊢ₐ t ⇒ e ⇐ A
```

<!-- END GENERATED -->

##### [A-Hole](../metatheory/Arta/Rules.lean#L370)

<!-- BEGIN GENERATED generated/rules.md#A-Hole -->

Fill a data hole with a recorded term of the expected type.

```text
dataType   ¬(Σ; U; Γ ⊢ A : Prop)
typed   Σ; U; Γ ⊢ e : A
────────────────────────────────
Γ ⊢ₐ _ ⇒ e ⇐ A
```

<!-- END GENERATED -->

##### [A-Closer](../metatheory/Arta/Rules.lean#L377)

<!-- BEGIN GENERATED generated/rules.md#A-Closer -->

A closer may supply an argument whose type is a proposition.

```text
proposition   Σ; U; Γ ⊢ A : Prop
justifies   Γ ⊢ⱼ κ[ts] ⇒ e : A
────────────────────────────────
Γ ⊢ₐ κ[ts] ⇒ e ⇐ A
```

<!-- END GENERATED -->

##### [A-ComponentTerm](../metatheory/Arta/Rules.lean#L384)

<!-- BEGIN GENERATED generated/rules.md#A-ComponentTerm -->

A-Term also reads a term at the expected type of a tuple component.

```text
readsComponent   Σ; U; Γ ⊢ read[raw](t, some A) = e
───────────────────────────────────────────────────
Γ ⊢ᵦ t ⇒ e ⇐ A
```

<!-- END GENERATED -->

##### [A-Just](../metatheory/Arta/Rules.lean#L390)

<!-- BEGIN GENERATED generated/rules.md#A-Just -->

A justification may supply a proposition-valued tuple component.

```text
proposition   Σ; U; Γ ⊢ A : Prop
justifies   Γ ⊢ⱼ j ⇒ e : A
────────────────────────────────
Γ ⊢ᵦ j ⇒ e ⇐ A
```

<!-- END GENERATED -->

**Obligations.** [O-Just](#o-just) and [O-Block](#o-block) are where reasons are checked: each requires the reason to be met by the term of its justification, which for a block is the term of the whole block, as in the last chain of Bessel's proof.

**Reading.** A written term is elaborated by the host. The host supplies a reading function $`\mathrm{read}(\Sigma, U, L, N, \Gamma, s, A)`$, which elaborates a written string $s$ to a term, given the state $L$ of the host's reader, the opened names $N$, and an optional expected type $A$; its result is typed in $`\Sigma;U;\Gamma`$, at $A$ if given (H6 in [Appendix A](#a-the-host-assumptions)). [J-Term](#j-term) reads a written term at the formula of the obligation. In Bessel's proof, `(add_difference v u).symm` at line 9 is read at $v = u + w$, and `norm_sq_orthonormal_combination` ‹`IsOrthonormal e`› `_` at line 25 is read at the formula of $`b_3`$, the quotation resolving to $`h_e`$ and Lean's reader filling the `_`.

**The reader for Lean.** For Lean, $`\mathrm{read}`$ is Lean's term elaboration, run to completion with error recovery off. References are resolved first: $`\mathsf{this}`$ and each quotation are replaced by the fact they denote. Lean then elaborates $s$ at the expected type $A$, if one is given, and makes the result have type $A$, inserting a coercion where Lean would (`elabTermEnsuringType`). Only then does it synthesize what remains, applying default instances and solving every postponed problem (`synthesizeSyntheticMVarsNoPostponing`). The reading fails if a problem stays stuck or a term metavariable stays unassigned. So at a type $W$ with a numeral `0` and a coercion from `Nat`, `(0 : _)` reads as the numeral of $W$, because the ascribed type is unified with $W$ before the default instance could make it `Nat`. And `(0 : (fun _ => Nat) default)` has no reading, because the `Inhabited` problem for its unknown type stays stuck. No problem is left pending when a reading returns, so its result depends only on the arguments of $`\mathrm{read}`$ and never on an earlier reading. A universe level that elaboration leaves open is not such a problem. It belongs to the universe instance that the derivation records (*Recorded terms*, below), and a level that no record fixes is refused.

The translation can also supply a term directly, as it does for the formulas of links $`a_2`$, $`b_2`$ and $`b_3`$. There is then no string to read. The kernel checks the term at the type and in the telescope that the rule specifies, including the extended telescope $`\Gamma,x{:}A`$ for the formula of a $`\mathsf{choose}`$. The same convention applies to terms of [J-Term](#j-term) and [A-Term](#a-term), bracketed terms of [J-Closer](#j-closer), and the formulas, binder domains and terms of proof rules.

#### Reading an input

<!-- BEGIN GENERATED generated/rules.md#Reading an input -->

The language supplies raw and the host supplies statedTree. The document requires stated inputs to be raw, with no fact, result or reference. The model leaves this implication and its implementation open. [Reading contracts][reading-and-setup]

<!-- END GENERATED -->

##### [Rd-written](../metatheory/Arta/Syntax.lean#L387)

<!-- BEGIN GENERATED generated/rules.md#Rd-written -->

Check the parse tree and record the host reader's answer.

```text
admissible   if mode = true then H.statedTree Σ L.names Γ s else L.raw Σ Γ s
reads   H.read Σ U L.reader L.names Γ s expected = some e
────────────────────────────────────────────────────────────────────────────
Σ; U; Γ ⊢ read[mode](written s, expected) = e
```

<!-- END GENERATED -->

##### [Rd-suppliedAt](../metatheory/Arta/Syntax.lean#L390)

<!-- BEGIN GENERATED generated/rules.md#Rd-suppliedAt -->

Check the supplied term against A.

```text
typed   Σ; U; Γ ⊢ e : A
────────────────────────────────────────────
Σ; U; Γ ⊢ read[mode](supplied e, some A) = e
```

<!-- END GENERATED -->

##### [Rd-suppliedInfer](../metatheory/Arta/Syntax.lean#L392)

<!-- BEGIN GENERATED generated/rules.md#Rd-suppliedInfer -->

Record a type for the supplied term.

```text
typed   Σ; U; Γ ⊢ e : A
──────────────────────────────────────────
Σ; U; Γ ⊢ read[mode](supplied e, none) = e
```
<!-- END GENERATED -->

**Recorded terms.** Some terms are not computed by the checker but supplied by an untrusted elaborator and recorded in the derivation: the term that a closer returns, the value of an implicit argument or a written $`\_`$, and the universe instance at which a constant is used. We call such a term *recorded*; the rules check it, and nothing trusts it.

**Applications and tuples.** [J-App](#j-app) permits a closer call as an argument. Its head $c$ must be a fact of the telescope or a result of the signature whose name is absent from the declared eliminators. The parser produces $`c\,\bar{a}`$ when an argument is a closer call. Other applications enter as written terms and go by [J-Term](#j-term). The `productPrefix` premise starts with the type of $c$. At a binder $`\Pi(x_i{:}A_i)\mathpunct{.}\,B_i`$, the value $`e_i`$ gives the remaining type $`B_i[e_i/x_i]`$ for the next argument. [J-Tuple](#j-tuple) proves a formula whose head, exposed by the host's head normal form, is a structure with one constructor, such as a conjunction, one component at a time. We write $`G \searrow T`$ when $T$ is the head normal form $`\mathrm{whnf}(G)`$ (H5), and $`G \searrow^{n} \Pi\bar{y}{:}\bar{Y}\mathpunct{.}\, T`$ when $n$ binders are exposed. Bessel's proof uses neither rule. In “Hence $`P \wedge Q`$ $`:= \langle h_P,\ \kappa[h_Q]\rangle`$”, [J-Tuple](#j-tuple) checks the first component as a written term ([A-ComponentTerm](#a-componentterm)) and the second as a justification ([A-Just](#a-just)). [J-Closer](#j-closer) checks the call $`\kappa[h_Q]`$ in that justification.

### 4.3. Closers

A closer is a library procedure, such as `simp only` or `nlinarith`, that $`\Sigma`$ declares together with a *theory* $`\Theta_\kappa`$, a set of results that it may use without their being named. Bessel's proof makes eight closer calls. The file [`closers.txt`](../examples/bessel_6_26/closers.txt) of each example declares nine closers; the theories of `rw` and `trans` are empty, and that of `nlinarith` holds 491 results.

**Closure and $`\Sigma_0`$.** An inductive or record declaration is one *unit*, which holds its type, constructors, eliminator and projections. A mutual or nested block of inductive types is one unit, and so are Lean's four $`\mathtt{Quot}`$ constants. Among the declarations of $`\Sigma`$ are the *core* results, the eliminators that case analysis may use, and the closers with their theories. [Case analysis](#46-case-analysis-and-induction) For a set $S$ of constants, $`\mathrm{cl}(S)`$ is the least set containing $S$ and, with each member, every constant its type mentions, every constant its definiens mentions if it is transparent, and every constant of its unit. A set is *closed* if it equals its closure. $`\Sigma_0`$ is the closure of the data constants and the core. When the library records an inductive type and its constructors in the same declaration unit, closure brings them into $`\Sigma_0`$ together. This is how $`\mathtt{And}`$ brings in $`\mathtt{And.intro}`$. Every closer call may use $`\Sigma_0`$.

**Restriction.** The field `closer.restricted` in J-Closer denotes $`\Gamma|_{K;\psi}`$, written Γ″ in the comments on `CloserInstance`. An entry *mentions* $z$ when $z$ is free in its type or definiens. A *sub-telescope* is a subsequence with types and definientia unchanged. For a set $K$ of facts of $`\Gamma`$ and a formula $`\psi`$, the restriction $`\Gamma|_{K;\psi}`$ is the smallest sub-telescope of $`\Gamma`$ that contains every variable and definition, contains $K$ and every fact that $`\psi`$ mentions, and contains $z$ whenever it contains an entry that mentions $z$. Its facts outside $K$ are *carried*.

**What a closer may use.** A closer may search the full context. [J-Closer](#j-closer) then checks the returned term in a restricted telescope and signature. Let $K$ be the facts that occur free in the elaborated readings of the bracketed inputs. Let $`\bar{r}`$ consist of the result constants $r$ that occur in those readings and satisfy $`r\notin\Sigma_0`$. Occurrences in implicit arguments count in both cases. The telescope keeps every variable and definition, each fact in $K$, and the facts carried by the goal or a retained entry. The signature is the closure of $`\Sigma_0`$, the closer's theory, $`\bar{r}`$, and the constants mentioned by the goal or the restricted telescope. By H1, every free variable of a typed term is bound in its telescope. In Corbineau's Mathematical Proof Language for Coq [[3]](#ref-3), listing proof objects after `by` restricts the local context to those objects and their dependencies. In Arta the checker also requires every fact in $K$ to occur free in the returned term and every result in $`\bar{r}`$ to occur as a constant. A bracketed result in $`\Sigma_0`$ may therefore be absent from the returned term.

**In Bessel's proof.** At line 21, the call $`\mathtt{rw}[\text{‹}v = u + w\text{›}, \mathtt{pythagoras}\ \mathsf{this}]`$ reads its two bracketed terms to $`h_1`$ and $`\mathtt{pythagoras}\ h_4`$, so $K$ is $`\{h_1, h_4\}`$ and $`\bar{r}`$ is the singleton $`\{\mathtt{pythagoras}\}`$. Neither the goal nor the types or definitions of the retained entries mention any further fact. Thus $`h_1`$ and $`h_4`$ are the only facts in the restricted telescope. The occurrence premise of [J-Closer](#j-closer) requires the returned term to mention both and `pythagoras`. At line 23 the brackets of `nlinarith []` are empty. Again no further fact is required, so this telescope contains no facts. The restricted signature still contains $`\Sigma_0`$, the closer's theory, the constants mentioned by the goal or telescope, and their closure. Restriction also bears on reasons. Suppose that line 16 read “Hence, since $v = u + w$, $`\langle\!\langle w, u\rangle\!\rangle = 0`$”, citing $`h_1`$. The brackets at line 17 do not name $`h_1`$, and neither the goal nor the retained entries carry it. By H1 the closer's term cannot mention $`h_1`$, and the reason is not met. A citation requires an occurrence. A closer's brackets also restrict which facts its term may use.

### 4.4. Claims and the final claim

The rules of the proof judgment are in [Figure 5](#figure-5-proof-rules), except the rule for $`\mathsf{cases}`$, which is the subject of [Section 4.6](#46-case-analysis-and-induction). Of the five constructs that can carry an obligation, we consider three here. A $`\mathsf{have}`$ binds an intermediate claim in its continuation, a $`\mathsf{show}`$ returns its obligation's term directly, and a $`\mathsf{suffices}`$ applies the justified reduction to the proof of the new goal.

#### Figure 5. Proof rules

Proofs $`\Gamma \vdash p \Leftarrow G \leadsto e`$, except $`\mathsf{cases}`$ ([Figure 6](#figure-6-case-analysis)). Every $`\varphi`$, $A$ and $a$ that a book writes satisfies $`\mathrm{stated}`$, and a rule uses its reading in the telescope of the conclusion: a formula at the expected type $`\mathtt{Prop}`$ (for $`\mathsf{choose}`$, in $`\Gamma, x{:}A`$); a binder domain with no expected type, and it must be a type; a term at the expected type where the rule gives one ([Take](#take)) and with none otherwise ([LetDef](#letdef)). The goal is read outside a binder, so the bound $x$ is not free in it. [J-Tuple](#j-tuple) and [Split](#split) check the declarations of a registered type and constructor at the registered universe instance. The library must separately ensure that they share a declaration unit and that the constructor belongs to $`\Sigma_0`$.

##### [Have](../metatheory/Arta/Rules.lean#L397)

<!-- BEGIN GENERATED generated/rules.md#Have -->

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

<!-- END GENERATED -->

##### [Show](../metatheory/Arta/Rules.lean#L408)

<!-- BEGIN GENERATED generated/rules.md#Show -->

An obligation for the stated claim closes a definitionally equal goal.

```text
readsClaim   Σ; U; Γ ⊢ read[stated](φ, some Prop) = F
sameGoal   Σ; U; Γ ⊢ F ≡ G
provesClaim   Γ ⊢ₒ R ; J ⇐ F ⇝ e
─────────────────────────────────────────────────────
Γ ⊢ show R φ by J ⇐ G ⇝ e
```

<!-- END GENERATED -->

##### [Suffices](../metatheory/Arta/Rules.lean#L416)

<!-- BEGIN GENERATED generated/rules.md#Suffices -->

Justify the reduction from G to φ and prove φ in the continuation.

```text
readsClaim   Σ; U; Γ ⊢ read[stated](φ, some Prop) = F
provesReduction   Γ ⊢ₒ R ; J ⇐ F → G ⇝ e₁
continues   Γ ⊢ p ⇐ F ⇝ e₂
─────────────────────────────────────────────────────
Γ ⊢ suffices R φ by J · p ⇐ G ⇝ suffices F G e₁ e₂
```

<!-- END GENERATED -->

##### [Let](../metatheory/Arta/Rules.lean#L424)

<!-- BEGIN GENERATED generated/rules.md#Let -->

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

<!-- END GENERATED -->

##### [Suppose](../metatheory/Arta/Rules.lean#L436)

<!-- BEGIN GENERATED generated/rules.md#Suppose -->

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

<!-- END GENERATED -->

##### [Choose](../metatheory/Arta/Rules.lean#L446)

<!-- BEGIN GENERATED generated/rules.md#Choose -->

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

<!-- END GENERATED -->

##### [Take](../metatheory/Arta/Rules.lean#L461)

<!-- BEGIN GENERATED generated/rules.md#Take -->

Read a witness for an existential goal and prove the predicate at that witness.

```text
exposesExists   whnf[Σ; U](G) = Exists.⟨u⟩ A (λ y : A₁ · F)
readsWitness   Σ; U; Γ ⊢ read[stated](a, some A) = d
continues   Γ ⊢ p ⇐ F[d/y] ⇝ e
───────────────────────────────────────────────────────────
Γ ⊢ take a · p ⇐ G ⇝ take.⟨u⟩ A (λ y : A₁ · F) d e
```

<!-- END GENERATED -->

In Take, $A_1$ is the domain annotation of the exposed lambda. Generation for the typed existential gives that lambda type $`A\to\mathtt{Prop}`$ (X2(c)).

##### [LetDef](../metatheory/Arta/Rules.lean#L469)

<!-- BEGIN GENERATED generated/rules.md#LetDef -->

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

<!-- END GENERATED -->

##### [Split](../metatheory/Arta/Rules.lean#L484)

<!-- BEGIN GENERATED generated/rules.md#Split -->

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

<!-- END GENERATED -->

**One rule for each construct.** A textbook reader may consult the goal to interpret “Now suppose $`\varphi`$”. Arta consults it when translating an unmarked supposition ([Section 4.5](#45-binders-definitions-witnesses-and-parts)). Once the sentence has been translated, its core construct determines the rule. The goal still determines whether the premises hold. For example, [Let](#let), [Suppose](#suppose), [Take](#take), [Split](#split) and [J-Tuple](#j-tuple) read the head of the goal through $`\searrow`$, and [Show](#show) compares with $`\equiv`$.

**Claims.** [Have](#have) checks the obligation at $`\varphi`$, checks the continuation with the label $h$ added to the telescope, and assembles $`\mathtt{note}\ e_1\ (\lambda h\mathpunct{.}\, e_2)`$. Its last premise is an occurrence test on the continuation: a claim marked $`\mathsf{arg}`$ is a step of the argument, and its fact must occur in the term of what follows; a claim marked $`\mathsf{remark}`$ is an aside, and it need not. In Bessel's proof, all four outer claims are steps. The label $`h_1`$ occurs in the term of $`b_1`$; $`h_2`$ occurs in that of $`h_3`$, through $`\mathsf{this}`$; $`h_3`$ occurs in that of $`h_4`$; and $`h_4`$ occurs in that of $`b_1`$, through $`\mathtt{pythagoras}\ \mathsf{this}`$.

**The final claim.** [Show](#show) proves the goal itself: it requires the stated formula to be $`\equiv`$ to the goal, and its term is the term of its obligation. In Bessel's proof, the elaborator supplies each chain's $`\mathsf{show}`$ formula. It writes the last inequality in the goal's $`\le`$ direction. In both chains the supplied formula equals the goal, so $`\varphi \equiv G`$ holds by reflexivity. [Suffices](#suffices) reduces the goal to $`\varphi`$, with an obligation at $`\varphi \to G`$; “It suffices to show $`\varphi`$” becomes it, and Bessel's proof has none.

### 4.5. Binders, definitions, witnesses and parts

The remaining rules of [Figure 5](#figure-5-proof-rules) explain how to introduce a variable, hypothesis or definition, work with a witness, or prove the parts of a structured goal. In particular, Take supplies the witness and checks the instantiated goal in the same telescope. A written name denotes the latest binder of that name, every binder is a distinct variable, terms are taken up to renaming of bound variables, and substitution avoids capture. The surface language adds one restriction: a sentence never binds a name again while that name is in scope. A name that a sentence introduces must not already be a variable, fact or definition of the telescope. That covers `Let` and `Define`, `Choose` and `For each`, a naming clause, a case pattern, an induction's `m = e`, and a binder of the theorem's heading. The same holds for a name the checker derives that the text can write, such as `x_def` or an induction hypothesis `ihk`: none may take a name the author chose. The conventional names are the exception among themselves. `this` always denotes the latest fact, so a later sentence issues it again. `ih` denotes the hypothesis of the innermost induction in scope, and `ihk` the hypothesis for the field `k` of the innermost induction that has one. So an inner induction issues `ih` again, and issues `ihk` again only if it has a field `k`. Induction and case analysis consume the variable they analyze, so an arm may name it again. Names the text cannot write are exempt, a name is free again once its block ends, and binders inside a formula follow Lean.

**Variables and hypotheses.** [Let](#let) and [Suppose](#suppose) expose a binder of the goal through $`\searrow`$ and require the written domain to be $`\equiv`$ to the exposed one. In Bessel's proof, “Let $`k \in \mathtt{Fin}\ m`$” is checked against the goal $`\forall k,\ \langle\!\langle w, e\,k\rangle\!\rangle = 0`$ of the block, whose head is the product $`\Pi k{:}\mathtt{Fin}\ m\mathpunct{.}\, \langle\!\langle w, e\,k\rangle\!\rangle = 0`$; the domains agree, and the continuation is checked against $`\langle\!\langle w, e\,k\rangle\!\rangle = 0`$ with $k$ in the telescope. Its term is $`\lambda k{:}\mathtt{Fin}\ m\mathpunct{.}\, e`$. Against a product $`\Pi y{:}\varphi'\mathpunct{.}\, G'`$, “Suppose $`\varphi`$” introduces a hypothesis $h$ when $`\varphi\equiv\varphi'`$. Its continuation has goal $G'[h/y]$.

**Definitions.** [LetDef](#letdef) reads the term $a$ to $d$, of type $A$, and checks the continuation with the definition $`x{:}A{:=}d`$ and its marked equation $`x_{\mathit{def}} : x = d`$ added. After $`\mathsf{let}`$, $x = a$ is a binding, and the binding provides the fact $`x_{\mathit{def}}`$. The assembled term is $`\mathsf{let}\ x{:}A := d;\ \mathtt{note}\ (\mathtt{Eq.refl}\ x)\ (\lambda x_{\mathit{def}}\mathpunct{.}\, e)`$. Under the $`\mathsf{let}`$, $x$ unfolds to $d$, so $`\mathtt{Eq.refl}\ x`$ proves the equation. The whole term proves the goal. In Bessel's proof, the telescope at line 20 is therefore $`\Gamma_B`$ followed by $u$, $`u_{\mathit{def}}`$, $w$, $`w_{\mathit{def}}`$, $`h_1`$, $`h_2`$, $`h_3`$ and $`h_4`$. Membership in $`\mathrm{eqn}(x)`$ requires the mark. A hypothesis that merely states $x = d$ has no such mark, and $`\mathsf{this}`$ skips the marked fact $`x_{\mathit{def}}`$.

**Witnesses.** Bessel's proof has no existential, so we take the witnesses from a short proof about two surjections. Let $`f : A \to B`$ and $`g : B \to C`$, with (1) for every $`b \in B`$ some $`a \in A`$ with $`f\,a = b`$, and (2) for every $`c \in C`$ some $`b \in B`$ with $`g\,b = c`$; then for every $`c \in C`$ there is $`x \in A`$ with $`g\,(f\,x) = c`$. The proof reads “Let $`c \in C`$. By (2), there is $`b \in B`$ such that $`g\,b = c`$. By (1), there is $`a \in A`$ such that $`f\,a = b`$. Take $x = a$. Hence $`g\,(f\,a) = c`$.” With $`h_f`$ and $`h_g`$ the facts (1) and (2), its sentences elaborate to

$$
\begin{array}{l}
\mathsf{let}\ c{:}C\mathpunct{.}\thinspace \ \mathsf{choose}\ (\mathsf{plain}; h_g; \emptyset)\ \ b{:}B,\ h_1 {:}\thinspace  g\thinspace b = c\ \ \mathsf{by}\ \ h_g\thinspace c\mathpunct{.}\thinspace \cr
\mathsf{choose}\ (\mathsf{plain}; h_f; \emptyset)\ \ a{:}A,\ h_2 {:}\thinspace  f\thinspace a = b\ \ \mathsf{by}\ \ h_f\thinspace b\mathpunct{.}\thinspace \cr
\mathsf{take}\ a\mathpunct{.}\thinspace \ \mathsf{show}\ (\mathsf{hence}; \emptyset; \emptyset)\ \ g\thinspace (f\thinspace a) = c\ \ \mathsf{by}\ \ \mathtt{Eq.trans}\ (\mathtt{congrArg}\ g\ h_2)\ h_1,
\end{array}
$$

and the checker assembles

$$
\lambda c{:}C\mathpunct{.}\thinspace  \mathtt{choose}\ (h_g\thinspace c)\ \bigl(\lambda b\thinspace h_1\mathpunct{.}\thinspace
\mathtt{choose}\ (h_f\thinspace b)\ \bigl(\lambda a\thinspace h_2\mathpunct{.}\thinspace  \mathtt{take}\ a\space
(\mathtt{Eq.trans}\ (\mathtt{congrArg}\ g\ h_2)\ h_1)\bigr)\bigr),
$$

where $`\mathtt{Eq.trans}`$ and $`\mathtt{congrArg}`$ are named as in Lean's library and implicit arguments are elided. [Choose](#choose) checks its obligation at $`\exists b{:}B\mathpunct{.}\, g\,b = c`$ and requires $b$ or $`h_1`$ to occur in the term of what follows; both do. Its rule constant $`\mathtt{choose}`$ is Lean's $`\mathtt{Exists.elim}`$, not a choice function. [Take](#take) exposes the existential goal through $`\searrow`$ and checks the continuation at the instance $`g\,(f\,a) = c`$; its constant $`\mathtt{take}`$ is $`\mathtt{Exists.intro}`$.

**Parts.** [Split](#split) proves a structure proposition with one constructor, such as a conjunction or an equivalence, one part at a time, each later part seeing the earlier ones as facts. Labeled parts “(a) $`\ldots`$ (b) $`\ldots`$” become it.

**Proof by contradiction.** Suppose the goal is $`\neg x`$. The host defines $`\mathtt{Not}`$ so that $`\mathrm{whnf}`$ exposes $`x \to \mathtt{False}`$. Thus “Suppose, for a contradiction, that $x$” becomes $`\mathsf{suppose}\ h{:}x`$, leaving the goal $`\mathtt{False}`$.

At a goal $P$, “Suppose, for a contradiction, that $`\neg P`$” and “Suppose not” use the library's classical result $`r : \neg\neg P \to P`$. The elaboration first inserts $`\mathsf{suffices}\ (\mathsf{plain}; \emptyset; r)\ \neg\neg P\ \mathsf{by}\ r`$. The reason cites the classical result. Now $`\mathsf{suppose}\ h{:}\neg P`$ introduces the hypothesis of $`\neg P \to \mathtt{False}`$. Neither core rule needs to name $`\mathtt{Not}`$ or $`\mathtt{False}`$.

An unmarked “Suppose $`\varphi`$” tries the implication reading first. If the goal exposes a product whose domain is $`\equiv`$ to the proposition $`\varphi`$, the sentence introduces the hypothesis, even when the rest of the goal depends on it. Otherwise, if $`\varphi`$ is the negation of the goal up to $`\equiv`$, the translation inserts the $`\mathsf{suffices}`$ step. If both readings fail, the checker refuses the sentence.

The words “for a contradiction” require the goal after the supposition to be $`\mathtt{False}`$. The surface checker can inspect that goal at the position given by the outline theorem ([Section 6](#6-soundness-and-the-outline-theorem)). A supposition marked or inferred as a contradiction also requires $h$ to occur in the normalized term of the continuation, the same surface occurrence test as for a claim marked $`\mathsf{arg}`$ ([Section 4.1](#41-reasons-and-the-occurrence-test)). An unmarked “Suppose $`\varphi`$” read as the hypothesis of an implication requires no such occurrence. The goal $`\mathtt{False}`$ is internal. In stated syntax, the surface checker refuses $`\mathtt{True}`$, $`\mathtt{False}`$, and propositional $`\top`$ or $`\bot`$ in any authored proposition position, including connective and quantifier subformulas and propositional binder or choice domains.

### 4.6. Case analysis and induction

Case analysis on a disjunction, substitution along an equation and induction on a natural number are one construct in the calculus, $`\mathsf{cases}`$, applied to different *declared eliminators* ([Figure 6](#figure-6-case-analysis)). Bessel's proof has no case analysis, so this subsection uses two other proofs.

**Declared eliminators.** The library registers an eliminator $E$ of $`\Sigma`$ at one list of universe levels. Its type at that instance must be $`\Pi(w_1{:}W_1) \ldots (w_N{:}W_N)\mathpunct{.}\, C\,z_1 \ldots z_k`$ and each binder has one role: a *parameter*; the one *motive* $C$, of type $`\Pi\bar{z}{:}\bar{Z}\mathpunct{.}\, \mathtt{Prop}`$; a *minor premise*, one for each case; a *target* $`z_j`$, whose type is the $j$-th domain of the motive's type at the earlier targets; or the *side premise*, at most one. The codomain is the motive at the targets, in order. For example, $`\mathtt{Or.elim} : \Pi\{a\ b\ c : \mathtt{Prop}\}\mathpunct{.}\, a \vee b \to (a \to c) \to (b \to c) \to c`$ has the parameters $a$ and $b$, the motive $c$, which has no domains, no target, the side premise $`a \vee b`$, and two minor premises, one for each case. The sentence “We consider the cases of $h$”, where $`h : P \vee Q`$, has empty target and `for` lists. Writing $`R_0 = (\mathsf{plain}; \emptyset; \emptyset)`$ for the plain reason with empty citation lists, we obtain this core proof.

```text
cases [] for [] via Or.elim [P, Q] (reason R₀, side some h) {
  inl h_P · p₁
  inr h_Q · p₂
}
```

The justification $h$ proves the side premise.

The *displayed order* of the binders is the parameters in their declared order, the motive, the minor premises in the order of the cases, the targets, and the side premise, if present. The term $`E^c = \lambda\bar{w}^c\mathpunct{.}\, E\,w_1 \ldots w_N`$ abstracts in displayed order and applies $E$ in declared order. Its *displayed type* has codomain $`C\,\bar{z}`$. In displayed order it binds the parameters, motive and targets by dependent products and takes each minor premise and the optional side premise by a non-dependent arrow.

The declaration must satisfy three conditions. (D0) The type of a parameter mentions only parameters. (D1) Neither a target nor the side premise's variable is free in the type of the motive or of a minor premise. (D2) No minor premise's variable is free in the type of a later binder in declared order. Given this declaration shape, with distinct binder names and $E$ declared at its type in a well-formed signature, the conditions are necessary and sufficient for $E^c$ to have the displayed type in the empty telescope. Lemmas `D1` and `D4` in [`Arta/TelescopeLemmas.lean`](../metatheory/Arta/TelescopeLemmas.lean) prove sufficiency and necessity, respectively.

For example, consider $`E : \Pi(C : \mathtt{Prop})(h : C)\mathpunct{.}\, (h=h) \to C`$, with minor premise $h$ and side premise $h=h$. Even though $E^c$ has this dependent product type, its displayed type $`\Pi(C : \mathtt{Prop})\mathpunct{.}\, C \to (h=h) \to C`$ leaves $h$ free. This is why necessity requires the arrow at a minor premise. The conditions admit $`\mathtt{Or.elim}`$ and $`\mathtt{Eq.subst}`$, whose side premise or target is declared before a minor premise. They exclude a principle whose premises mention its target, such as $`\Pi(C : \mathtt{Bool} \to \mathtt{Prop})\ (z : \mathtt{Bool})\mathpunct{.}\, (z = \mathtt{true} \to C\,\mathtt{true}) \to (z = \mathtt{false} \to C\,\mathtt{false}) \to C\,z`$, which is applied as a result or proved by the library in the displayed shape.

#### Figure 6. Case analysis

In the notation for Cases, $r$ counts parameters, $m$ counts arms, and $`c_i`$ names a case. The superscript in $E^c$ marks the reordering of the declared binders $`w_j`$. $`M_i`$, $`\bar{Z}`$ and $Q$ are the declared types at the read parameters. With no targets, $`\bar{x}`$, $`\bar{v}`$ and $`\Delta`$ are empty. The `parameterRead` field of [CasesInstance](#casesinstance) checks each written $`b_j`$ as stated at its parameter type with the readings $`b'_1,\ldots,b'_{j-1}`$ substituted for the preceding parameters. The `canonicalTyped` field folds the minor arrows over the dependent product that binds the targets. The body of that product is the motive applied to the targets, preceded by an arrow from $Q$ when there is a side premise. In each arm, [`Exposes`](#exposes) opens the indicated binders and takes the weak-head normal form of the remaining body before matching the motive application. The names of $`\Delta`$ in arm $i$ denote the entries of $`\Delta_i`$, and the renaming takes a mark with it.

The equation for [`CasesInstance.assembled`](#casesinstanceassembled) constructs the argument list $`\hat{g}`$ in the local variable `args`. The list consists of $`\bar{b}'`$, $`C_0`$, $`a_1 \ldots a_m`$, $`\bar{x}`$ and, when present, $`e_0`$, each at the position that $E$'s declaration gives its binder. With no side premise, the surface sentence supplies neither a reason nor a justification, as in [Figure 7](#figure-7-a-worked-induction). The core node still stores $R$, which the rule tests only at a side obligation.

##### [Cases](../metatheory/Arta/Rules.lean#L495)

<!-- BEGIN GENERATED generated/rules.md#Cases -->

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

<!-- END GENERATED -->

**The motive.** The telescope $`\Delta`$ collects the entries that depend on a target, with any variables that the sentence generalizes by its $`\mathsf{for}`$ list. For variables $`\bar{x}`$ of $`\Gamma`$, $`\mathrm{dep}(\bar{x}; \Gamma)`$ is the least set of entries of $`\Gamma`$ that mention a variable of $`\bar{x}`$ or a member of the set, as a telescope in $`\Gamma`$'s order. For a telescope $`\Delta`$, the terms $`\Pi\Delta\mathpunct{.}\, G`$ and $`\lambda\Delta\mathpunct{.}\, e`$ bind a variable or fact by $`\Pi`$ or $`\lambda`$ and a definition by $`\mathsf{let}`$, and $`\langle\Delta\rangle`$ is the list of the variables and facts of $`\Delta`$, in order, definitions omitted. The motive $`C_0`$ abstracts the goal over fresh copies of the targets and of $`\Delta`$. In arm $i$, the entries of $`\Delta_i`$ are bound with $`\bar{y}_i`$, and the names of $`\Delta`$ denote them. The rule fixes $`\Delta`$ from the targets, the variables listed after $`\mathsf{for}`$, and their dependents. It checks the type of $`C_0`$ separately. For example, if $h:P(n)$ occurs in the telescope and the goal $G$ is closed, the constant motive $`\lambda n^\circ\mathpunct{.}\, G`$ is well typed. Induction on $n$ still requires $`\Delta`$ to include $h$.

Conversely, take $`\Gamma = m{:}\mathbb{N},\ x{:}\mathtt{Fin}\ m`$ and $`G = \mathtt{Eq}\ (\mathtt{Fin}\ m)\ x\ x`$. With target $x$ and $m$ listed after $`\mathsf{for}`$, the rule gives $`\Delta=(m)`$. The motive binds $`x^\circ`$ at $`\mathtt{Fin}\ m`$, but its renamed goal requires $`x^\circ : \mathtt{Fin}\ m^\circ`$. The typing premise for $`C_0`$ rejects it.

[Figure 7](#figure-7-a-worked-induction) instantiates the rule for the sentence “We use induction on $n$, for every $m$” in a proof that $`n \le m`$ gives some $d$ with $n + d = m$. The eliminator takes no parameters and has no side premise. The construct therefore records `side none`, for which the reason $R_0$ is unused. The $`\mathsf{for}`$ list puts $m$ in $`\Delta`$. The hypothesis $`h:n\le m`$ also belongs to $`\Delta`$ because its type mentions $n$ and $m$. Each arm keeps the original telescope $`\Gamma`$ and gains the copies $`m^\circ`$ and $`h^\circ`$. Inside the arm, the names $m$ and $h$ refer to these copies. The induction hypothesis has the type $`C_0\,k`$, a $`\beta`$-redex that is $`\equiv`$ to $`\Pi(m^\circ{:}\mathbb{N})\mathpunct{.}\, k \le m^\circ \to \exists d{:}\mathbb{N}\mathpunct{.}\, k + d = m^\circ`$. Leaving the $`\mathsf{for}`$ list empty gives another well-typed motive. Then $`\Delta=(h)`$ and the induction hypothesis holds only at the original $m$. With the list, the assembled term applies $`E\,C_0\,a_1\,a_2\,n`$ to the original entries $m$ and $h$.

#### Figure 7. A worked induction

| Part of the rule | Instantiation |
| --- | --- |
| telescope, goal | $`\Gamma = n : \mathbb{N},\ m : \mathbb{N},\ h : n \le m`$<br>$`G = \exists d{:}\mathbb{N}\mathpunct{.}\, n + d = m`$ |
| eliminator | $`E : \Pi(C : \mathbb{N} \to \mathtt{Prop})\mathpunct{.}\, C\,0 \to (\Pi k{:}\mathbb{N}\mathpunct{.}\, C\,k \to C\,(k+1)) \to \Pi z{:}\mathbb{N}\mathpunct{.}\, C\,z`$ |
| proof | $`\mathsf{cases}\ [n]\ \mathsf{for}\ [m]\ \mathsf{via}\ E\ []\ (\mathsf{reason}\ R_0,\ \mathsf{side}\ \mathsf{none})\ \{\,\mathit{zero}\mathpunct{.}\, p_1 \quad \mathit{succ}\ k\ \mathit{ih}\mathpunct{.}\, p_2\,\}`$ |
| targets, dependents | $`\bar{x} = n,\quad \bar{v} = m,\quad \mathrm{dep}(n, m; \Gamma) = (h),`$<br>$`\Delta = (m, h),\quad \langle\Delta\rangle = m, h`$ |
| copies | $`\Delta^\circ = (m^\circ : \mathbb{N},\ h^\circ : n^\circ \le m^\circ)`$<br>$`G^\circ = \exists d{:}\mathbb{N}\mathpunct{.}\, n^\circ + d = m^\circ`$ |
| motive | $`C_0 = \lambda n^\circ{:}\mathbb{N}\mathpunct{.}\, \Pi(m^\circ{:}\mathbb{N})\mathpunct{.}\, \Pi(h^\circ{:}n^\circ \le m^\circ)\mathpunct{.}\, \exists d{:}\mathbb{N}\mathpunct{.}\, n^\circ + d = m^\circ`$ |
| arm  $`\mathit{zero},\ \tau = 0`$ | $`\Gamma,\ m^\circ : \mathbb{N},\ h^\circ : 0 \le m^\circ`$<br>$`\quad \vdash\; p_1 \Leftarrow \exists d{:}\mathbb{N}\mathpunct{.}\, 0 + d = m^\circ \leadsto e_1`$<br>$`a_1 = \lambda m^\circ\,h^\circ\mathpunct{.}\, e_1`$ |
| arm  $`\mathit{succ},\ \tau = k+1`$ | $`\Gamma,\ k : \mathbb{N},\ \mathit{ih} : C_0\,k,\ m^\circ : \mathbb{N},\ h^\circ : k+1 \le m^\circ`$<br>$`\quad \vdash\; p_2 \Leftarrow \exists d{:}\mathbb{N}\mathpunct{.}\, (k+1) + d = m^\circ \leadsto e_2`$<br>$`a_2 = \lambda k\,\mathit{ih}\mathpunct{.}\, \lambda m^\circ\,h^\circ\mathpunct{.}\, e_2`$ |
| assembled term | $`(E\ C_0\ a_1\ a_2\ n)\ m\ h,`$<br>$`\text{where}\quad E\ C_0\ a_1\ a_2\ n : C_0\,n \;\equiv\; \Pi\Delta\mathpunct{.}\, G`$ |

An instance of [Cases](#cases) for induction on $n$, for every $m$. We computed the motive, arm goals and final application by hand. The arm proofs $`p_1,p_2`$ and their terms $`e_1,e_2`$ remain parameters. The checker has not verified a derivation or a closed proof term for this instance.

## 5. The checker and Lean's kernel

The checker takes the bytes of the book. For each theorem it also receives a derivation from an untrusted elaborator and the declaration accepted by the kernel, with its type and value. The checker parses the bytes itself and translates each sentence to the core. It follows this translation through the rules, taking the recorded terms from the derivation. At each step it recomputes the telescope, goal, restriction, closure and occurrence set as needed. It asks the kernel to check typing, definitional equality and weak-head reduction, and assembles the proof term $e$.

Finally the checker closes the statement and $e$ over the starting telescope. It compares them to the type and value of the accepted declaration, respectively. It requires structural agreement up to bound names. This comparison identifies the assembled term with the one the kernel checked.

**What the kernel checks.** The kernel checks each read or supplied term where the rule requires it, including a closer's term in its restricted telescope and signature. It decides the $`\equiv`$ and $`\searrow`$ premises and checks the closed term at the statement. The Arta checker inspects terms and parse trees to decide the reasons, the “free in” premises, and the conditions $`\mathrm{raw}`$ and $`\mathrm{stated}`$. It also checks where arguments come from (H6). In a stated term, each non-instance proof argument must be a fact of the telescope whose formula is exactly the argument's type. The checker limits instance resolution to the instances offered by $L$.

The released Bessel example records a run of Arta Lean, in [`../checker/`](../checker/README.md), whose parser for indexed manuscripts covers the theorem and proof forms used in the examples. The file [`checker-record.json`](../examples/bessel_6_26/checker-record.json) reports 18,250 kernel calls and agreement between the reconstructed term and the declaration that the kernel accepted. Replaying the run requires that version of Arta Lean and the imported libraries.

**The trusted base.** The verdict depends on six things. The first two are (1) Lean's kernel and its three standard axioms and (2) the host reader, including the notations, coercions, instances and term elaborators exported by the imports. The reader determines which expression a written formula denotes.

On the Arta side, we trust (3) the parser, the translation of sentences to the core, and the conditions $`\mathrm{raw}`$ and $`\mathrm{stated}`$, and (4) the checker and its compilation. For the library we trust (5) the statements of the rule constants and of the core results, and (6) the interfaces of the imports. Each interface includes the exported statements, the eliminator and closer declarations, the $`\mathrm{eqn}`$ sets, and the tables that fix the scope of the book's items. Imported notations, elaborators and closers also supply code that runs while the checker reads the book. The checker verifies the terms supplied by the author, the elaborator that proposes witnesses, and the closers.

## 6. Soundness and the outline theorem

In *Checking What a Proof Says About Itself* [[9]](#ref-9) we explain the proofs of soundness and the outline theorem formalized in [`metatheory`](../metatheory/README.md). Fix an item with $U$ universe parameters and a host $H$ with the fields of [Host](#host) in Appendix A. The hypothesis [Setup](#setup) requires a well-formed signature $`\Sigma`$ closed under $`\mathrm{cl}`$ ([Section 4.3](#43-closers)). The signature must declare the nine constants of [Figure 3](#figure-3-the-core-grammar-and-constants) at their displayed types for every level $u$ in scope at $U$ and contain the core results and every declared closer theory $`\Theta_\kappa`$. Let $`\Gamma`$ be well formed at $`\Sigma;U`$ and $G$ a proposition in $`\Gamma`$. Fix a derivation that checks $p$ at $G$ and assembles $e$. Soundness ($`T1^+`$) gives $`\Sigma;U;\Gamma\vdash e:G`$. [`T1_P`](../metatheory/Arta/Soundness.lean#L145)

Part (a) of the outline theorem ($T2$) locates a subterm of $e$ at each proof or obligation position of this derivation. A position is the path from the root to that proof or obligation. Opening the enclosing binders gives the term at that position. Soundness gives its claimed type in that position's telescope. Part (b) follows from the rule premises alone, without host assumptions. Every obligation's term meets its reason. For $`\mathsf{have}^{\mathsf{arg}}`$, the claim's label occurs free in the continuation's term. For $`\mathsf{choose}`$, the witness or the label of its property occurs there.

Part (c) applies at the obligation that *owns* a closer call ([`ObligationOwnsCloser`](../metatheory/Arta/OutlineCloser.lean#L145)). From [O-Just](#o-just) one reaches [J-Closer](#j-closer) directly or through [J-App](#j-app), [J-Tuple](#j-tuple), [A-Closer](#a-closer) and [A-Just](#a-just). Ownership stops at a block. For example, the call to `rw` on line 21 of [Figure 1](#figure-1-bessels-proof-text) belongs to the obligation for link $`b_1`$ inside the block. Form the restriction of [Section 4.3](#43-closers) with the owner's telescope and the call's own expected formula. Every fact free in the returned term belongs to the restricted telescope, and every result it mentions belongs to the restricted signature. Each fact free in a bracketed reading occurs free in the returned term. Each result $`r\notin\Sigma_0`$ that occurs in a bracketed reading must also occur as a constant in the returned term. These bounds use only the scoping of free variables and constants (H1). Neither (b) nor (c) requires `Setup`. [`T2`](../metatheory/Arta/Metatheory.lean#L31)

[Appendix A](#a-the-host-assumptions) states the host assumptions. The mechanization also assumes that typing and equality ignore equation marks on assumptions and that a typed term and its type have no dangling bound indices. Of the two H6 checks on argument origins in [Section 5](#5-the-checker-and-leans-kernel), the optional extension `FullHost` specifies the one on non-instance proof arguments. The library's restriction on instance resolution is a separate checker obligation. Both metatheorems quantify over `Host`.

The library registers single-constructor types and eliminators one universe instance at a time. It must also ensure that each member of $`\mathrm{eqn}(f)`$ is a declared result mentioning $f$, and that the four rule constants belong to $`\Sigma_0`$. Finally, the checker must verify the marks in the starting telescope. Each must be on a fact stating the equation of the earlier definition it names. [Section 4.1](#41-reasons-and-the-occurrence-test) · [Reading and setup](#reading-and-setup) · [Scope of the mechanization](../metatheory/METATHEORY-LIMITS.md)

Soundness establishes a typing judgment of $H$. Appendix A gives the status of its assumptions for Lean. No verdict rests on them: for a particular proof in Lean, the checker submits the assembled term to Lean's kernel. [Host assumptions](#a-the-host-assumptions)

### What is not here

The surface language's elaboration is described here only by example, on the sentences of [Figure 1](#figure-1-bessels-proof-text) and [Table 1](#table-1-textbook-sentences-and-core-constructs), and the scope of a book is specified separately.

We currently prove soundness and the outline theorem in Lean. A future goal is metacircularity, with both proofs written in Arta and checked by Arta’s own engine.

## A. The host assumptions

[Table 2](#table-2-host-fields-and-what-is-known-of-lean) lists what the rules assume of the host theory $H$. [Table 3](#table-3-additional-host-and-signature-fields) gives the optional extension `FullHost` and the requirements on the signature in `Setup`. The equality judgment $`\Sigma;U;\Gamma\vdash a\equiv b`$ requires a common type for $a$ and $b$.

### Table 2. Host fields and what is known of Lean

<!-- BEGIN GENERATED generated/host.md#Host assumptions -->

Σ; U; Γ ⊢ a : A denotes typing. Σ; U; Γ ⊢ a ≡ b denotes typed equality. U counts the universe parameters of the item. WFtel(Σ; U; Γ) checks its telescope at U. WFsig(Σ) checks each declaration under its own universe parameters. The rows labeled Marks describe equation marks on telescope entries. FullHost inherits the fields of Host. [Auxiliary definitions][definitions]

<!-- END GENERATED -->

| Label | Fields in Lean | What is known of Lean |
| --- | --- | --- |
| P0 | [`typing`](../metatheory/Arta/Host.lean#L190), [`P0_const`](../metatheory/Arta/Host.lean#L201), [`P0_var`](../metatheory/Arta/Host.lean#L204), [`P0_app`](../metatheory/Arta/Host.lean#L206), [`P0_lam`](../metatheory/Arta/Host.lean#L208), [`P0_let`](../metatheory/Arta/Host.lean#L211), [`P0_piProp`](../metatheory/Arta/Host.lean#L214) | Assumed |
| H1 | [`H1_free`](../metatheory/Arta/Host.lean#L217), [`H1_const`](../metatheory/Arta/Host.lean#L219), [`H1_bound`](../metatheory/Arta/Host.lean#L221), [`H1_level`](../metatheory/Arta/Host.lean#L223) | Assumed |
| H2 | [`H2_type`](../metatheory/Arta/Host.lean#L225), [`H2_equal`](../metatheory/Arta/Host.lean#L227), [`H2_sigType`](../metatheory/Arta/Host.lean#L229) | Assumed |
| H3 | [`H3_type`](../metatheory/Arta/Host.lean#L232), [`H3_equal`](../metatheory/Arta/Host.lean#L235), [`H3_wf`](../metatheory/Arta/Host.lean#L238) | Assumed |
| X1 | [`X1`](../metatheory/Arta/Host.lean#L283) | Assumed |
| H4 | [`equal`](../metatheory/Arta/Host.lean#L192), [`equal_typed`](../metatheory/Arta/Host.lean#L241), [`H4_refl`](../metatheory/Arta/Host.lean#L243), [`H4_symm`](../metatheory/Arta/Host.lean#L245), [`H4_trans`](../metatheory/Arta/Host.lean#L247), [`H4_beta`](../metatheory/Arta/Host.lean#L249), [`H4_let`](../metatheory/Arta/Host.lean#L251), [`H4_local`](../metatheory/Arta/Host.lean#L253), [`H4_const`](../metatheory/Arta/Host.lean#L257), [`H4_congr`](../metatheory/Arta/Host.lean#L260) | Assumed |
| H4a | [`H4a`](../metatheory/Arta/Host.lean#L263) | Assumed |
| H4b | [`H4b`](../metatheory/Arta/Host.lean#L265) | Rests on unique typing, Conjecture 7 of [[2]](#ref-2) |
| H5 | [`whnf`](../metatheory/Arta/Host.lean#L267), [`H5`](../metatheory/Arta/Host.lean#L269) | Assumed |
| H6 | [`ReaderState`](../metatheory/Arta/Host.lean#L271), [`OpenNames`](../metatheory/Arta/Host.lean#L273), [`read`](../metatheory/Arta/Host.lean#L275), [`H6_expected`](../metatheory/Arta/Host.lean#L277), [`H6_infer`](../metatheory/Arta/Host.lean#L279), [`statedTree`](../metatheory/Arta/Host.lean#L281) | Assumed |
| X2 | [`X2_pi`](../metatheory/Arta/Host.lean#L286), [`X2_let`](../metatheory/Arta/Host.lean#L291), [`X2_spine`](../metatheory/Arta/Host.lean#L295) | Assumed |
| X3 | [`X3_type`](../metatheory/Arta/Host.lean#L300) | Conjecture 10 of [[2]](#ref-2) |
| X4 | [`X4`](../metatheory/Arta/Host.lean#L303) | Assumed |
| X5 | [`X5`](../metatheory/Arta/Host.lean#L306) | Assumed |
| Marks | [`marks_type`](../metatheory/Arta/Host.lean#L195), [`marks_equal`](../metatheory/Arta/Host.lean#L198) | Assumed |

We state constant lookup (`P0_const`), scoping of levels in a term and its type (`H1_level`), and transparent unfolding (`H4_const`) in the item's universe context $U$. An earlier statement admitted a one-parameter constant instantiated at index $U$. The instance has the right arity, but Lean rejects it because the universe parameter at that index is undeclared. [Lean4Lean, Section 2.3](#ref-2) · [The Lean Language Reference](#ref-6)

The theorem [`Host.H6_wf`](../metatheory/Arta/Host.lean#L366) derives two consequences of a successful reading from the reader's typing judgments and X1. The telescope is well formed, and any supplied expected type has a sort.

#### [Host](../metatheory/Arta/Host.lean#L188)

<!-- BEGIN GENERATED generated/host.md#Host -->

The host supplies typing, equality, reduction and reading. Its contracts are the hypotheses of the metatheory. Scoping includes local closure for the chosen representation of terms.

| Label | Field | Statement | Meaning |
| --- | --- | --- | --- |
| P0 | `typing` | `Signature → Nat → Telescope → Term → Term → Prop` | P0. Σ; U; Γ ⊢ a : A is the host typing judgment. |
| H4 | `equal` | `Signature → Nat → Telescope → Term → Term → Prop` | H4. Σ; U; Γ ⊢ a ≡ b is the host equality judgment. |
| Marks | `marks_type` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), ∀ (Γ' : Telescope), List.map Entry.unmark Γ = List.map Entry.unmark Γ' → (Σ; U; Γ ⊢ a : A) ↔ (Σ; U; Γ' ⊢ a : A)` | Marks. Erasing equation marks on assumptions preserves host typing. |
| Marks | `marks_equal` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (b : Term), ∀ (Γ' : Telescope), List.map Entry.unmark Γ = List.map Entry.unmark Γ' → (Σ; U; Γ ⊢ a ≡ b) ↔ (Σ; U; Γ' ⊢ a ≡ b)` | Marks. Erasing equation marks on assumptions preserves host equality. |
| P0 | `P0_const` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (c : Name), ∀ (us : List Level), ∀ (A : Term), WFsig(Σ) → WFtel(Σ; U; Γ) → Declared Σ U c us A → Σ; U; Γ ⊢ c.⟨us⟩ : A` | P0. A declared constant has its instantiated type in a well-formed telescope. |
| P0 | `P0_var` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (e : Entry), ∀ (x : Name), WFtel(Σ; U; Γ) → e ∈ Γ → e.name = x → Σ; U; Γ ⊢ x : e.type` | P0. A local name has the type recorded in its telescope entry. |
| P0 | `P0_app` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (f : Term), ∀ (A : Term), ∀ (B : Term), ∀ (a : Term), (Σ; U; Γ ⊢ f : Π y : A · B) → (Σ; U; Γ ⊢ a : A) → Σ; U; Γ ⊢ f a : B[a/y]` | P0. Application substitutes the argument in the codomain. |
| P0 | `P0_lam` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (e : Term), ∀ (B : Term), ∀ (Γ : Telescope), ∀ (x : Name), ∀ (A : Term), x fresh for Γ → (Σ; U; Γ, x : A ⊢ e : B) → Σ; U; Γ ⊢ λ x : A · e : Π x : A · B` | P0. Abstracting a fresh name gives a function at the corresponding product type. |
| P0 | `P0_let` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (e : Term), ∀ (B : Term), ∀ (Γ : Telescope), ∀ (x : Name), ∀ (A : Term), ∀ (a : Term), x fresh for Γ → (Σ; U; Γ, x : A := a ⊢ e : B) → Σ; U; Γ ⊢ let x : A := a in e : let x : A := a in B` | P0. A local definition in the telescope can be discharged by a let. |
| P0 | `P0_piProp` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (A : Term), ∀ (u : Level), ∀ (x : Name), ∀ (B : Term), x fresh for Γ → (Σ; U; Γ ⊢ A : Sort u) → (Σ; U; Γ, x : A ⊢ B : Prop) → Σ; U; Γ ⊢ Π x : A · B : Prop` | P0. A dependent product with propositional codomain is a proposition. |
| H1 | `H1_free` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), ∀ (x : Name), (Σ; U; Γ ⊢ a : A) → x free in a → x ∈ Telescope.names Γ` | H1. Every free name of a typed term belongs to its telescope. |
| H1 | `H1_const` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), ∀ (c : Name), (Σ; U; Γ ⊢ a : A) → c occurs as a constant in a → SigContains Σ c` | H1. Every constant of a typed term belongs to its signature. |
| H1 | `H1_bound` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), (Σ; U; Γ ⊢ a : A) → Term.locallyClosedAt 0 a ∧ Term.locallyClosedAt 0 A` | H1. A typed term and its type have no dangling bound indices. |
| H1 | `H1_level` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), (Σ; U; Γ ⊢ a : A) → Term.levelsWF U a ∧ Term.levelsWF U A` | H1. Every universe parameter in the term and its type belongs to the item's context U. |
| H2 | `H2_type` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), ∀ (Γ' : Telescope), (Σ; U; Γ ⊢ a : A) → WFtel(Σ; U; Γ') → List.Sublist Γ Γ' → Σ; U; Γ' ⊢ a : A` | H2. Extending a well-formed telescope preserves typing. |
| H2 | `H2_equal` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (b : Term), ∀ (Γ' : Telescope), (Σ; U; Γ ⊢ a ≡ b) → WFtel(Σ; U; Γ') → List.Sublist Γ Γ' → Σ; U; Γ' ⊢ a ≡ b` | H2. Extending a well-formed telescope preserves equality. |
| H2 | `H2_sigType` | `∀ (S : Signature), ∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), WFsig(S) → WFsig(Σ) → List.Sublist S Σ → (S; U; Γ ⊢ a : A) → Σ; U; Γ ⊢ a : A` | H2. Extending a well-formed signature in declaration order preserves typing. |
| H3 | `H3_type` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Δ : Telescope), ∀ (e : Term), ∀ (B : Term), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), ∀ (x : Name), (Σ; U; Telescope.bind Γ x A ++ Δ ⊢ e : B) → (Σ; U; Γ ⊢ a : A) → Σ; U; Γ ++ Telescope.subst x a Δ ⊢ Term.subst x a e : Term.subst x a B` | H3. Substituting a typed term for a variable preserves typing. |
| H3 | `H3_equal` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Δ : Telescope), ∀ (e : Term), ∀ (f : Term), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), ∀ (x : Name), (Σ; U; Telescope.bind Γ x A ++ Δ ⊢ e ≡ f) → (Σ; U; Γ ⊢ a : A) → Σ; U; Γ ++ Telescope.subst x a Δ ⊢ Term.subst x a e ≡ Term.subst x a f` | H3. Substituting a typed term for a variable preserves equality. |
| H3 | `H3_wf` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Δ : Telescope), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), ∀ (x : Name), WFtel(Σ; U; Telescope.bind Γ x A ++ Δ) → (Σ; U; Γ ⊢ a : A) → WFtel(Σ; U; Γ ++ Telescope.subst x a Δ)` | H3. Substituting a typed term for a variable preserves telescope formation. |
| H4 | `equal_typed` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (b : Term), (Σ; U; Γ ⊢ a ≡ b) → ∃ (A : Term), (Σ; U; Γ ⊢ a : A) ∧ (Σ; U; Γ ⊢ b : A)` | H4. Equal terms have a common type. |
| H4 | `H4_refl` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), (Σ; U; Γ ⊢ a : A) → Σ; U; Γ ⊢ a ≡ a` | H4. Every typed term is equal to itself. |
| H4 | `H4_symm` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (b : Term), (Σ; U; Γ ⊢ a ≡ b) → Σ; U; Γ ⊢ b ≡ a` | H4. Host equality is symmetric. |
| H4 | `H4_trans` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (b : Term), ∀ (c : Term), (Σ; U; Γ ⊢ a ≡ b) → (Σ; U; Γ ⊢ b ≡ c) → Σ; U; Γ ⊢ a ≡ c` | H4. Host equality is transitive. |
| H4 | `H4_beta` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (A : Term), ∀ (b : Term), ∀ (a : Term), ∀ (T : Term), (Σ; U; Γ ⊢ (λ y : A · b) a : T) → Σ; U; Γ ⊢ (λ y : A · b) a ≡ b[a/y]` | H4. A typed application of a lambda equals its substituted body. |
| H4 | `H4_let` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (A : Term), ∀ (a : Term), ∀ (b : Term), ∀ (T : Term), (Σ; U; Γ ⊢ let y : A := a in b : T) → Σ; U; Γ ⊢ let y : A := a in b ≡ b[a/y]` | H4. A typed let equals its body with the definition substituted. |
| H4 | `H4_local` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (e : Entry), ∀ (x : Name), ∀ (a : Term), WFtel(Σ; U; Γ) → e ∈ Γ → e.name = x → e.value = some a → Σ; U; Γ ⊢ x ≡ a` | H4. A local definition equals its definiens. |
| H4 | `H4_const` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (d : Declaration), ∀ (a : Term), ∀ (us : List Level), WFsig(Σ) → WFtel(Σ; U; Γ) → d ∈ Σ → d.value = some a → List.length us = d.universeParams → (∀ (l : Level), l ∈ us → Level.wf U l) → Σ; U; Γ ⊢ d.name.⟨us⟩ ≡ Term.instantiateLevels us a` | H4. A transparent constant equals its body at the chosen universe instance. The universe-scope regressions use this clause to unfold a polymorphic constant in a monomorphic item and to check the transparent case of a realization. |
| H4 | `H4_congr` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (T : Term), ∀ (b : Term), ∀ (C : TermContext), (Σ; U; Γ ⊢ TermContext.fill C a : T) → (Σ; U; Γ ++ TermContext.binders C ⊢ a ≡ b) → Σ; U; Γ ⊢ TermContext.fill C a ≡ TermContext.fill C b` | H4. Replacing an equal subterm in a typed one-hole context preserves equality. |
| H4a | `H4a` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), ∀ (B : Term), (Σ; U; Γ ⊢ a : A) → (Σ; U; Γ ⊢ A ≡ B) → Σ; U; Γ ⊢ a : B` | H4a. A term can be typed at a definitionally equal type. |
| H4b | `H4b` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), ∀ (b : Term), (Σ; U; Γ ⊢ a : A) → (Σ; U; Γ ⊢ a ≡ b) → Σ; U; Γ ⊢ b : A` | H4b. A definitionally equal term has the same type. |
| H5 | `whnf` | `Signature → Nat → Term → Term` | H5. Compute weak-head normal form in the signature of the item. |
| H5 | `H5` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), (Σ; U; Γ ⊢ a : A) → Σ; U; Γ ⊢ a ≡ whnf[Σ; U](a)` | H5. A typed term is equal to its weak-head normal form. |
| H6 | `ReaderState` | `Type` | H6. The reader carries the elaboration state of the library. |
| H6 | `OpenNames` | `Type` | H6. The reader receives the names open at the input. |
| H6 | `read` | `Signature → Nat → ReaderState → OpenNames → Telescope → String → Option Term → Option Term` | H6. Read a written term in context, optionally at an expected type. |
| H6 | `H6_expected` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (L : ReaderState), ∀ (N : OpenNames), ∀ (Γ : Telescope), ∀ (s : String), ∀ (A : Term), ∀ (e : Term), read Σ U L N Γ s (some A) = some e → Σ; U; Γ ⊢ e : A` | H6. A successful reading at A has type A. |
| H6 | `H6_infer` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (L : ReaderState), ∀ (N : OpenNames), ∀ (Γ : Telescope), ∀ (s : String), ∀ (e : Term), read Σ U L N Γ s none = some e → ∃ (A : Term), Σ; U; Γ ⊢ e : A` | H6. A successful reading without an expected type has some type. |
| H6 | `statedTree` | `Signature → OpenNames → Telescope → String → Prop` | H6. This parse tree is admissible as a stated term. |
| X1 | `X1` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), (Σ; U; Γ ⊢ a : A) → WFtel(Σ; U; Γ) ∧ (∃ (u : Level), Σ; U; Γ ⊢ A : Sort u)` | X1. Typing implies telescope formation and a well-sorted type. |
| X2(a) | `X2_pi` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (A : Term), ∀ (B : Term), ∀ (T : Term), ∀ (x : Name), (Σ; U; Γ ⊢ Π y : A · B : T) → x fresh for Γ → ¬(x free in A) → ¬(x free in B) → (∃ (u : Level), Σ; U; Γ ⊢ A : Sort u) ∧ (∃ (v : Level), Σ; U; Γ, x : A ⊢ B[x/y] : Sort v) ∧ (T = Prop → Σ; U; Γ, x : A ⊢ B[x/y] : Prop)` | X2(a). Invert a product at a fresh name, retaining a propositional codomain when the product has type Prop. |
| X2(b) | `X2_let` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (A : Term), ∀ (a : Term), ∀ (B : Term), ∀ (x : Name), (Σ; U; Γ ⊢ let y : A := a in B : Prop) → x fresh for Γ → ¬(x free in B) → (Σ; U; Γ ⊢ a : A) ∧ (Σ; U; Γ, x : A := a ⊢ B[x/y] : Prop)` | X2(b). Invert a propositional let at a fresh name to type its value and opened body. |
| X2(c) | `X2_spine` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (head : Term), ∀ (T : Term), ∀ (as : List Term), ∀ (R : Term), GenerationHeadType Σ U Γ head T → HasBinders (List.length as) T → (Σ; U; Γ ⊢ head as… : R) → ∀ (i : Nat), ∀ (hi : i < List.length as), ∀ (A : Term), ∀ (B : Term), productPrefix T (List.take i as) = some (Π y : A · B) → Σ; U; Γ ⊢ as[i] : A` | X2(c). Each argument of an eligible head has the domain obtained after the preceding arguments. |
| X3 | `X3_type` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Δ : Telescope), ∀ (e : Term), ∀ (B : Term), ∀ (x : Name), ∀ (Γ : Telescope), ∀ (A : Term), (Σ; U; Telescope.bind Γ x A ++ Δ ⊢ e : B) → ¬(x free in e) → ¬(x free in B) → (∀ (d : Entry), d ∈ Δ → ¬(Telescope.mentions d x)) → Σ; U; Γ ++ Δ ⊢ e : B` | X3. Drop an assumption absent from the term, its type and the remaining entries. |
| X4 | `X4` | `∀ (Σ : Signature), ∀ (S : Signature), WFsig(Σ) → List.Sublist S Σ → ClosedIn Σ S → WFsig(S)` | X4. A closed subsequence of a well-formed signature is well formed. |
| X5 | `X5` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (A : Term), ∀ (a : Term), ∀ (T : Term), ∀ (R : Term), ∀ (b : Term), (Σ; U; Γ ⊢ let y : A := a in T : R) → (Σ; U; Γ ⊢ b : A) → (Σ; U; Γ ⊢ b ≡ a) → Σ; U; Γ ⊢ T[a/y] ≡ T[b/y]` | X5. Replacing the value of a typed let by an equal typed value gives equal body instances. |

<!-- END GENERATED -->

### Table 3. Additional host and signature fields

#### [FullHost](../metatheory/Arta/Host.lean#L312)

<!-- BEGIN GENERATED generated/host.md#FullHost -->

FullHost also requires the appendix's equality clauses for signature weakening and telescope strengthening, and its proof-argument clause for stated terms. H7 covers declaration blocks and H8 covers realizations. T1⁺ and T2 quantify over Host.

| Label | Field | Statement | Meaning |
| --- | --- | --- | --- |
| H2 | `H2_sigEqual` | `∀ (S : Signature), ∀ (Σ : Signature), ∀ (U : Nat), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (b : Term), WFsig(S) → WFsig(Σ) → List.Sublist S Σ → (S; U; Γ ⊢ a ≡ b) → Σ; U; Γ ⊢ a ≡ b` | H2. Extending a well-formed signature in declaration order preserves equality. |
| H6 | `nonInstanceProofArgument` | `Term → Term → Term → Prop` | H6. Identify a proof argument p : P of e outside instance-implicit positions. |
| H6 | `H6_proofArgument` | `∀ (Σ : Signature), ∀ (N : OpenNames), ∀ (Γ : Telescope), ∀ (s : String), ∀ (U : Nat), ∀ (L : ReaderState), ∀ (expected : Option Term), ∀ (e : Term), ∀ (p : Term), ∀ (P : Term), statedTree Σ N Γ s → read Σ U L N Γ s expected = some e → nonInstanceProofArgument e p P → ∃ (h : Name), p = h ∧ (∃ (entry : Entry), entry ∈ Γ ∧ entry.name = h ∧ entry.type = P ∧ entry.value = none ∧ (Σ; U; Γ ⊢ P : Prop) ∧ h free in e)` | H6. Such an argument of a stated reading is a fact of Γ at its exact formula and occurs in the result. |
| X3 | `X3_equal` | `∀ (Σ : Signature), ∀ (U : Nat), ∀ (Δ : Telescope), ∀ (e : Term), ∀ (f : Term), ∀ (x : Name), ∀ (Γ : Telescope), ∀ (A : Term), (Σ; U; Telescope.bind Γ x A ++ Δ ⊢ e ≡ f) → ¬(x free in e) → ¬(x free in f) → (∀ (d : Entry), d ∈ Δ → ¬(Telescope.mentions d x)) → Σ; U; Γ ++ Δ ⊢ e ≡ f` | X3. Drop an assumption absent from both sides of an equality and the remaining entries. |
| H7 | `acceptsBlock` | `Signature → Declaration → Signature → Signature → Prop` | H7. The host accepts a type declaration together with its constructors and other declarations. |
| H7 | `H7` | `∀ (Σ : Signature), ∀ (typeDeclaration : Declaration), ∀ (constructors : Signature), ∀ (other : Signature), acceptsBlock Σ typeDeclaration constructors other → WFsig(Σ ++ [typeDeclaration] ++ constructors ++ other) ∧ (∀ (d : Declaration), d ∈ constructors → d.unit = typeDeclaration.unit ∧ d.universeParams = typeDeclaration.universeParams)` | H7. An accepted block gives a well-formed extension whose constructors share its unit and universe arity. |
| H8 | `realizationUnits` | `Signature → List Name` | H8. Identify declaration units fixed by realizations. |
| H8 | `realizationFixed` | `Signature → List Name` | H8. Identify individual constants fixed by realizations. |
| H8 | `H8_type` | `∀ (S : Signature), ∀ (E : Signature), ∀ (U : Nat), ∀ (σ : (Name → List Level → Term)), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (A : Term), WFsig(S) → WFsig(E) → Realization(typing, equal, S, E, U, realizationUnits S, realizationFixed S, σ) → (S; U; Γ ⊢ a : A) → E; U; RealizedTelescope σ Γ ⊢ Term.realize σ a : Term.realize σ A` | H8. A realization between well-formed signatures transports typing. |
| H8 | `H8_equal` | `∀ (S : Signature), ∀ (E : Signature), ∀ (U : Nat), ∀ (σ : (Name → List Level → Term)), ∀ (Γ : Telescope), ∀ (a : Term), ∀ (b : Term), WFsig(S) → WFsig(E) → Realization(typing, equal, S, E, U, realizationUnits S, realizationFixed S, σ) → (S; U; Γ ⊢ a ≡ b) → E; U; RealizedTelescope σ Γ ⊢ Term.realize σ a ≡ Term.realize σ b` | H8. A realization between well-formed signatures transports equality. |

<!-- END GENERATED -->

`FullHost` adds equality under signature weakening ([`H2_sigEqual`](../metatheory/Arta/Host.lean#L314)) and telescope strengthening ([`X3_equal`](../metatheory/Arta/Host.lean#L324)). For a stated reading, [`nonInstanceProofArgument`](../metatheory/Arta/Host.lean#L317) identifies the proof arguments outside instance positions, and [`H6_proofArgument`](../metatheory/Arta/Host.lean#L320) requires each such argument to be a fact of the telescope at its exact formula.

The remaining fields govern declaration blocks ([`acceptsBlock`](../metatheory/Arta/Host.lean#L329), [`H7`](../metatheory/Arta/Host.lean#L332)) and realizations ([`realizationUnits`](../metatheory/Arta/Host.lean#L338), [`realizationFixed`](../metatheory/Arta/Host.lean#L340), [`H8_type`](../metatheory/Arta/Host.lean#L342), [`H8_equal`](../metatheory/Arta/Host.lean#L346)).

#### [Setup](../metatheory/Arta/Rules.lean#L10)

<!-- BEGIN GENERATED generated/host.md#Setup -->

The signature must be well formed and closed and contain the required constants and closer theories.

```text
Setup (H : Host) (L : Language H) (Σ : Signature) (U : Nat)
wellFormed : WFsig(Σ)
closed : SigClosed Σ
ruleConstants : ∀ (b : Builtin), ∀ (u : Level), Level.wf U u → Declared Σ U (Builtin.name b)
  (if
      b = Builtin.exists ∨
        b = Builtin.choose ∨ b = Builtin.take ∨ b = Builtin.eq ∨ b = Builtin.refl then
    [u]
  else [])
  (Builtin.type b u)
theories : ∀ (κ : Name), ∀ (Θ : List Name), L.closerTheory κ = some Θ → ∀ (c : Name), c ∈ Θ →
    SigContains Σ c
coreSubset : ∀ (c : Name), c ∈ L.core → SigContains Σ c
```

<!-- END GENERATED -->

[`wellFormed`](../metatheory/Arta/Rules.lean#L11), [`closed`](../metatheory/Arta/Rules.lean#L12), [`ruleConstants`](../metatheory/Arta/Rules.lean#L13), [`theories`](../metatheory/Arta/Rules.lean#L15), [`coreSubset`](../metatheory/Arta/Rules.lean#L16).

**Universes.** The host checks each declaration in the preceding signature at the declaration's own universe arity. For an opaque declaration it checks the type in the empty telescope. For a transparent declaration it checks the body at its type there. The declaration's own arity also governs its classification as data or a result. A monomorphic theorem can therefore use a polymorphic constant at a closed level. At a use site, P0 Const and H4 unfolding require the declared number of levels, with every parameter in those levels at an index $i<U$. The existential rules use the level of the witness type. LetDef uses the level of the definition's type for equality and reflexivity. A tuple and its constructor share the instance exposed by weak-head reduction, and case analysis uses the instance of its typed eliminator. A closer checks its term at the enclosing item's $U$. The optional `FullHost` transports typing and equality at the same $U$ between well-formed signatures. A realization respects equality of scoped instances of the same constant. [Level scope](#levelwf) · [Scope of a term](#termlevelswf) · [Signature formation](#sigwellformed) · [Realizations](#realization)

### Reading and setup

<!-- BEGIN GENERATED generated/host.md#Reading and setup -->

- **Binding and order.** P0 and X2 spell out freshness when opening binders. H1 also excludes dangling indices in terms and their types. H2 extends a telescope or signature by retaining its entries unchanged and in order. H5 applies beneath an exposed binder. Weak-head reduction can stop before a binder reachable by definitional equality.
- **H6.** A successful read gives a typing judgment by H6_expected or H6_infer. Applying X1 proves Host.H6_wf, which gives a well-formed telescope and a sort for any expected type. The appendix also requires the reader to resolve instance-implicit arguments from the instances offered by the library. The reader enforces this clause separately.
- **Written input.** Raw permits only declared node kinds and identifiers bound in the input, local to Γ, or resolved through open names to a non-eliminator constant of Σ. Stated further excludes facts, results and references. The model takes L.raw and H.statedTree as independent predicates.
- **Proof arguments.** FullHost supplies nonInstanceProofArgument. For each argument it identifies in a stated reading, H6_proofArgument requires a local fact at the argument’s exact formula that occurs free in the result.
- **Host and FullHost.** T1⁺ and T2 use Host. FullHost adds the equality clauses for signature weakening and telescope strengthening, the proof-argument clause for stated readings, H7 for declaration blocks and H8 for transport through realizations.

**Scope notes**

- **Registered instances.** In Language, the library registers single-constructor types and eliminators one universe instance at a time. J-Tuple and Split check the type and constructor declarations at the exposed instance. The library must ensure that they share a declaration unit and that the constructor belongs to Σ₀. Cases requires an eliminator registered at the instance it uses.
- **Core and equations.** Setup requires Σ to declare the four rule constants. The library must ensure that all four belong to Σ₀ and that every name in eqn(f) denotes a declared result that mentions f.
- **Root marks.** WellFormed permits arbitrary equation marks on assumptions. The checker must verify that each mark in the starting telescope names an earlier definition x : A := d and is on a fact of type Eq A x d. LetDef constructs such a fact when it introduces x.

<!-- END GENERATED -->

### The host assumptions for Lean

<!-- BEGIN GENERATED generated/host.md#Status for Lean -->

Checking the host assumptions against Lean4Lean’s declarative formalization exposed a defect in universe scope. A constant can receive the right number of levels even when one mentions an undeclared parameter. Lookup and transparent unfolding now require every supplied level to be in scope at the use site.

Unique typing, which would give H4b, remains open for Lean, as does telescope strengthening (X3). Section 2.5 of Carneiro’s *Lean4Lean* (TYPES 2025) gives unique typing as Conjecture 7 and strengthening as Conjecture 10, with the typed form in Corollary 11(2).

The equality judgment hides its common type. Conversion (H4a) and transitivity (H4_trans) in this form, and beta reduction from a typed application (H4_beta), remain conditional. X4 also remains open for closed subsignatures with bodyless opaque entries. The Prop clause of X2(a), application generation X2(c) and substitution into a let type X5 remain assumptions. H6 is a reader contract. Kernel checks address typing and scoping, while proof arguments and instance selection require reader checks.
<!-- END GENERATED -->

Under Conjecture 10, Corollary 11(2) gives strengthening for equality at a specified type. Taking both sides to be the same term gives strengthening for typing, the form assumed in X3. [Lean4Lean, Section 2.5](#ref-2)

For X4 an opaque body can mention a constant absent from its interface. The question is whether the retained interfaces still form a well-formed signature.

<a name="b-premises-and-assembled-terms"></a>

## B. Definitions used by the rules

<!-- BEGIN GENERATED generated/definitions.md#Definitions used by the rules -->

A record requires every listed field. A field written with := is fixed by its defining equality. In a defining equation, braces bind parameters inferred from the explicit arguments. In `H ⟦Σ; U; Γ ⊢ a : A⟧` and `H ⟦Σ; U; Γ ⊢ a ≡ b⟧`, H supplies the host typing and equality judgments in brackets. U counts the item’s universe parameters. In the equations below, `Term.occurs x t` means that x occurs free in t and `Term.constant c t` means that t mentions the constant c. The order of a list is significant, indices start at zero, and xs[i]! is a total lookup with a default beyond the list. Each indexed family of subderivations has a bound. [Inference rules][rules] · [Host assumptions][host]

<!-- END GENERATED -->

### Reasons and the language

<!-- BEGIN GENERATED generated/definitions.md#Reasons and the language -->

<!-- END GENERATED -->

#### Language

<!-- BEGIN GENERATED generated/definitions.md#Language -->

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

<!-- END GENERATED -->

#### Language.met

<!-- BEGIN GENERATED generated/definitions.md#Language.met -->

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

<!-- END GENERATED -->

#### Language.isFact

<!-- BEGIN GENERATED generated/definitions.md#Language.isFact -->

A fact is an undefined local entry of propositional type.

```text
Language.isFact (H : Host) (Σ : Signature) (U : Nat) (Γ : Telescope) (x : Name) :=
  ∃ e, e ∈ Γ ∧ e.name = x ∧ e.value = none ∧ Host.IsProp H Σ U Γ e.type
```

<!-- END GENERATED -->

#### Language.isResult

<!-- BEGIN GENERATED generated/definitions.md#Language.isResult -->

A result is a signature declaration whose type is a proposition.

```text
Language.isResult (H : Host) (Σ : Signature) (c : Name) :=
  ∃ d, d ∈ Σ ∧ d.name = c ∧ Host.IsProp H Σ d.universeParams [] d.type
```

<!-- END GENERATED -->

#### Language.isData

<!-- BEGIN GENERATED generated/definitions.md#Language.isData -->

A data constant is a signature declaration whose type is not a proposition.

```text
Language.isData (H : Host) (Σ : Signature) (c : Name) :=
  ∃ d, d ∈ Σ ∧ d.name = c ∧ ¬Host.IsProp H Σ d.universeParams [] d.type
```

<!-- END GENERATED -->

#### Language.isDefinition

<!-- BEGIN GENERATED generated/definitions.md#Language.isDefinition -->

A local definition is an entry with a definiens.

```text
Language.isDefinition (Γ : Telescope) (x : Name) :=
  ∃ e, e ∈ Γ ∧ e.name = x ∧ Option.isSome e.value = true
```

<!-- END GENERATED -->

#### Language.base

<!-- BEGIN GENERATED generated/definitions.md#Language.base -->

Σ₀ is the closure of all data constants and the declared core.

```text
Language.base {H : Host} (L : Language H) (Σ : Signature) (c : Name) :=
  Closure Σ
    (fun c =>
      c ∈ L.core ∨
        ∃ d, d ∈ Σ ∧ d.name = c ∧ ¬Host.IsProp H Σ d.universeParams [] d.type)
    c
```

<!-- END GENERATED -->

### Premises of applications, tuples, closers, split and cases

<!-- BEGIN GENERATED generated/definitions.md#Premises of applications, tuples, closers, split and cases -->

<!-- END GENERATED -->

#### [ApplicationInstance](../metatheory/Arta/Rules.lean#L70)

<!-- BEGIN GENERATED generated/definitions.md#ApplicationInstance -->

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

<!-- END GENERATED -->

#### [TupleInstance](../metatheory/Arta/Rules.lean#L89)

<!-- BEGIN GENERATED generated/definitions.md#TupleInstance -->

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

<!-- END GENERATED -->

#### [CloserInstance](../metatheory/Arta/Rules.lean#L42)

<!-- BEGIN GENERATED generated/definitions.md#CloserInstance -->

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

<!-- END GENERATED -->

#### [SplitInstance](../metatheory/Arta/Rules.lean#L110)

<!-- BEGIN GENERATED generated/definitions.md#SplitInstance -->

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

<!-- END GENERATED -->

#### [CasesInstance](../metatheory/Arta/Rules.lean#L148)

<!-- BEGIN GENERATED generated/definitions.md#CasesInstance -->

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

<!-- END GENERATED -->

### Assembly and substitution

<!-- BEGIN GENERATED generated/definitions.md#Assembly and substitution -->

<!-- END GENERATED -->

#### TupleInstance.fieldsAt

<!-- BEGIN GENERATED generated/definitions.md#TupleInstance.fieldsAt -->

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

<!-- END GENERATED -->

#### TupleInstance.assembled

<!-- BEGIN GENERATED generated/definitions.md#TupleInstance.assembled -->

Assemble k d̄ ē by applying the constructor to its parameters and field values.

```text
TupleInstance.assembled {H : Host} {L : Language H} {Σ : Signature} {U : Nat} {Γ : Telescope} {ψ
    : Term} (s : TupleInstance H L Σ U Γ ψ) (es : List Term) :=
  Term.apps (Term.const s.unit.constructor s.unit.levels) (s.parameters ++ es)
```

<!-- END GENERATED -->

#### SplitInstance.assembled

<!-- BEGIN GENERATED generated/definitions.md#SplitInstance.assembled -->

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

<!-- END GENERATED -->

#### CasesInstance.sideGoal

<!-- BEGIN GENERATED generated/definitions.md#CasesInstance.sideGoal -->

Substitute the actual target variables in the type of the side obligation.

```text
CasesInstance.sideGoal {H : Host} {L : Language H} {Σ : Signature} {U : Nat} {Γ : Telescope} {G
    : Term} {xs : List Name} {vs : List Name} {E : Name} {bs : List Input} {arms : List (CaseArm
    Proof)} (c : CasesInstance H L Σ U Γ G xs vs E bs arms) (Q : Term) :=
  Term.substMany (List.zip (Telescope.names c.targets) (List.map Term.free xs)) Q
```

<!-- END GENERATED -->

#### CasesInstance.assembled

<!-- BEGIN GENERATED generated/definitions.md#CasesInstance.assembled -->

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

<!-- END GENERATED -->

### Constructor and eliminator declarations

<!-- BEGIN GENERATED generated/definitions.md#Constructor and eliminator declarations -->

<!-- END GENERATED -->

#### SingleConstructor

<!-- BEGIN GENERATED generated/definitions.md#SingleConstructor -->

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

<!-- END GENERATED -->

#### SingleConstructor.result

<!-- BEGIN GENERATED generated/definitions.md#SingleConstructor.result -->

Apply the declared type constructor to its parameters.

```text
SingleConstructor.result (s : SingleConstructor) :=
  Term.apps (Term.const s.typeName s.levels) (Telescope.arguments s.parameters)
```

<!-- END GENERATED -->

#### SingleConstructor.typeType

<!-- BEGIN GENERATED generated/definitions.md#SingleConstructor.typeType -->

The type constructor abstracts over the parameters and returns its declared sort.

```text
SingleConstructor.typeType (s : SingleConstructor) :=
  Telescope.pi s.parameters (Term.sort s.resultSort)
```

<!-- END GENERATED -->

#### SingleConstructor.constructorType

<!-- BEGIN GENERATED generated/definitions.md#SingleConstructor.constructorType -->

The constructor abstracts over the parameters and fields and returns the applied type.

```text
SingleConstructor.constructorType (s : SingleConstructor) :=
  Telescope.pi s.parameters (Telescope.pi s.fields (SingleConstructor.result s))
```

<!-- END GENERATED -->

#### BinderRole

<!-- BEGIN GENERATED generated/definitions.md#BinderRole -->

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

<!-- END GENERATED -->

#### Eliminator

<!-- BEGIN GENERATED generated/definitions.md#Eliminator -->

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

<!-- END GENERATED -->

#### Eliminator.entries

<!-- BEGIN GENERATED generated/definitions.md#Eliminator.entries -->

Select the binders with a given role in declaration order.

```text
Eliminator.entries (E : Eliminator) (role : BinderRole) :=
  List.filterMap (fun p => if p.snd = role then some p.fst else none)
    (List.zip E.binders E.roles)
```

<!-- END GENERATED -->

#### Eliminator.indices

<!-- BEGIN GENERATED generated/definitions.md#Eliminator.indices -->

Select the original positions of binders with a given role.

```text
Eliminator.indices (E : Eliminator) (role : BinderRole) :=
  List.filter (fun i => E.roles[i]! == role) (List.range (List.length E.binders))
```

<!-- END GENERATED -->

#### Eliminator.Valid

<!-- BEGIN GENERATED generated/definitions.md#Eliminator.Valid -->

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

<!-- END GENERATED -->

#### Eliminator.SameDeclaration

<!-- BEGIN GENERATED generated/definitions.md#Eliminator.SameDeclaration -->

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

<!-- END GENERATED -->

#### Eliminator.displayedBinders

<!-- BEGIN GENERATED generated/definitions.md#Eliminator.displayedBinders -->

Arrange the original binders in the order used to display the eliminator.

```text
Eliminator.displayedBinders (E : Eliminator) :=
  List.map (fun i => E.binders[i]!) E.displayed
```

<!-- END GENERATED -->

### Restriction, dependency and exposure

<!-- BEGIN GENERATED generated/definitions.md#Restriction, dependency and exposure -->

<!-- END GENERATED -->

#### RestrictionCandidate

<!-- BEGIN GENERATED generated/definitions.md#RestrictionCandidate -->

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

<!-- END GENERATED -->

#### Restriction

<!-- BEGIN GENERATED generated/definitions.md#Restriction -->

Γ restricted to K and ψ is the least candidate in the subsequence order.

```text
Restriction (H : Host) (Σ : Signature) (U : Nat) (Γ : Telescope) (K : List Name) (ψ : Term) (Δ :
    Telescope) :=
  (RestrictionCandidate H Σ U Γ K ψ Δ) ∧
  (∀ (Δ' : Telescope), RestrictionCandidate H Σ U Γ K ψ Δ' → List.Sublist Δ Δ')
```

<!-- END GENERATED -->

#### Dependents

<!-- BEGIN GENERATED generated/definitions.md#Dependents -->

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

<!-- END GENERATED -->

#### Closure

<!-- BEGIN GENERATED generated/definitions.md#Closure -->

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

<!-- END GENERATED -->

#### Exposes

<!-- BEGIN GENERATED generated/definitions.md#Exposes -->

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

<!-- END GENERATED -->

#### HeadType

<!-- BEGIN GENERATED generated/definitions.md#HeadType -->

The type of an application head comes from its instantiated declaration or its local entry.

```text
HeadType (Σ : Signature) (U : Nat) (Γ : Telescope) (head : Term) (T : Term) :=
  (∃ c us, head = Term.const c us ∧ Declared Σ U c us T) ∨
    ∃ e, e ∈ Γ ∧ head = Term.free e.name ∧ T = e.type
```

<!-- END GENERATED -->

#### GenerationHeadType

<!-- BEGIN GENERATED generated/definitions.md#GenerationHeadType -->

An eligible head for X2(c) is a constant at the universe instance used or a local entry without a definition (a variable or a fact).

```text
GenerationHeadType (Σ : Signature) (U : Nat) (Γ : Telescope) (head : Term) (T : Term) :=
  (∃ c us, head = Term.const c us ∧ Declared Σ U c us T) ∨
    ∃ e, e ∈ Γ ∧ head = Term.free e.name ∧ T = e.type ∧ e.value = none
```

<!-- END GENERATED -->

#### HasBinders

<!-- BEGIN GENERATED generated/definitions.md#HasBinders -->

The declared type has at least n syntactic binders, before any arguments are substituted. The remaining body need not be a proposition or a product.

```text
HasBinders : Nat → Term → Prop
-- Every type has at least zero leading binders.
zero : ∀ (T : Term), HasBinders 0 T
-- A product adds one binder to those in its codomain.
succ : ∀ (n : Nat), ∀ (B : Term), ∀ (A : Term), HasBinders n B → HasBinders (n + 1) (Term.pi A
    B)
```

<!-- END GENERATED -->

#### productPrefix

<!-- BEGIN GENERATED generated/definitions.md#productPrefix -->

Consume only actual leading products; used by generation X2(c).

```text
productPrefix (t : Term) (xs : List Term) :=
  match t, xs with
  | T, [] => some T
  | Term.pi A B, a :: as => productPrefix (Term.openAt a 0 B) as
  | x, head :: tail => none
```

<!-- END GENERATED -->

#### Head.term

<!-- BEGIN GENERATED generated/definitions.md#Head.term -->

Interpret a local head as a free variable and a result as a signature constant.

```text
Head.term (x : Head) :=
  match x with
  | Head.fact h => Term.free h
  | Head.result r us => Term.const r us
```

<!-- END GENERATED -->

### Telescopes and signatures

<!-- BEGIN GENERATED generated/definitions.md#Telescopes and signatures -->

<!-- END GENERATED -->

#### Entry

<!-- BEGIN GENERATED generated/definitions.md#Entry -->

A local declaration records a name, its type, an optional definiens and an optional equation mark.

```text
Entry
name : Name
type : Term
value : Option Term
equationFor : Option Name
```

<!-- END GENERATED -->

#### Entry.unmark

<!-- BEGIN GENERATED generated/definitions.md#Entry.unmark -->

Erase the equation mark of an assumption, and leave a definition as it is.

```text
Entry.unmark (e : Entry) :=
  match e.value with
  | none => { name := e.name, type := e.type, value := e.value, equationFor := none }
  | some val => e
```

<!-- END GENERATED -->

#### Telescope

<!-- BEGIN GENERATED generated/definitions.md#Telescope -->

A telescope Γ lists entries in dependency order, oldest first.

```text
Telescope :=
  List Entry
```

<!-- END GENERATED -->

#### Telescope.names

<!-- BEGIN GENERATED generated/definitions.md#Telescope.names -->

List the bound names in telescope order.

```text
Telescope.names (Γ : Telescope) :=
  List.map Entry.name Γ
```

<!-- END GENERATED -->

#### Telescope.fresh

<!-- BEGIN GENERATED generated/definitions.md#Telescope.fresh -->

A name is fresh for Γ when no entry in Γ binds it.

```text
Telescope.fresh (Γ : Telescope) (x : Name) :=
  ¬x ∈ Telescope.names Γ
```

<!-- END GENERATED -->

#### Telescope.bind

<!-- BEGIN GENERATED generated/definitions.md#Telescope.bind -->

Extend Γ with the assumption x : A.

```text
Telescope.bind (Γ : Telescope) (x : Name) (A : Term) :=
  Γ ++ [{ name := x, type := A, value := none, equationFor := none }]
```

<!-- END GENERATED -->

#### Telescope.define

<!-- BEGIN GENERATED generated/definitions.md#Telescope.define -->

Extend Γ with the local definition x : A := a.

```text
Telescope.define (Γ : Telescope) (x : Name) (A : Term) (a : Term) :=
  Γ ++ [{ name := x, type := A, value := some a, equationFor := none }]
```

<!-- END GENERATED -->

#### Telescope.mark

<!-- BEGIN GENERATED generated/definitions.md#Telescope.mark -->

Extend Γ with a fact h : A marked as the equation of x.

```text
Telescope.mark (Γ : Telescope) (h : Name) (x : Name) (A : Term) :=
  Γ ++ [{ name := h, type := A, value := none, equationFor := some x }]
```

<!-- END GENERATED -->

#### Telescope.equation

<!-- BEGIN GENERATED generated/definitions.md#Telescope.equation -->

Marks survive subsequences and substitution. On assumptions they do not affect typing or equality.

```text
Telescope.equation (Γ : Telescope) (x : Name) (h : Name) :=
  ∃ e, e ∈ Γ ∧ e.name = h ∧ e.equationFor = some x
```

<!-- END GENERATED -->

#### Telescope.mentions

<!-- BEGIN GENERATED generated/definitions.md#Telescope.mentions -->

An entry mentions x when x occurs in its type or definiens.

```text
Telescope.mentions (e : Entry) (x : Name) :=
  Term.occurs x e.type ∨ ∃ a, e.value = some a ∧ Term.occurs x a
```

<!-- END GENERATED -->

#### Telescope.mentionsConst

<!-- BEGIN GENERATED generated/definitions.md#Telescope.mentionsConst -->

An entry mentions c when c occurs in its type or definiens.

```text
Telescope.mentionsConst (e : Entry) (c : Name) :=
  Term.constant c e.type ∨ ∃ a, e.value = some a ∧ Term.constant c a
```

<!-- END GENERATED -->

#### Telescope.pi

<!-- BEGIN GENERATED generated/definitions.md#Telescope.pi -->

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

<!-- END GENERATED -->

#### Telescope.lambda

<!-- BEGIN GENERATED generated/definitions.md#Telescope.lambda -->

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

<!-- END GENERATED -->

#### Telescope.arguments

<!-- BEGIN GENERATED generated/definitions.md#Telescope.arguments -->

The arguments ⟨Δ⟩ are the free names of entries without a definiens.

```text
Telescope.arguments (Δ : Telescope) :=
  List.filterMap
    (fun e => if Option.isNone e.value = true then some (Term.free e.name) else none) Δ
```

<!-- END GENERATED -->

#### Telescope.subst

<!-- BEGIN GENERATED generated/definitions.md#Telescope.subst -->

Substitute a for x in the types and definientia throughout Γ.

```text
Telescope.subst (x : Name) (a : Term) (Γ : Telescope) :=
  List.map
    (fun e =>
      { name := e.name, type := Term.subst x a e.type,
        value := Option.map (Term.subst x a) e.value, equationFor := e.equationFor })
    Γ
```

<!-- END GENERATED -->

#### Telescope.substMany

<!-- BEGIN GENERATED generated/definitions.md#Telescope.substMany -->

Substitute simultaneously in every type and definiens of Δ.

```text
Telescope.substMany (σ : List (Name × Term)) (Δ : Telescope) :=
  List.map
    (fun e =>
      { name := e.name, type := Term.substMany σ e.type,
        value := Option.map (Term.substMany σ) e.value, equationFor := e.equationFor })
    Δ
```

<!-- END GENERATED -->

#### Declaration

<!-- BEGIN GENERATED generated/definitions.md#Declaration -->

A signature declaration records a constant, its universe arity, type, optional body and declaration unit.

```text
Declaration
name : Name
universeParams : Nat
type : Term
value : Option Term
unit : Name
```

<!-- END GENERATED -->

#### Signature

<!-- BEGIN GENERATED generated/definitions.md#Signature -->

A signature Σ lists global declarations in dependency order.

```text
Signature :=
  List Declaration
```

<!-- END GENERATED -->

#### Declared

<!-- BEGIN GENERATED generated/definitions.md#Declared -->

The constant c has type A at a universe instance us of the declared arity whose levels are in scope in U.

```text
Declared (Σ : Signature) (U : Nat) (c : Name) (us : List Level) (A : Term) :=
  ∃ d,
    d ∈ Σ ∧
      d.name = c ∧
        d.universeParams = List.length us ∧
          (∀ (l : Level), l ∈ us → Level.wf U l) ∧ Term.instantiateLevels us d.type = A
```

<!-- END GENERATED -->

#### SigContains

<!-- BEGIN GENERATED generated/definitions.md#SigContains -->

The signature Σ contains a declaration for c.

```text
SigContains (Σ : Signature) (c : Name) :=
  ∃ d, d ∈ Σ ∧ d.name = c
```

<!-- END GENERATED -->

#### ClosedIn

<!-- BEGIN GENERATED generated/definitions.md#ClosedIn -->

A subsequence is closed when it contains exactly its dependency closure in the ambient signature.

```text
ClosedIn (ambient : Signature) (subset : Signature) :=
  ∀ (c : Name), Closure ambient (SigContains subset) c ↔ SigContains subset c
```

<!-- END GENERATED -->

#### SigClosed

<!-- BEGIN GENERATED generated/definitions.md#SigClosed -->

A signature is closed under its own declaration dependencies.

```text
SigClosed (Σ : Signature) :=
  ClosedIn Σ Σ
```

<!-- END GENERATED -->

#### WellFormed

<!-- BEGIN GENERATED generated/definitions.md#WellFormed -->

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

<!-- END GENERATED -->

#### SigWellFormed

<!-- BEGIN GENERATED generated/definitions.md#SigWellFormed -->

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

<!-- END GENERATED -->

#### Host.WF

<!-- BEGIN GENERATED generated/definitions.md#Host.WF -->

WF Σ U Γ means that Γ is a well-formed telescope for an item with U universe parameters in Σ.

```text
Host.WF (H : Host) :=
  WellFormed H.typing
```

<!-- END GENERATED -->

#### Host.SWF

<!-- BEGIN GENERATED generated/definitions.md#Host.SWF -->

SWF Σ means that Σ is a well-formed signature.

```text
Host.SWF (H : Host) :=
  SigWellFormed H.typing
```

<!-- END GENERATED -->

#### Host.IsProp

<!-- BEGIN GENERATED generated/definitions.md#Host.IsProp -->

A is a proposition in Γ when the host assigns it Prop.

```text
Host.IsProp (H : Host) (Σ : Signature) (U : Nat) (Γ : Telescope) (A : Term) :=
  H ⟦Σ; U; Γ ⊢ A : Term.prop⟧
```

<!-- END GENERATED -->

#### Host.IsType

<!-- BEGIN GENERATED generated/definitions.md#Host.IsType -->

A is a type in Γ when the host assigns it some sort.

```text
Host.IsType (H : Host) (Σ : Signature) (U : Nat) (Γ : Telescope) (A : Term) :=
  ∃ u, H ⟦Σ; U; Γ ⊢ A : Term.sort u⟧
```

<!-- END GENERATED -->

### Host terms and one-hole contexts

<!-- BEGIN GENERATED generated/definitions.md#Host terms and one-hole contexts -->

<!-- END GENERATED -->

#### Name

<!-- BEGIN GENERATED generated/definitions.md#Name -->

A natural number identifies a free variable or a signature constant.

```text
Name :=
  Nat
```

<!-- END GENERATED -->

#### Level

<!-- BEGIN GENERATED generated/definitions.md#Level -->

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

<!-- END GENERATED -->

#### Level.ofNat

<!-- BEGIN GENERATED generated/definitions.md#Level.ofNat -->

The numeral n denotes n successors of universe zero.

```text
Level.ofNat (i : Nat) :=
  match i with
  | 0 => Level.zero
  | Nat.succ n => Level.succ (Level.ofNat n)
```

<!-- END GENERATED -->

#### Level.wf

<!-- BEGIN GENERATED generated/definitions.md#Level.wf -->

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

<!-- END GENERATED -->

#### Level.instantiate

<!-- BEGIN GENERATED generated/definitions.md#Level.instantiate -->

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

<!-- END GENERATED -->

#### Term

<!-- BEGIN GENERATED generated/definitions.md#Term -->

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

<!-- END GENERATED -->

#### Term.prop

<!-- BEGIN GENERATED generated/definitions.md#Term.prop -->

Prop is the sort at universe zero.

```text
Term.prop :=
  Term.sort 0
```

<!-- END GENERATED -->

#### Term.apps

<!-- BEGIN GENERATED generated/definitions.md#Term.apps -->

The spine f a₁ … aₙ associates to the left.

```text
Term.apps (f : Term) (as : List Term) :=
  List.foldl Term.app f as
```

<!-- END GENERATED -->

#### Term.all

<!-- BEGIN GENERATED generated/definitions.md#Term.all -->

Form Π x : A · B by closing the free name x in B.

```text
Term.all (x : Name) (A : Term) (B : Term) :=
  Term.pi A (Term.close x 0 B)
```

<!-- END GENERATED -->

#### Term.lambda

<!-- BEGIN GENERATED generated/definitions.md#Term.lambda -->

Form λ x : A · e by closing the free name x in e.

```text
Term.lambda (x : Name) (A : Term) (e : Term) :=
  Term.lam A (Term.close x 0 e)
```

<!-- END GENERATED -->

#### Term.lets

<!-- BEGIN GENERATED generated/definitions.md#Term.lets -->

Form let x : A := a in e by closing x in the body.

```text
Term.lets (x : Name) (A : Term) (a : Term) (e : Term) :=
  Term.letE A a (Term.close x 0 e)
```

<!-- END GENERATED -->

#### Term.arrow

<!-- BEGIN GENERATED generated/definitions.md#Term.arrow -->

Form A → B. A locally closed B has no loose indices to shift under the binder.

```text
Term.arrow (A : Term) (B : Term) :=
  Term.pi A B
```

<!-- END GENERATED -->

#### Term.close

<!-- BEGIN GENERATED generated/definitions.md#Term.close -->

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

<!-- END GENERATED -->

#### Term.openAt

<!-- BEGIN GENERATED generated/definitions.md#Term.openAt -->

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

<!-- END GENERATED -->

#### Term.subst

<!-- BEGIN GENERATED generated/definitions.md#Term.subst -->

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

<!-- END GENERATED -->

#### Term.substMany

<!-- BEGIN GENERATED generated/definitions.md#Term.substMany -->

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

<!-- END GENERATED -->

#### Term.instantiateLevels

<!-- BEGIN GENERATED generated/definitions.md#Term.instantiateLevels -->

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

<!-- END GENERATED -->

#### Term.levelsWF

<!-- BEGIN GENERATED generated/definitions.md#Term.levelsWF -->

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

<!-- END GENERATED -->

#### Term.locallyClosedAt

<!-- BEGIN GENERATED generated/definitions.md#Term.locallyClosedAt -->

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

<!-- END GENERATED -->

#### Term.occurs

<!-- BEGIN GENERATED generated/definitions.md#Term.occurs -->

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

<!-- END GENERATED -->

#### Term.constant

<!-- BEGIN GENERATED generated/definitions.md#Term.constant -->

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

<!-- END GENERATED -->

#### TermContext

<!-- BEGIN GENERATED generated/definitions.md#TermContext -->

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

<!-- END GENERATED -->

#### TermContext.fill

<!-- BEGIN GENERATED generated/definitions.md#TermContext.fill -->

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

<!-- END GENERATED -->

#### TermContext.binders

<!-- BEGIN GENERATED generated/definitions.md#TermContext.binders -->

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

<!-- END GENERATED -->

### Builtin names and applications

<!-- BEGIN GENERATED generated/definitions.md#Builtin names and applications -->

<!-- END GENERATED -->

#### Builtin

<!-- BEGIN GENERATED generated/definitions.md#Builtin -->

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

<!-- END GENERATED -->

#### Builtin.name

<!-- BEGIN GENERATED generated/definitions.md#Builtin.name -->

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

<!-- END GENERATED -->

#### Builtin.term

<!-- BEGIN GENERATED generated/definitions.md#Builtin.term -->

Use a builtin constant at the given universe instance.

```text
Builtin.term (b : Builtin) (us : List Level) :=
  Term.const (Builtin.name b) us
```

<!-- END GENERATED -->

#### Builtin.existsTerm

<!-- BEGIN GENERATED generated/definitions.md#Builtin.existsTerm -->

Build Exists A P at the universe level of A.

```text
Builtin.existsTerm (u : Level) (A : Term) (P : Term) :=
  Term.apps (Builtin.term Builtin.exists [u]) [A, P]
```

<!-- END GENERATED -->

#### Builtin.eqTerm

<!-- BEGIN GENERATED generated/definitions.md#Builtin.eqTerm -->

Build Eq A a b at the universe level of A.

```text
Builtin.eqTerm (u : Level) (A : Term) (a : Term) (b : Term) :=
  Term.apps (Builtin.term Builtin.eq [u]) [A, a, b]
```

<!-- END GENERATED -->

#### Builtin.notTerm

<!-- BEGIN GENERATED generated/definitions.md#Builtin.notTerm -->

Build the host term Not G.

```text
Builtin.notTerm (G : Term) :=
  Term.app (Builtin.term Builtin.not) G
```

<!-- END GENERATED -->

### Realizations in FullHost

<!-- BEGIN GENERATED generated/definitions.md#Realizations in FullHost -->

<!-- END GENERATED -->

#### Realization

<!-- BEGIN GENERATED generated/definitions.md#Realization -->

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

<!-- END GENERATED -->

#### RealizedTelescope

<!-- BEGIN GENERATED generated/definitions.md#RealizedTelescope -->

Interpret every type and definiens in Γ through the realization σ.

```text
RealizedTelescope (σ : Name → List Level → Term) (Γ : Telescope) :=
  List.map
    (fun e =>
      { name := e.name, type := Term.realize σ e.type,
        value := Option.map (Term.realize σ) e.value, equationFor := e.equationFor })
    Γ
```

<!-- END GENERATED -->

#### Term.realize

<!-- BEGIN GENERATED generated/definitions.md#Term.realize -->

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
<!-- END GENERATED -->

## References

<a name="ref-1"></a> [1] S. Axler. *Linear Algebra Done Right*, fourth edition. Undergraduate Texts in Mathematics, Springer, 2024.

<a name="ref-2"></a> [2] M. Carneiro. *Lean4Lean: Verifying a Typechecker for Lean, in Lean*. TYPES 2025, LIPIcs 384, 2:1–2:23, 2026. [Published paper](https://doi.org/10.4230/LIPIcs.TYPES.2025.2)

<a name="ref-3"></a> [3] P. Corbineau. A declarative language for the Coq proof assistant. TYPES 2007, LNCS 4941, 69–84, 2008.

<a name="ref-4"></a> [4] N. G. de Bruijn. Telescopic mappings in typed lambda calculus. *Inform. and Comput.* 91(2):189–204, 1991.

<a name="ref-5"></a> [5] A. Grabowski, A. Korniłowicz and A. Naumowicz. Mizar in a nutshell. *J. Formaliz. Reason.* 3(2):153–245, 2010.

<a name="ref-6"></a> [6] *The Lean Language Reference*, version 4.33.0, “The Type System”, <https://lean-lang.org/doc/reference/4.33.0/The-Type-System/>.

<a name="ref-7"></a> [7] L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. CADE 28, LNCS 12699, 625–635, 2021.

<a name="ref-8"></a> [8] M. Wenzel. Isar: a generic interpretative approach to readable formal proof documents. TPHOLs 1999, LNCS 1690, 167–183, 1999.

<a name="ref-9"></a> [9] E. Allen. *Checking What a Proof Says About Itself*. Manuscript, 2026.

## Disclaimer

This document is being distributed for informational and educational purposes only and is not an offer to sell or the solicitation of an offer to buy any securities or other instruments. The information contained herein is not intended to provide, and should not be relied upon for, investment advice. The views expressed herein are not necessarily the views of Two Sigma Investments, LP or any of its affiliates (collectively, "Two Sigma"). Such views reflect the assumptions of the author(s) of the document and are subject to change without notice. The document may employ data derived from third-party sources. No representation is made by Two Sigma as to the accuracy of such information and the use of such information in no way implies an endorsement of the source of such information or its validity.

The copyrights and/or trademarks in some of the images, logos or other material used herein may be owned by entities other than Two Sigma. If so, such copyrights and/or trademarks are most likely owned by the entity that created the material and are used purely for identification and comment as fair use under international copyright and/or trademark laws. Use of such image, copyright or trademark does not imply any association with such organization (or endorsement of such organization) by Two Sigma, nor vice versa.

<!-- Links used in the printed quotations -->
[applicationinstance]: ../metatheory/generated/definitions.md#applicationinstance
[casesinstance]: ../metatheory/generated/definitions.md#casesinstance
[casesinstanceassembled]: ../metatheory/generated/definitions.md#casesinstanceassembled
[closerinstance]: ../metatheory/generated/definitions.md#closerinstance
[definitions]: ../metatheory/generated/definitions.md
[host]: ../metatheory/generated/host.md
[languagemet]: ../metatheory/generated/definitions.md#languagemet
[reading-and-setup]: ../metatheory/generated/host.md#reading-and-setup
[rules]: ../metatheory/generated/rules.md
[splitinstance]: ../metatheory/generated/definitions.md#splitinstance
[splitinstanceassembled]: ../metatheory/generated/definitions.md#splitinstanceassembled
[syntax]: ../metatheory/generated/syntax.md
[tupleinstance]: ../metatheory/generated/definitions.md#tupleinstance
[tupleinstanceassembled]: ../metatheory/generated/definitions.md#tupleinstanceassembled
