# 6 Derived forms

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. The translations below are written by hand. The private metatheory at this edition's
pin, 59b079d45, has no surface syntax from which to print them. Each was checked against
Arta Lean's text reader at private commit 31dd5d414, and the footnotes record nearly all
the differences found so far.*

A book is written in surface sentences, and the core of Chapter 5 has ten. This chapter defines
the surface by translation, following the *Haskell 2010 Report* and Appendix A of *The Definition
of Standard ML*: each surface form is given an equivalent core proof, and the form means exactly
what its translation means. A surface sentence therefore has no rules of its own: its checks are
its translation's core rules, and Chapter 9's soundness theorems cover it without further proof.

## 6.1 Conventions

The translation ⟦s̄⟧ takes the sentences s̄ of a block, in order, to a core proof. Every form below
translates its first sentence and leaves the rest of the block to ⟦s̄⟧, which becomes its
continuation; a form that closes the goal requires s̄ to be empty. Each table maps surface forms
to core proofs, and its side conditions say when a row applies. Where two rows match a sentence,
the earlier applies, and a text with a sentence that no row matches is refused.[^further-forms] A lead (Appendix
B), which asserts nothing, may begin any sentence, also where a row does not write L; a reason
stands only where a row writes one.[^leads]

Metavariables follow Chapter 3: φ and ψ range over formulas, j over justifications, t, τ and S
over written terms, and x, y, h and k over names. L and W are a sentence's lead and reason words
([Chapter 6, §6.3](#63-claims)), and R is the reason they translate to. In a surface form {p̄} is the block beneath a
sentence; in a core form braces enclose a block, parts or arms, and brackets a list. ⌈e⌉ is a
supplied input (Chapter 3, Input): a host term the translation computes, which the rules check by
type alone (Figure 5.1). A name no text can write is *hidden*. "φ reads as F" abbreviates
Σ; U; Γ ⊢ read[stated](φ, some Prop) = F, and a fact's *formula* is its type in Γ.

Haskell's derived forms are purely syntactic, but most forms below choose their translation by
the goal G where they occur, so ⟦s̄⟧ is defined relative to G and the context Γ, which the core
judgment Γ ⊢ p ⇐ G ⇝ e supplies. As in the core rules, whnf(G) abbreviates `whnf[Σ; U](G)`, and ≡
is conversion. F ≡ᵣ G is conversion that unfolds only the definitions the language registers as
reducible (Appendix D). No sentence ends with a period ([Chapter 2, §2.3](2-concrete-syntax.md#23-where-a-sentence-begins-and-ends)).

**References.** A reference to a fact is resolved in the context where it stands in the
translation:

- `this` is the latest fact that is not a definition's equation. A reason W that cites it requires
  each local definition introduced after that fact to occur in the obligation's formula or, when
  the justification is a block, in a formula some sentence of the block proves;
- ‹φ› is the latest fact whose formula is φ's reading up to bound names, without unfolding;[^formula]
- a name is the entry so named, and a number the result the book numbers so;
- `the induction hypothesis` is the hypothesis of the innermost arm of an induction, when that arm
  has exactly one, and `the equation above` the latest fact, not a definition's equation, whose
  formula is an equation in weak-head normal form.[^equation]

**Renaming.** Cases binds each arm's fields and hypotheses, and copies of the generalized entries,
under names fresh for Γ (Chapter 3, Fresh names), but a text may give a field the name of the arm's
target, as in `Case n + 1` after `We use induction on n`. Here those names are hidden, and σ
exchanges each with the name the text gives its entry, if any: for a field or hypothesis the name
[Chapter 6, §6.12](#612-cases-and-induction) gives it, and for a copy that of the entry copied. σ
renames every local name: in an entry's name, type, value and
equation mark; in host terms, supplied inputs included; and in a core proof's binders, labels,
reasons, heads, and the targets and for-lists of Cases. For the arm's context Γ′ and goal G′, the
arm's block translates to p′ in σ(Γ′) at σ(G′), and σ(Γ′) ⊢ p′ ⇐ σ(G′) ⇝ e′ must hold, which
reads each written input by Rd-written, in its own context and mode and at its expected type. The
arm's proof is σ(p′), in which a written input that this derivation reads as e becomes ⌈σ(e)⌉. An
entry whose name the arm reuses is out of reach by that name there, though `this` and ‹φ› may
still reach it. The names an arm gives must be distinct, and no other name in scope is among them.

**Kept facts.** A fact the text introduces by its own choice, such as a case's supposition or a
choice's property, must be used by the rest of the proof. Arta Lean's private specification at
commit 31dd5d414 describes this requirement under "Dependence." The core rules that introduce
such facts do not require it, so the translation introduces the fact under a hidden name k and
keeps it:

```text
keep k as h · p   ≝   have^arg (plain; ; ) h : ⌈F⌉ by ⌈k⌉ · p        (F the formula of k)
```

Here h is the name the text gives the fact, or a hidden one. The Have rule requires p to use h,
which every reference reaches in place of k, since h is later, and Theorem T2(b) of Chapter 9
covers the use.

## 6.2 Justifications

A justification follows `:=`.[^tactics]

| Surface form | Core equivalent |
|---|---|
| κ | κ[] |
| κ [t₁, …, tₙ] | κ[t₁, …, tₙ] |
| f a₁ … aₙ | f a₁′ … aₙ′ |
| ⟨j₁, …, jₙ⟩ | ⟨j₁′, …, jₙ′⟩ |
| t | t |

**Side conditions.**

1. κ is a closer the language registers (Appendix D), such as `ring`, `omega` or `simp
   only`.[^simp]
2. The third and fourth rows apply when the justification contains a closer call without being
   one, and the fifth when it contains none.[^terms] In the third, f is a fact, or a result r, which the
   core writes r.⟨us⟩ at the universe instance its use requires, and not a registered eliminator
   (J-App). aᵢ′ is aᵢ translated by the first two rows if it is a closer call, a hole if it is
   `_`, and the term aᵢ if it contains no closer call; an argument that contains one without
   being one is refused. In the fourth, jᵢ′ is ⟦jᵢ⟧, a justification (A-Just), if jᵢ contains a
   closer call, and the term jᵢ (A-ComponentTerm) otherwise, so a data field stays a term.[^app]

## 6.3 Claims

A claim states a formula with its justification. The sentence's leading words decide only the
reason, and its position in the block decides whether the claim keeps a fact or closes the goal.

| Surface form | Core equivalent |
|---|---|
| L W φ := j  s̄ | have^restate R h : φ by j · ⟦s̄⟧ |
| L W φ := j | suffices (plain; ; ) φ by Eq.symm · show R φ by j |
| L W φ := j | show R φ by j |
| L We claim that φ  {p̄}  s̄ | have^restate (plain; ; ) h : φ by {⟦p̄⟧} · ⟦s̄⟧ |
| Remark: L W φ := j  s̄ | have^remark R h : φ by j · ⟦s̄⟧ |

**Side conditions.**

1. L is empty or a lead that asserts nothing, such as Note [that], Then or We have (Appendix B).
2. W is empty, a consequence word (Hence, Thus, So and the others in Appendix B), `By c₁, …,
   cₙ,`, or a consequence word followed by such a citation; a trailing `, using c₁, …, cₙ` cites
   as `By` does. R is (w; facts; citations), where w is hence if a consequence word is present and
   plain otherwise. Each cᵢ that refers to a fact ([Chapter 6, §6.1](#61-conventions)) adds that fact to facts. Each cᵢ that names
   a result, by its name or its number, adds result cᵢ to citations; one that names a data
   constant adds data cᵢ, and one that names a local definition adds definition cᵢ.[^citations] [^reason-words]
3. Except in the fourth row, L and W are not both empty unless φ begins with a word formula (For
   all, There exists, If, The desired result).[^word-claims] A sentence `There exists x such that ψ := j` with
   no ending is a choice ([Chapter 6, §6.11](#611-existentials)), not a claim.
4. φ is one formula, not a chain ([Chapter 6, §6.4](#64-chains)), and the sentence has no ending ([Chapter 6, §6.5](#65-endings)) other than `, and
   call this h`, which the second and third rows do not admit. In the fourth row `that` is
   optional, and neither a reason nor `, using` is written.[^claimforms]
5. h is the name given by `, and call this h`, or else a fresh hidden name.[^names] [^naming-binders] The naming
   clause precedes `using`. For example, `q, and call this k using h` names q as k and cites h.
6. In the first, fourth and fifth rows s̄ is not empty, and in the fourth p̄ is the block beneath
   the sentence. The second and third rows apply when the claim is the last sentence of its block.
7. Let φ read as F. The third row applies when F ≡ᵣ G, and the second when F is a = b, G ≡ᵣ b = a
   and not F ≡ᵣ G; a claim that ends `, as desired` compares by ≡ instead ([Chapter 6, §6.5](#65-endings)). A last claim that
   matches neither is refused.[^symmetry] [^closing]

The table makes three decisions explicit. Position decides whether a claim closes the goal: one
followed by other sentences is a Have even when it states the goal. A last claim must state the
goal visibly, up to reducible unfolding or with an equation's sides exchanged, and `, as desired`
lets the reader unfold definitions too. Arta Lean's private specification at commit 31dd5d414
discusses this under "A claim that states the current goal." Most leading words assert nothing.
Only the consequence words add a check, hence, and some word must lead so that no sentence
begins with a formula.

**Restating.** have^restate (Figure 5.5) is have^arg except that its
continuation must use h or a fact the claim restates, the disjunction of Choose (Figure 5.6). A
fact of Γ is restated when its formula is F itself, as a term and without reduction, or when j is
a term (J-Term) that reads as that fact. So after `Suppose x > 0`, "Note that x > 0" may be
followed by a use of either fact, but a claim that nothing uses is an error unless marked
`Remark:`.[^unused-claims]

## 6.4 Chains

A chain proves a relation between its first and last terms one link at a time, each link on a
line of its own, which ↵ begins.

| Surface form | Core equivalent |
|---|---|
| L W a₀ ρ₁ a₁ := j₁ ↵ ρ₂ a₂ := j₂ ↵ … ↵ ρₙ aₙ := jₙ  s̄ | have^restate R h : ⌈F⌉ by {C} · ⟦s̄⟧ |
| Remark: L W a₀ ρ₁ a₁ := j₁ ↵ … ↵ ρₙ aₙ := jₙ  s̄ | have^remark R h : ⌈F⌉ by {C} · ⟦s̄⟧ |
| L W a₀ ρ₁ a₁ := j₁ ↵ ρ₂ a₂ := j₂ ↵ … ↵ ρₙ aₙ := jₙ | show R ⌈F⌉ by {C} |

where C proves each link and composes them:

```text
have^arg R₁ h₁ : ⌈F₁⌉ by j₁ · … · have^arg Rₙ hₙ : ⌈Fₙ⌉ by jₙ · show (plain; h₁, …, hₙ; ) ⌈F⌉ by trans[⌈h₁⌉, …, ⌈hₙ⌉]
```

**Side conditions.**

1. n ≥ 2, and L, W, R, h, the leading word and the sentence's position are as in [Chapter 6, §6.3](#63-claims). The last
   row applies when F ≡ᵣ G, or F ≡ G for a chain that ends `, as desired`.
2. F₁ is the reading of a₀ ρ₁ a₁, and Aᵢ is the reading of aᵢ within Fᵢ. For i ≥ 2, Fᵢ is
   Fᵢ′[Aᵢ₋₁/y], where Σ; U; Γ, y : T ⊢ read[stated](y ρᵢ aᵢ, some Prop) = Fᵢ′ and T is the type of
   Aᵢ₋₁: a link's left side is the previous right side as read, not read again.
3. F is A₀ ρ Aₙ, where ρ composes ρ₁, …, ρₙ by the relation table of Appendix B (= with ≤ gives ≤,
   ≤ with < gives <, and so on), ≥ and > composing as ≤ and < with their sides exchanged. A chain
   whose relations the table does not compose is refused.
4. Rᵢ is (plain; facts; citations) for link i's `, using c₁, …, cₘ`, as in [Chapter 6, §6.3](#63-claims). trans is the chain
   closer of Appendix D, and h₁, …, hₙ are hidden.[^chain-references]
5. An ending on the last link ([Chapter 6, §6.5](#65-endings)) belongs to the chain, whose claim is ⌈F⌉. A naming clause on
   the first or the last link names h.

R is checked against the whole block C (O-Block), so `Hence` before a chain requires some link to
use an earlier fact.

## 6.5 Endings

An ending closes the goal by stating it or by a contradiction.

| Surface form | Core equivalent |
|---|---|
| L W φ, as desired := j | ⟦L W φ := j⟧ |
| L W φ, completing the proof := j | ⟦L W φ, as desired := j⟧ |
| L W φ, a contradiction := j | have^arg R h : φ by j · show (plain; h; ) ⌈G⌉ by j′[^contradiction-rule] |
| L W φ, which contradicts c₁ and … and cₘ := j | have^arg R h : φ by j · show (plain; h, k₁, …, kₘ; ) ⌈G⌉ by j′ |
| This is a contradiction | show (plain; k; ) ⌈G⌉ by j′ |
| This contradicts c₁ and … and cₘ | show (plain; k, k₁, …, kₘ; ) ⌈G⌉ by j′ |
| L W The desired result follows [from c₁, …, cₘ] [:= j] | show R ⌈G⌉ by j |
| This completes the proof | show (plain; ; ) ⌈G⌉ by ⌈k⌉ |

**Side conditions.**

1. Every row requires the sentence to be the last of its block. L, W, R and h are as in [Chapter 6, §6.3](#63-claims). `as
   required` and `as claimed` are `as desired`, and `, contradicting` is `, which contradicts`.
2. The first row translates the sentence without its ending, as a last claim of [Chapter 6, §6.3](#63-claims) compared with
   the goal by conversion: in side condition 7 of [Chapter 6, §6.3](#63-claims), ≡ replaces ≡ᵣ, so `, as desired` lets the
   claim state the goal as a reader unfolds it. Where that goal is `∃ y : A, ψ`, as the statement or a
   claim writes it, no definition being unfolded, and the statement or a sentence before introduces the
   y : A in scope, a claim that states ψ states it too, and the sentence means what it means after
   `Take y` ([Chapter 6, §6.11](#611-existentials)).[^again] The text writes the `Take y` everywhere else:
   where a definition says that y exists, or a proposition that the text takes or substitutes for a
   variable, and where only a case gives y, by its pattern, by a premise that it states or by its rule.
   `, completing the proof` and the last row require the sentence to end the whole proof, and
   `, completing the proof of (ℓ)` the proof of part (ℓ).[^completing]
3. k is the fact `this` names, and k₁, …, kₘ the facts c₁, …, cₘ refer to; c₁, …, cₘ refer to
   facts before the sentence. f is h in the third and fourth rows and k in the fifth and sixth. A
   formula *negates* P when its weak-head normal form is Π y : P′ · False with P′ ≡ P.
4. j′ is ⌈absurd e₁ e₂⌉, where e₂'s formula negates e₁'s.[^contradiction-term] With no partner, one of the two is f
   and the other a fact of Γ, either possibly projected onto a conjunct, the facts tried from the
   latest, f included; with no pair, j′ is the inspection closer evident[⌈f⌉, ⌈k̄⌉] (Appendix D)
   for some facts k̄ of Γ. With one partner the pair is f and k₁, either possibly projected. With
   several, e₂ is one of f, k₁, …, kₘ and e₁ conjoins the others in written order, nested to the
   right, so that every cited fact is used. A sentence that names a partner and gives no pair is
   refused.[^negation]
5. In the seventh row c₁, …, cₘ add to R as a `By` list does, and j is ⌈k⌉ when the sentence
   writes none.[^desired-result]

## 6.6 Reasons

Four reason words assert more than the consequence words of [Chapter 6, §6.3](#63-claims), and a subject may replace `By`;
each row translates to a claim of [Chapter 6, §6.3](#63-claims).

| Surface form | Core equivalent |
|---|---|
| L W c₁, …, and cₙ imply that φ := j  s̄ | ⟦L W By c₁, …, cₙ, φ := j  s̄⟧ |
| L because ψ, W φ := j  s̄ | ⟦L W φ := {have^arg (plain; ; ) k : ψ by jψ · show (plain; k; ) ⌈F⌉ by j}  s̄⟧ |
| L W Recall that φ := j  s̄ | ⟦L W φ := j  s̄⟧ |
| L W That is, φ := j  s̄ | ⟦L W φ := j  s̄⟧ |
| L W Clearly φ := j  s̄ | ⟦L W φ := j  s̄⟧ |

**Side conditions.**

1. In the first row the verb may also be shows, gives or means, singular or plural, and the
   subject's citations join any in W. A subject that begins the sentence is `This`, `The equation
   above` or `The induction hypothesis`, since a sentence begins with a word ([Chapter 2, §2.3](2-concrete-syntax.md#23-where-a-sentence-begins-and-ends)).
2. In the second row `since` is `because`, which may stand anywhere among the reason words and is
   capitalized when it begins the sentence. F is φ's reading, and the braces hold the core block
   that stands for the claim's justification: k is hidden and bound for this sentence alone, `this`
   in j names what it names before the sentence, and ‹ψ› reaches k, which the Show requires j to
   use. jψ is ⌈k₀⌉ for the latest fact k₀ of Γ whose formula is convertible with ψ's reading, if
   any, and otherwise evident[⌈k̄⌉] for some facts k̄ of Γ.
3. The third row applies when φ reads as a formula convertible with the formula of some fact of
   Γ, or when the sentence cites a result. `that` is optional, and `We know that` is `Recall that`.
4. The fourth row applies when φ's reading is convertible with the formula of the fact that
   `this` names, and mentions each local definition introduced after it.
5. The fifth row applies when φ reads as F and Γ ⊢ₒ (plain; ; ) ; evident[⌈k̄⌉] ⇐ F ⇝ e holds for
   some facts k̄ of Γ and some term e.[^reasons]
6. The words `because`, `Recall that`, `That is` and `Clearly` meet side condition 3 of [Chapter 6, §6.3](#63-claims).

## 6.7 Operations

An operation applies a function to both sides of an equation, and the claim after it is proved
from the fact so derived.

| Surface form | Core equivalent |
|---|---|
| Ω, we get φ := j  s̄ | have^arg (plain; ; ) d : ⌈f a = f b⌉ by ⌈congrArg f k⌉ · ⟦By d, φ := j  s̄⟧ |

**Side conditions.**

1. Ω is `Applying g to both sides of c`, and f is g; or Ω adds t to, subtracts t from, multiplies
   or divides both sides of c by t, and f is λ x · x + t, λ x · x − t, λ x · t * x (λ x · x * t
   `on the right`) or λ x · x / t.
2. c refers to a fact k whose formula is a = b in weak-head normal form, and `this equation` and
   `the last equation` are `the equation above`. f a and f b are β-reduced, and d is hidden, so
   `this` in j names d.
3. `we get` may be `we have`, `we obtain`, `we find that`, `we see that` or `getting`, and `, we
   get` may be `gives`, `produces`, `yields` or `shows that`. The claim may be a chain.[^operations]

## 6.8 Binders

`Let` introduces variables for a universally quantified goal. A type gives the domain directly;
a membership gives a collection, and the goal decides how the variable is introduced.

| Surface form | Core equivalent |
|---|---|
| Let x₁, …, xₙ : τ  s̄ | let x₁ : τ · … · let xₙ : τ · ⟦s̄⟧ |
| Let x₁, …, xₙ ∈ S  s̄ | ⟦Let x₁ ∈ S  …  Let xₙ ∈ S  s̄⟧ |
| Let x ∈ S  s̄ | let x : S · ⟦s̄⟧ |
| Let x ∈ S  s̄ | let x : ⌈A⌉ · suppose h : ⌈x ∈ S′⌉ · ⟦s̄⟧ |
| Let x ∈ S  s̄ | let x : ⌈↥S⌉ · ⟦s̄⟧ |
| Let x  s̄ | let x : ⌈A⌉ · ⟦s̄⟧ |
| Let B₁ and … and Bₖ  s̄ | ⟦Let B₁  …  Let Bₖ  s̄⟧ |
| Let B [be] such that φ  s̄ | ⟦Let B  Suppose φ  s̄⟧ |

**Side conditions.**

1. In the first row n ≥ 1 and in the second n ≥ 2. The names of a sentence are distinct, and none of
   them is in scope ([Chapter 3, §3.2](3-abstract-syntax.md#32-proofs), Fresh names).[^let-forms]
2. The third row applies when S reads as a type, that is, when its reading has a type whose
   weak-head normal form is a sort.[^carrier]
3. The fourth row applies when whnf(G) = Π y : A · B, and the weak-head normal form of B with y
   opened at x is Π z : P · C, where P, as it stands and not reduced further, is a membership
   relation with x among its arguments. S′ is the reading of S in Γ, before x is bound, by
   Σ; U; Γ ⊢ read[stated](S, none) = S′, so S cannot refer to x; and h is hidden. The gate looks
   only at the shape of P. The core's Suppose then checks x ∈ S′ against P by conversion, and
   refuses a different collection.
4. The fifth row applies otherwise, and ↥S is the type of S's elements, as the reader's coercion
   of S to a type yields it.[^carrier]
5. The sixth row applies when whnf(G) = Π y : A · B.
6. In the seventh row k ≥ 2 and each Bᵢ is a binder group of one of the forms above.[^groups] In
   the last row B is one such group, and the Suppose takes only the second row of
   [Chapter 6, §6.10](#610-suppositions).
7. Each Let in the result is checked by the core rule Let, which requires the domain to be data,
   x to be fresh, and the domain to be convertible with the domain the goal exposes.[^baseline]

## 6.9 Definitions

A definition names a term and records its equation.

| Surface form | Core equivalent |
|---|---|
| Let x = t  s̄ | let x = t naming equation x_def · ⟦s̄⟧ |
| Let x : τ = t  s̄ | let x = ⌈d⌉ naming equation x_def · ⟦s̄⟧ |

**Side conditions.**

1. `Define` is `Let` in both rows. x_def is the name x followed by `_def`, which a later sentence
   may cite; `this` never names it ([Chapter 6, §6.1](#61-conventions)).
2. In the second row Σ; U; Γ ⊢ read[stated](τ, none) = T, and d is t read at T:
   Σ; U; Γ ⊢ read[stated](t, some T) = d.[^typed]

## 6.10 Suppositions

`Suppose` opens a hypothesis of the goal, or, when the goal has none to open, supposes the
negation of the goal for a contradiction.

| Surface form | Core equivalent |
|---|---|
| Suppose φ₁, …, and φₙ  s̄ | ⟦Suppose φ₁  …  Suppose φₙ  s̄⟧ |
| Suppose φ  s̄ | suppose h : φ · ⟦s̄⟧ |
| Suppose φ  s̄ | suffices (plain; ; result of_not_not) ⌈¬¬G⌉ by of_not_not · suppose k : φ · keep k as h · ⟦s̄⟧ |
| Suppose for a contradiction that φ  s̄ | suppose k : φ · keep k as h · ⟦s̄⟧ |
| Suppose for a contradiction that φ  s̄ | the third row's translation |
| Suppose not  s̄ | ⟦Suppose for a contradiction that ⌈¬G⌉  s̄⟧ |

**Side conditions.**

1. `Assume` is `Suppose`, `that` after either is optional, and so is a comma after
   `contradiction`. In the first row n ≥ 2, and each φᵢ keeps its own naming clause.
2. The second row applies when whnf(G) = Π y : F′ · B and φ reads as F with F ≡ F′. The third
   applies otherwise, and its Suppose then requires F ≡ ¬G: φ states the negation of the goal.
3. The fourth row applies when the second row's condition holds and B is False; otherwise the
   fifth applies.
4. h is the name given by `, and call this h`, or a hidden one, and k is hidden. `Suppose not`
   names nothing.
5. After `Now` or `Similarly`, neither the third row nor the last applies.[^suppositions]

The third row is the contradiction reading: of_not_not reduces G to ¬¬G, whose product the
supposition opens, so `Suppose x ≠ 0` for the goal x = 0 begins a proof by contradiction, and the
supposition is kept.

## 6.11 Existentials

`Choose` eliminates an existential that its justification proves, and `Take` introduces one that
the goal states.

| Surface form | Core equivalent |
|---|---|
| L W Choose x : τ such that φ := j  s̄ | choose R x : τ, k : φ by j · keep k as h · ⟦s̄⟧ |
| L W Choose x ∈ S such that φ := j  s̄ | choose R x : S, k : φ by j · keep k as h · ⟦s̄⟧ |
| L W Choose x ∈ S such that φ := j  s̄ | choose R x : ⌈A⌉, k : ⌈x ∈ S′ ∧ F⌉ by j · keep k as h · ⟦s̄⟧ |
| L W Choose x₁, x₂, …, xₙ D such that φ := j  s̄ | choose R x₁ : D′, d : ⌈∃ x₂ … xₙ : D′, F⌉ by j · ⟦Choose x₂, …, xₙ D such that φ := ⌈d⌉  s̄⟧ |
| For each y, choose x y D such that φ, using c := j  s̄ | have^arg (plain; k₀; ) d : ⌈∀ y : K, ∃ z : T y, P y z⌉ by j · choose (plain; d; result eachChoice) x : ⌈Π y : K, T y⌉, k : ⌈∀ y : K, P y (x y)⌉ by ⌈eachChoice d⌉ · keep k as h · ⟦s̄⟧ |
| Take x = t  s̄ | take t · ⟦s̄⟧ |
| Take t  s̄ | take t · ⟦s̄⟧ |
| Take t₁, …, tₙ  s̄ | ⟦Take t₁  …  Take tₙ  s̄⟧ |

**Side conditions.**

1. L, W and R are as in [Chapter 6, §6.3](#63-claims), and `There exists`, `There exist` and `There is` are `Choose`. h is
   named by `, and call this h` or hidden; k and d are hidden.[^choose]
2. The second row applies when S reads as a type, and the third when S reads as S′ of type
   Set A, with φ reading as F for x : A; other collections are refused.
3. In the fourth row n ≥ 2, D is `: τ` or `∈ S` with S a type, D′ is τ or S, F is φ's reading
   with x₁, …, xₙ in scope, and a naming clause stays with the sentence in the recursion.
4. In the fifth row c refers to the fact k₀, and K is the type of the variable k₀'s formula
   quantifies first. D is `: τ` or `∈ S`, and T y is the reading of τ or S with y : K in scope,
   except that when S reads as S′ y of type Set A, T y is A and P y z begins with the conjunct
   z ∈ S′ y. P y z is φ's reading with z for x y.[^each-choice-binder] eachChoice is the result
   (∀ y, ∃ z, Q y z) → ∃ f, ∀ y, Q y (f y), z's type depending on y. The sentence takes no naming
   clause, so h is hidden.
5. Take's rows apply when whnf(G) = Exists A (λ y : A₁ · F). In the sixth row x names the witness
   for the reader and is not checked, since host terms record no bound names (Chapter 3); in the
   last n ≥ 2.[^take]

## 6.12 Cases and induction

Cases on propositions apply Or.elim, and an induction applies its variable's principle.

| Surface form | Core equivalent |
|---|---|
| L W We consider the cases ψ₁ and ψ₂  Case ψ₁ {p̄₁}  Case ψ₂ {p̄₂} | cases [] for [] via Or.elim [ψ₁, ψ₂] (reason R, side ⌈Classical.em F₁⌉) {inl [k₁] · keep k₁ as h₁ · ⟦p̄₁⟧, inr [k₂] · keep k₂ as h₂ · ⟦p̄₂⟧} |
| L W We consider the cases ψ₁ and ψ₂ := j  Case ψ₁ {p̄₁}  Case ψ₂ {p̄₂} | cases [] for [] via Or.elim [ψ₁, ψ₂] (reason R, side j) {inl [k₁] · keep k₁ as h₁ · ⟦p̄₁⟧, inr [k₂] · keep k₂ as h₂ · ⟦p̄₂⟧} |
| L W We consider the cases ψ₁, …, and ψₙ := j  Case ψ₁ {p̄₁}  …  Case ψₙ {p̄ₙ} | cases [] for [] via Or.elim [ψ₁, ⌈Ψ₂ ∨ ⋯ ∨ Ψₙ⌉] (reason R, side j) {inl [k₁] · keep k₁ as h₁ · ⟦p̄₁⟧, inr [k] · ⟦We consider the cases ψ₂, …, and ψₙ := ⌈k⌉  Case ψ₂ {p̄₂}  …  Case ψₙ {p̄ₙ}⟧} |
| Q  In each case, {p̄} | ⟦Q  Case ψ₁ {p̄}  …  Case ψₙ {p̄}⟧ |
| We use induction on x₁, …, xₖ [using E] [, for every ȳ]  Case π₁ {p̄₁}  …  Case πₘ {p̄ₘ} | cases [x₁, …, xₖ] for [ȳ] via E [⌈b̄⌉] {c₁ [z̄₁] · ⟦p̄′₁⟧, …, cₘ [z̄ₘ] · ⟦p̄′ₘ⟧} |
| We use strong induction on n [, for every ȳ]  s̄ | cases [n] for [ȳ] via Nat.strongRecOn [] {ind [z̄] · ⟦s̄⟧} |
| We use strong induction on [m =] e [, for every ȳ]  s̄ | suffices (plain; ; ) ⌈∀ m : ℕ, m = e′ → G⌉ by ⌈λ g · g e′ (Eq.refl e′)⌉ · let m : ℕ · suppose hm : ⌈m = e′⌉ · ⟦We use strong induction on m [, for every v̄]  s̄⟧ |
| We use [strong] induction on the size [m] of e [, for every ȳ]  s̄ | ⟦We use strong induction on [m =] sizeOf (e) [, for every ȳ]  s̄⟧ |

**Side conditions.**

1. L, W and R are as in [Chapter 6, §6.3](#63-claims). A case analysis ends its block, with one arm for each case; its
   arms' suppositions are kept, hᵢ is the name a naming clause on arm i's heading gives or else
   hidden, and k₁, …, kₙ and k are hidden.[^cases]
2. A pair of cases needs no reason when the second is the negation of the first. So the first row
   applies when F₂ ≡ᵣ ¬F₁, where Fᵢ is ψᵢ's reading. Then ψ₂ is ¬ψ₁, or it denies ψ₁ in other
   words: a ≠ b for a = b, a ∉ S for a ∈ S, `x is not prime` for `x is prime`. A pair with the
   negation first, or with a negation that a definition hides, gives its reason as the second row
   does.
3. In the second and third rows j proves the side premise ψ₁ ∨ ⋯ ∨ ψₙ with the reason R. In the
   third row n ≥ 3, and Ψᵢ is ψᵢ's reading. In the first three rows each arm's heading is one of
   the ψᵢ, and the arms come in any order.
4. In the fourth row Q is the first sentence of one of the first three rows, without its arms, and
   ψ₁, …, ψₙ are its cases. `In each remaining case, {p̄}` stands for the arms not written.
5. In the fifth row the targets are distinct variables, which `and` may join. E is the principle
   `using` names, or else the eliminator the language registers for the targets' types (Appendix
   D), Nat.recAux for ℕ. b̄ are E's parameters: when E is a definition f's functional induction,
   the arguments of the goal's calls of f at the targets, which must agree, or else what the
   targets' types make them, as List.rec takes A from x : List A; one left undetermined is
   refused. c₁, …, cₘ are E's cases in E's order, each named by exactly one heading, in any
   order, as `Case 0` names zero and `Case n + 1` succ; p̄′ᵢ is the block under cᵢ's heading. z̄ᵢ
   gives cᵢ's fields and hypotheses hidden names in E's order. In the arm ([Chapter 6, §6.1](#61-conventions)) each field bears
   the name its pattern gives it; a hypothesis for a named field bears ih followed by the field's
   name, as ihys in `Case x :: ys`, and one for no single field bears ih. A hypothesis is for a
   field when E has one target and the hypothesis states E's motive at that field, or at the field
   applied to arguments.[^induction]
6. The sixth row applies when n is a variable of type ℕ, not a definition; z̄ gives the value and
   its hypothesis hidden names, and in the arm ([Chapter 6, §6.1](#61-conventions)) they bear the names n and ih. In the seventh,
   e′ is e read at ℕ; m is the name written, or else the first of n, m, k, n′, m′ and k′ that no
   entry of Γ bears and that no value of Γ has below the line, as aₙ has n, or else a hidden name;
   hm is h followed by m when the text writes `m =`, and hidden otherwise; and v̄ is the latest
   variable e′ mentions that is not a definition, a proof or an instance, if there is one, followed
   by the variables of ȳ not already listed, `, for every v̄` being omitted when v̄ is empty.[^strong]
7. Each induction relies on a premise of Cases (Figure 5.7). When Cases has targets,
   some arm's term uses a hypothesis that E declares. Arta Lean's private specification at
   commit 31dd5d414 describes this requirement under "Dependence." So an induction whose
   hypotheses no case uses is refused, and so is one by a principle that declares none.[^no-hypothesis]

## 6.13 Parts and frames

A result stated in parts is proved part by part, and a frame announces what follows it.

| Surface form | Core equivalent |
|---|---|
| Proof of (ℓ₁) {p̄₁}  Proof of (ℓ₂) {p̄₂} | split {ℓ₁ : ⟦p̄₁⟧, ℓ₂ : ⟦p̄₂⟧} |
| Proof of (ℓ₁) {p̄₁}  …  Proof of (ℓₙ) {p̄ₙ} | split {ℓ₁ : ⟦p̄₁⟧, g : ⟦Proof of (ℓ₂) {p̄₂}  …  Proof of (ℓₙ) {p̄ₙ}⟧} |
| (ℓ₁) p̄₁  …  (ℓₙ) p̄ₙ | ⟦Proof of (ℓ₁) {p̄₁}  …  Proof of (ℓₙ) {p̄ₙ}⟧ |
| First suppose φ₁ {p̄₁}  Conversely, suppose φ₂ {p̄₂} | split {g₁ : ⟦Suppose φ₁  p̄₁⟧, g₂ : ⟦Suppose φ₂  p̄₂⟧} |
| L W It suffices to show that φ := j  s̄ | suffices R φ by j · ⟦s̄⟧ |
| We need to show that φ  s̄ | suffices (plain; ; ) φ by ⌈λ g : F · g⌉ · ⟦s̄⟧ |
| To prove that φ, s  s̄ | ⟦We need to show that φ  s  s̄⟧ |
| To do this, s  s̄ | ⟦s  s̄⟧ |

**Side conditions.**

1. In the first two rows G conjoins the statement's labeled parts, nested to the right, and the
   headings name them in order; in the second n ≥ 3 and g is hidden. A later part cites an earlier
   one as (ℓᵢ).[^split-parts] A heading such as `Proof of (a) and (b)` proves its parts' conjunction as one part,
   and a single heading that names every part is a proof without headings. When headings group or
   reorder the parts, G is first reduced by suffices (plain; ; ) ⌈P⌉ by ⌈b⌉, where P conjoins the
   headings' parts in heading order and b rebuilds G from P; and when a split's first component
   proves a group q, its second component begins with have^remark (plain; ; ) ℓ : ⌈Fℓ⌉ by ⌈πℓ q⌉
   for each part ℓ of q in order, πℓ projecting ℓ's formula Fℓ.
2. In the third row each label begins the line of its part's first sentence or stands alone on
   a line, and each part's proof ends before the next label. A label (ℓ) may be written `To prove
   (ℓ),`.
3. In the fourth row whnf(G) = Iff F₁ F₂, g₁ and g₂ are hidden, and each Suppose takes only the
   second row of [Chapter 6, §6.10](#610-suppositions).
4. `It suffices to prove` is `It suffices to show`, `that` is optional here and in `We need to
   show`, and L, W and R are as in [Chapter 6, §6.3](#63-claims).
5. The sixth and seventh rows apply when φ reads as F with F ≡ G. `To show`, `To check` and `To
   verify` are `To prove`, and `To complete the proof` and `To get started` are `To do
   this`.[^parts]

A proof without part headings is ⟦s̄⟧ at its statement's goal (Chapter 7).

## 6.14 Forms not defined here

Some forms of the earlier Lean implementation have no translation here: naming an intermediate
link, and a link's range or trailing `, since ψ`; a claim's inline consequence (`, so ψ`,
`, which implies that ψ`) or `, taking x = t`; `By definition`; operations on inequalities,
`Taking`, `Replacing` and `Substituting`; other binder predicates in `Let`; `Define` by a
formula or a property; an untyped `Choose`; simultaneous induction and `We consider how f x was
computed`; `Now suppose` as a new case; `Without loss of generality` and `Similarly`; and the
other frames, such as `It remains to show`.[^undefined-forms] Appendix E records those planned
for coming releases.

[^further-forms]: Known nonconformance: Arta Lean's book reader also accepts sentences that no table
    of this chapter has, among them `By h, hence q`, `By h, by k, q`, `By h, we have q`,
    `By hypothesis, q`, `This implies q` without `that`, `Apply f to both sides of h, getting q`,
    `Unfolding f, we consider the cases p and ¬ p`, `In the case p,`,
    `Because p, it suffices to show that q`, `To prove uniqueness, let y ∈ ℕ`, and `Now suppose` for
    `Conversely, suppose`. It also accepts the citations `the definition of x` and
    `the induction hypothesis for n`, and both readers accept `this equation above`. The range that
    it accepts after a claim, `φ for every n ∈ ℕ`, binds n as a quantifier does, for φ and for what
    the same sentence says to follow from φ.
    In a proof that conditions are equivalent the book reader accepts `First suppose (a) holds`,
    `Then (b) holds, proving that (a) implies (b)`, `This completes the proof that (a) implies (b)`
    and `We have shown that (a) ⇒ (b) ⇒ (a)`. It accepts a number or a capital letter before a
    sentence, as in `(2.29) We have m = k` and `(A) We have a = c`. Before a sentence that states no
    fact, such as `It suffices to show that q`, the number names the latest fact. It accepts
    `In each case, S` in an induction, and `By extensionality, it suffices to show that p`, but no
    reason after it. And it accepts `We use induction on k, proving P for k = 0, …, n`, where the
    proof need not use a hypothesis or the result. [Chapter 6, §6.14](#614-forms-not-defined-here)
    names other such forms.

[^leads]: Known nonconformance: Arta Lean's book reader refuses a lead before `We claim`, `Define`,
    an operation, `This completes the proof`, `For each`, `First suppose`, `We need to show`,
    `To prove that` and `To do this`, and `Conversely,` before `suppose not`. The manuscript reader
    refuses one before `Define`, an operation, `For each` and `First suppose`, and before `We claim`
    when the claim and its block both have a relation sign. It also refuses
    `Now this completes the proof`, and accepts `Now This completes the proof`.

[^formula]: Known nonconformance: Arta Lean's manuscript reader resolves ‹φ› structurally without
    unfolding, as this rule requires. Arta Lean's book reader through v0.4.1 hands ‹φ› directly to
    Lean's `assumption`, which compares facts up to unfolding, newest first. In v0.4.2 the book
    reader tries structural matching first, then falls back to reducible conversion (accepting
    wildcards and reducible projection differences) and then to Lean's `assumption` (unfolding at
    default transparency); both fallbacks can select a fact whose formula matches φ only after
    unfolding or wildcard instantiation.

[^equation]: Known nonconformance: Arta Lean's manuscript reader resolves `the equation above` only
    as an operation's operand ([Chapter 6, §6.7](#67-operations)), refusing it as a sentence reason
    such as `By the equation above`. Arta Lean's book reader accepts `the equation above` both as a
    sentence reason and as an operation's operand, under two different rules: as a sentence reason it
    inspects each non-definition fact under leading universal quantifiers for a syntactic `=` or `≠`
    without unfolding (so `By the equation above` accepts a lone `n ≠ 0` or `∀ k, k = k`, while
    refusing a defined equality alias); as an operation's operand it looks for an unquantified `=`
    with unfolding. For operation operands, Arta Lean's manuscript reader unfolds only definitions
    that are neither projections nor instances and have no notation of their own (refusing both
    reducible and ordinary definitions with notation); Arta Lean's book reader first tests for
    equality after reducible normalization (`whnfR`) before checking those exclusions on explicit
    unfolding, so it accepts a reducible (`abbrev`) equality alias even with its own notation,
    whereas both readers pass over an ordinary definition with its own notation such as
    a ≡ b [ZMOD n] to an earlier equation and refuse it cited by name.

[^tactics]: Known nonconformance: Arta Lean's book reader does not accept the bare closer calls κ
    or κ[t₁, …, tₙ] of this table. Instead it accepts Lean `by …` tactic scripts (citation steps
    such as `rw`, `simp […]`, `unfold` and `exact` followed by at most one closing procedure from
    its classifier's registered closers: `ring`, `omega`, `linarith`, `nlinarith`, `norm_num`,
    `positivity`, `decide`, `gcongr`, `field_simp`, `simp_all`, `assumption` and `inspection`, plus
    Almanac-registered closers such as `linear_combination` and `simpa`), running in Lean's full
    local context without `J-Closer`'s signature and telescope restriction (`Restriction`,
    [Appendix D](D-auxiliary-definitions.md)) or its `usesFacts` and `usesResults` checks
    ([Chapter 5, §5.4](5-sentences.md#54-justifications-arguments-and-components)). So a fact that a
    sentence cites can count as used though the claim does not need it: with a ≤ 3 and h : 1 ≤ a
    among the facts, `By h, a ≤ 4` passes with `by omega`, which reads every fact in scope. Inside a
    book, however, closer registration is distinct from book scope: each arithmetic or algebraic
    procedure (`ring`, `ring_nf`, `linear_combination`, `norm_num`, `omega`, `linarith`,
    `nlinarith`, `positivity`, `gcongr`, `field_simp`) is accepted only if an imported chunk
    declares it, and no shipped chunk declares `gcongr` or `field_simp`, so books refuse both as
    undeclared procedures. The book reader also accepts nested `by …` scripts inside applications,
    tuples, `show … from by …`, lambda terms (`↦ by …`, for which
    [Chapter 5, §5.4](5-sentences.md#54-justifications-arguments-and-components) has no rule), and
    local definitions (`Let x : τ = … by …`). Arta Lean's manuscript reader accepts bare closer
    calls and refuses `by …` scripts.

[^simp]: Known nonconformance: Arta Lean's manuscript reader refuses `simp only` without a
    bracketed list, and reads a closer's name as a term when a local entry bears it. Arta Lean's
    book reader uses `by …` tactic scripts rather than bare closer calls ([Chapter 6, §6.2](#62-justifications)).

[^terms]: Known nonconformance: Arta Lean's book reader refuses some terms of the fifth row that the
    manuscript reader accepts. It refuses a lemma of a procedure's theory that the text names, such
    as `ne_of_gt this`, and so the proof printed in
    [Chapter 1, §1.3](1-introduction.md#13-how-a-proof-is-checked). And it wants an inner step as a
    sentence of the text. So it refuses a result applied directly to another result's proof, as in
    `foo (bar h)`, and a `.trans` that joins anything but two stated facts, their parts or their
    `.symm`, as in `(h.trans k).trans l`. It accepts `h.trans k.symm`, `foo h.symm` and
    `Or.inl (bar h)`.

[^app]: Known nonconformance: Arta Lean's manuscript reader reads an application or tuple that
    contains a closer call as a written term, so the closer is not run. Arta Lean's book reader
    uses `by …` tactic scripts rather than bare closer calls ([Chapter 6, §6.2](#62-justifications)).

[^citations]: Known nonconformance: neither reader of Arta Lean implements the core's full
    head-reduced live credit ([Chapter 5, §5.3](5-sentences.md#53-obligations),
    [Appendix D](D-auxiliary-definitions.md), `Credit.Occurs` and `Credit.DefinitionMet`). Arta
    Lean's manuscript reader records a cited data constant or local definition as a result and
    checks syntactic occurrence of its name or one of its equations (confirming the constant is
    data only when an equation occurs), supplemented by a separate surface normalization pass.
    Arta Lean's book reader strips unused local bindings and checks dependency occurrence without
    full βζ credit or context-definition unfolding. Both readers can therefore accept a citation
    that the term mentions without live credit, or diverge from `Credit.Occurs` on definitions
    unfolded from Γ. The book reader also takes the words of an axiom of a structure in scope for a
    citation of it, as in `By (multiplicative identity), 1 • v = v`.

[^reason-words]: Known nonconformance: Arta Lean's book reader takes one reason word in a sentence,
    and counts `this`, `the equation above`, `Recall that`, `That is` and `Clearly` among them. So
    it refuses `Hence, by this, q`, `Hence this implies that q` and `Hence clearly q`. It also
    refuses `, using the equation above` after a claim and `, using this` after a link. The
    manuscript reader accepts any number of reasons in any order, as in `Hence therefore q` and
    `By h, hence by k, q`.

[^word-claims]: Known nonconformance: in `If p, then q := j` Arta Lean's book reader reads j as a
    proof of q that may use p, and refuses a proof of p → q. The manuscript reader refuses a claim
    that begins with If, For all or There exists, except as a choice, and it accepts
    `Remark: y = y`, where no word leads the claim. The book reader refuses `for all`, `for every`
    and `for each` after ∧, ↔ or ¬ in a claim, as in `Then P 0 ∧ for all n ∈ ℕ, P n`, unless
    parentheses stand around that part. It also refuses them at the beginning of a claim if a chunk
    is open that has a sign beginning with `for`, such as `DirichletZeros`. It takes `For every` and
    `For each` at the beginning of a claim as it takes `For all`.

[^claimforms]: Known nonconformance: Arta Lean's manuscript reader accepts a reason before
    `We claim`, which it checks against the block's proof, except where the claim and the block both
    have a relation sign; it refuses `Remark:` before a claim that begins with If. Arta Lean's book
    reader refuses a reason before `We claim` and accepts `Remark:` before `If`, but also accepts
    `Remark:` before a choice (`Remark: Choose …` and `Remark: There exists …`), which this table
    does not define.

[^names]: Known nonconformance: both readers of Arta Lean refuse a name given by
    `, and call this h`, here and in [Chapter 6, §6.4](#64-chains),
    [Chapter 6, §6.10](#610-suppositions), [Chapter 6, §6.11](#611-existentials),
    [Chapter 6, §6.12](#612-cases-and-induction) and [Chapter 6, §6.13](#613-parts-and-frames),
    unless a later sentence visibly cites it outside justifications; use only in a justification or
    through `this` (including `By this`) does not count. Arta Lean's manuscript reader requires the
    name to appear in a reason, a contradiction's partners, an operation's operand or the `using` of
    `For each`; Arta Lean's book reader enforces visible citation by default under `arta.names`
    (`error`, overridable with `off`), refusing a name that no sentence cites outside justifications
    and naming clauses. The book reader also refuses a reason such as `same (g 0)` when g is a
    variable of the proof and an earlier result is called g too.

[^naming-binders]: Known nonconformance: for the one-binder forms—claims (`We claim`, `We have`,
    `Remark:` claims and chains) and the directions of an equivalence (`First suppose` and
    `Conversely, suppose`, [Chapter 6, §6.13](#613-parts-and-frames))—Arta Lean's manuscript
    reader introduces a single fact binder named h for `, and call this h`, as these translations
    specify. Arta Lean's book reader instead runs the unnamed sentence first—introducing its
    default fact binder `this` (observed as unnamed)—and then applies `Rule.note` to alias that
    fact as h, introducing a second fact binder for the same proposition: on named claims this
    emits a second `Rule.note` after the claim's own `Rule.note`, whereas on `First suppose` and
    `Conversely, suppose` (which introduce `this` via `Rule.iff` or `Rule.suppose` without
    `Rule.note`) it adds one `Rule.note` where the translation specifies one binder and no
    `Rule.note`. Plain `Suppose φ, and call this h` binds h directly without `Rule.note` in both
    readers; and for contradiction suppositions ([Chapter 6, §6.10](#610-suppositions)) and
    `Choose` ([Chapter 6, §6.11](#611-existentials)), where this chapter's translations themselves
    require a hidden binder k followed by `keep k as h` ([Chapter 6, §6.1](#61-conventions)), the
    book reader's single `Rule.note` alias after the default binder matches that two-binder `keep`
    shape rather than duplicating a one-binder form (removing it would violate those translations).
    Settled in Round 6 of the Arta Lean in-sync plan (Chapter 6, §§6.2–6.7).

[^symmetry]: Known nonconformance: Arta Lean's manuscript reader since v0.4.0 compares swapped
    equations semantically by reducible conversion (or ordinary conversion with `, as desired`)
    rather than by syntactic goal text, but also applies symmetry to a closing chain ending
    `, as desired`, which [Chapter 6, §6.4](#64-chains) does not define. Arta Lean's book reader
    applies symmetry only when both the claim and the goal are already syntactic equations, without
    unfolding the goal even when `, as desired` is written. It too closes a goal by a chain whose
    two ends are the goal's, exchanged.

[^closing]: Known nonconformance: since v0.4.0 both readers of Arta Lean compare bare closing
    claims and chains with the goal by reducible conversion (allowing ordinary unfolding with
    `, as desired` or `, completing the proof`). However, Arta Lean's book reader refuses a
    non-closing claim (`Have`) that states the goal, contrary to [Chapter 6, §6.3](#63-claims)
    (position decides whether a claim closes the goal); and with `, as desired` or `, completing
    the proof` the book reader also closes a goal whose other conjuncts are facts already known, and so
    the goal `∃! y : A, ψ` by a claim of ψ where one of them says that y is unique, which this section
    does not define. Arta Lean's manuscript reader allows a non-closing claim that states the goal, and
    does not close the goal `∃ y : A, ψ` by a claim of ψ. In `zero_smul` it refuses a last claim that
    repeats the heading's formula, unless the claim ends `, as desired`. The book reader also lets a last
    claim say more than the goal: `Then p ∧ q, as desired` closes the goal p. It does so, and supplies
    known parts, also after `, proving that (b) implies (a)`.

[^unused-claims]: Known nonconformance: both readers of Arta Lean drop the remarks that nothing uses
    before they look for what a proof uses. So they refuse a claim, a choice's property or an
    induction hypothesis that only such a remark uses, though the core rules count that use. The
    book reader also counts a claim as used when a used fact unfolds to it or the proof uses the
    projection that gives it from a conjunction, and so accepts some claims that nothing uses. The
    manuscript reader refuses these.

[^chain-references]: Known nonconformance: in a chain of Arta Lean's book reader no link can refer
    to a link before it. In every link `this` is the fact before the chain, and ‹φ› does not find an
    earlier link. And when a reason before the chain cites `this`, a definition made since that fact
    must occur in the relation that the chain proves: an occurrence in a link does not count.

[^contradiction-rule]: Known nonconformance: Arta Lean's manuscript reader translates a bare
    `, a contradiction` claim (the third row) to `have^arg` followed by `show`, as this table
    specifies. Arta Lean's book reader checks the claim through its `Arta.Rule.contradiction`
    marker, and its reading observer labels the third row's claim node `have^restate` instead of
    `have^arg`. Settled in Round 6 of the Arta Lean in-sync plan (Chapter 6, §§6.2–6.7).

[^again]: Known nonconformance: Arta Lean asks for the `Take y` also where the statement or the claim
    writes the ∃ in a branch of an `if` or a `match`, and where its proof binds y again: after `Without
    loss of generality`, in an induction `for every y`, in the cases of an x of which the type or the
    value of y speaks, and in a replay that does not state what it puts for y.

[^completing]: Known nonconformance: in a proof with parts, Arta Lean's manuscript reader refuses
    `, completing the proof` and `This completes the proof`, and refuses `, completing the proof of
    (ℓ)` in a part whose heading names several; it also accepts a reason before `This completes the
    proof`, checked against the fact `this` names. Arta Lean's book reader checks remaining open
    goals directly and refuses a reason before `This completes the proof`. It refuses
    `, completing the proof of (ℓ)` in `Proof of (ℓ)`, where it accepts `, as desired`. And it
    refuses `This completes the proof` after a claim that states the goal only by unfolding, and
    after a `Let` or `Suppose` of the proof's own unless the lines under that sentence are indented.
    In both places it accepts `, completing the proof`.

[^contradiction-term]: Known nonconformance: Arta Lean's manuscript reader supplies `absurd e₁ e₂`
    directly as the closing term j′ of contradiction endings and standalone contradiction sentences
    when a negating pair is found, as this side condition specifies (falling back to the inspection
    closer when no pair is found and `evident` is registered). Arta Lean's book reader wraps the
    contradiction proof inside its `Arta.Rule.contradiction` marker
    (`Arta.Rule.contradiction claim goal h (fun _ => …)`) across all four contradiction forms
    (rows 3–6), and its reading observer emits that `Arta.Rule.contradiction` application as the
    supplied term on the observed third-row and fifth-row sites instead of bare `absurd e₁ e₂`.
    Settled in Round 6 of the Arta Lean in-sync plan (Chapter 6, §§6.2–6.7).

[^negation]: Known nonconformance: Arta Lean's manuscript reader unfolds only reducible definitions
    when looking for a negation or a conjunction, so where more unfolding exposes one it falls back
    to inspection, or refuses if a partner is named. Arta Lean's book reader likewise searches up
    to reducible unfolding when no partner is named (falling back to inspection), but when a
    partner is named (`which contradicts …`) it checks negation by ordinary conversion (default
    transparency, accepting a negation hidden behind an ordinary definition) as well as clashing
    constructor values. In the fourth row both readers introduce the claim as `this` before
    resolving its partners, so `this` names the claim itself rather than the preceding fact, and
    the manuscript reader also refuses `this` and `the equation above` as partners. The book reader
    tries the named partners one at a time. So it refuses `This contradicts hp and hq` beside
    `¬ (p ∧ q)`, and a partner or a claim of which only one conjunct clashes, though it accepts such
    a conjunct where no partner is named. It accepts a result as a partner, and a fact such as p → ¬
    q, which it applies to the facts at hand. And it refuses `, a contradiction` when the
    contradiction that it finds does not use the claim, which can happen when the facts before the
    claim already contradict each other. It takes any term as a partner, so a step can hide there,
    as in `This contradicts hqr (hpq hp)`. Where no fact negates another, side condition 4 has the
    inspection closer prove the goal. The book reader has it prove False, so for the goal p → p it
    refuses `This is a contradiction` after `Suppose p`.

[^desired-result]: Known nonconformance: Arta Lean's book reader refuses this sentence without
    `:= j`, and with `Hence` or `By h,` before it. The manuscript reader accepts all three.

[^reasons]: Known nonconformance: Arta Lean's manuscript reader refuses every form in this table,
    `Because` and `Since` as outside its release and the others as unsupported. Arta Lean's book
    reader accepts all five rows of this table, and also accepts `By definition` and a trailing
    `, since ψ` on a claim or chain link ([Chapter 6, §6.14](#614-forms-not-defined-here)). Before
    or after `because ψ` it takes no other reason word and no `By` list, and it lets j use the fact
    that ψ repeats, which `this` names. It compares after `Recall that` without unfolding, but after
    `By h` it accepts a `Recall that` whose claim no fact states. It accepts `That is` before the
    latest equation with its sides exchanged. After either it refuses a claim that begins with If.
    And it refuses `h and k show that q`, though it accepts the other three verbs. After `Because p`
    it accepts a j that uses only the conjunction from which p came. And after `Because p,` it
    passes over `we know that`, so `Because p, we know that q` states a new q.

[^operations]: Known nonconformance: Arta Lean's manuscript reader accepts only
    `Adding t to both sides` of an equation. Arta Lean's book reader accepts all five operations of
    this table, and also extends operations to `Taking` and `Replacing`, and to inequalities where a
    phrase declared with `@[operation]` does so, but not to `Adding t to both sides` of an
    inequality ([Chapter 6, §6.14](#614-forms-not-defined-here)). It accepts `on the left`,
    `Adding these two equations`, `Subtracting these two equations` and `Subtracting h from k`, and
    it gives t • a = t • b for `Multiplying both sides of h by t` where t is a scalar. It takes any
    term as the equation, a result or a chain of steps such as `(h.trans k)`.
    It reads `the inequality above` as `the equation above`: after a = b and then a ≤ d,
    `Adding 1 to both sides of the inequality above` gives a + 1 = b + 1.
    `Dividing both sides of h by t` needs t ≠ 0 among the facts, since its check for junk values
    asks for it. In the book reader j cannot use the equation that the operation starts from. The
    manuscript reader refuses the equation of a definition there, as in
    `Adding t to both sides of u_def`.

[^let-forms]: Known nonconformance: in a proof Arta Lean's book reader also accepts `Let h` for a
    hypothesis, `Let n, m` without a domain, `Let x : ℕ ∈ S`, groups that a comma joins,
    `Let x : S` for a set S, and `Let x ∈ {y : ℕ | 3 < y}` where the goal
    is ∀ x : ℕ, 3 < x → φ. It also accepts a noun, as in `Let p be a prime`. And in both readers
    `Let` unfolds a definition of the proof, which [Chapter 5, §5.6](5-sentences.md#56-binders) does
    not: they accept `Let n : ℕ` after `Let q = (∀ n : ℕ, 0 ≤ n)` and `Take q`.

[^carrier]: Known nonconformance: in the third and fifth rows both readers of Arta Lean read S at
    an expected sort, so the reader inserts any coercion. The core Let reads its domain with no
    expected type, which cannot express that request; the third row reads S as written, and the
    fifth supplies ↥S.

[^groups]: Known nonconformance: Arta Lean's manuscript reader refuses a proof `Let` of several
    groups, such as `Let m ∈ ℕ and v : Fin m → V`. Arta Lean's book reader accepts multi-group
    proof `Let`.

[^baseline]: Known nonconformance: after a variable introduced alone—`Let x : τ` or `Let x` in both
    readers, and in Arta Lean's book reader also `Let x ∈ S` whenever `S` reads as a type and
    introduces only a variable without a membership fact—Arta Lean lets no earlier fact meet a
    later consequence word, which hence (`Language.met`, [Appendix D](D-auxiliary-definitions.md))
    allows. Only Arta Lean's manuscript reader exempts `Let x ∈ S` when it introduces a variable
    alone.

[^typed]: Known nonconformance: since v0.4.0 both readers of Arta Lean read t at expected type T up
    to conversion, and the manuscript reader conforms to this side condition. Arta Lean's book
    reader binds x at the written type T rather than d's inferred type, records no equation x_def
    when t is a proof, and also accepts local `Define` by a formula or a unique property
    ([Chapter 6, §6.14](#614-forms-not-defined-here)).

[^suppositions]: Known nonconformance: Arta Lean's book reader refuses a plain `Suppose` of the
    goal's negation, the third row, and asks for `Now suppose` instead. It refuses
    `Suppose for a contradiction that p` when the goal is p → False or a definition that unfolds to
    ¬ p, unless that definition is reducible, as ≠ is: for the goal a ≠ b it accepts
    `Suppose for a contradiction that a = b`. For a goal ¬ p its `Suppose not` supposes p, not ¬ ¬
    p, and it refuses `Suppose for a contradiction that ¬ ¬ p`. And it accepts `Now suppose not` and
    `Similarly, suppose not`. The manuscript reader accepts the third row, and the contradiction for
    such a definition, and it refuses `Now suppose not`. Both readers also accept a comma after
    `Suppose` in `Suppose, for a contradiction, that p`.

[^choose]: Known nonconformance: Arta Lean's manuscript reader refuses the fourth row
    (`Choose x₁, x₂, …, xₙ D`), and refuses `choose` in lower case after a lead or a reason, as in
    `By h, choose x : τ such that φ := j`; in the fifth row (`For each`) it requires c to name one
    fact, takes d's claim to be k₀'s formula rather than the sentence's, and refuses a domain
    written for y. Arta Lean's book reader accepts the fourth row and lowercase `choose`, and
    extends this table by accepting individually typed witnesses `Choose (x : τ) (y : σ) such that
    φ`, `and`-separated multi-group witnesses `Choose x₁ D₁ and x₂ D₂ such that φ`, untyped
    witnesses `Choose x such that φ` ([Chapter 6, §6.14](#614-forms-not-defined-here)), and other
    binder predicates or noun phrases in `Choose`, as in `Choose x > t such that φ`, whose t is read
    before x is bound. It also accepts `Choose y ∈ S` for a list S,
    `Choose x, y ∈ S` for a set S, and `For each k, choose` without `using` or with a domain written
    for k. In the third row with a set S it keeps the one fact x ∈ S ∧ φ, as this rule does. So φ
    can stay unused, and ‹φ› finds no fact. Where F is a type, it refuses `‹∃ a ∈ F, φ›` as the
    justification of `Choose a ∈ F such that φ`, and takes `‹there exists a ∈ F such that φ›`. In
    the fifth row it does not take the type of y from c, so the author writes a type that only c
    gives, as in `For each k : ℕ, choose …`. After `Choose x, y ∈ D such that φ` it keeps no fact
    ∃ y, φ, which the fourth row keeps, so ‹∃ y, φ› finds nothing.

[^each-choice-binder]: Known nonconformance: Arta Lean's manuscript reader keeps the written index
    name y in the pointwise function's domain and property readings (for example, `i` for
    `For each i, choose …`). Arta Lean's book reader derives the chosen function's type and
    property from `Arta.Rule.eachChoice`, whose return type binds its index under the fixed name
    `k`, and its reading observer reads the binder name from those elaborated `∀` types rather
    than from the written syntax, so the index binder is recorded as `k` instead of the written
    name y. Settled in Round 7 of the Arta Lean in-sync plan (Chapter 6, §§6.8–6.13).

[^take]: Known nonconformance: Arta Lean's manuscript reader requires the x of `Take x = t` to be
    the name the goal binds, and refuses the last row (`Take t₁, …, tₙ`). Arta Lean's book reader
    accepts the last row (plain multiple witnesses `Take t₁, …, tₙ`), does not accept the
    named-witness syntax `Take x = t` of the sixth row, and extends `Take` beyond this table with
    bounded and justified `Take` (`Take t := j` and `Take t₁, …, tₙ := j`, discharging existential
    bounds) and unique-existence `Take` for ∃!. After `Take t` for ∃! the parts of what is left are
    goals of their own, and it refuses a claim of the whole. For a bounded existential it refuses
    `Take t` without j, and after `Take t := j` it accepts a claim of the whole only if that ends
    `, as desired`. It refuses `Take`, with or without j, if the goal is a reducible name for a
    bounded existential. Where the bound becomes visible only after more than reducible unfolding of
    the goal, as for `y ∈ {y | ∃ x ∈ U, y = f x}`, or after any unfolding inside the existential,
    `Take t` needs no j and leaves the whole as the goal. It reads `∃ n, 0 < n ∧ p n` as a bounded
    existential, so `Take 1` needs a reason for 0 < 1, and `∃ x, p x ∧ ∀ y, p y → y = x` as ∃!.

[^cases]: Known nonconformance: Arta Lean's manuscript reader accepts only the first two rows, with
    exactly two arms, and refuses three or more cases, `In each case`, and a naming clause, a
    prefix label, further patterns or a `where` clause on an arm. Arta Lean's book reader accepts
    all four propositional rows (and disjunction-fact cases, `We consider the cases of h`), with
    suffix naming clauses (`, and call this h`) on explicit `Case` headings (not on `In each case,`,
    which takes a shared body), while refusing prefix labels (`Case (h) …` and `where (h) …`)
    everywhere and refusing further patterns and `where` clauses on propositional arms. Beyond
    propositions, the book reader separates three further case forms:
    constructor cases on data expressions (`We consider the cases of e`, whose arms accept `where`
    for a non-variable expression's branch equation), computation cases (`We consider how f x was
    computed`, the only form accepting multiple patterns on an arm, as well as `where` conditions),
    and inversion (`We consider how h was derived`, whose arms accept `where` for the rule's
    premises; induction arms may also use `where` for constructor hypothesis fields). The book
    reader refuses a reason such as `By h` before the sentence, and in cases of propositions a
    `Case` out of the cases' order; the manuscript reader accepts both. In cases of data and in an
    induction the book reader accepts the arms in any order. The book reader refuses a comma before
    `using`, and accepts a heading that equals its case only by conversion, such as `Case n + 1 ≤ 3`
    for n < 3. In the first row it reduces each `if ψ₁` in an arm's goal and facts, and refuses an
    arm whose goal this closes or whose supposition an earlier fact refutes. A text without that arm
    passes. In the second row it reduces none, also where j is Classical.em ψ₁. In cases of data, of
    a derivation and of a computation, and in an induction, the book reader also accepts a text
    without an arm for a rule that the values or a fact such as n ≠ 0 rule out, and refuses that
    arm. It reads a case's constructor by its last name alone, so in an induction on n ∈ ℕ
    `Case Banana.succ k` is the case of a successor. After `Case a ≠ b` the fact is `¬ a = b`, which
    ‹a ≠ b› finds too. It also accepts `using E` after `We consider the cases of n`, and the cases
    of a fact p ∧ q. In the third row it gives the hidden fact k the name h. So in every arm but the
    first a justification can use an h that no sentence names, while `By h` is refused there, and an
    h of the text is out of reach. The manuscript reader accepts a heading that equals its case when
    only reducible definitions are unfolded, such as `Case ¬ a = b` for a ≠ b or `Case 3 > n` for
    n < 3. Both readers accept a comma before the `and` of the second row, but a pair so written
    owes its reason.

[^induction]: Known nonconformance: for one target of type ℕ by Nat.recAux or Nat.rec, Arta Lean's
    manuscript reader requires the numeric headings `Case 0` and `Case x + 1`, and names the
    hypothesis ih rather than ihx; Arta Lean's book reader accepts constructor headings (`Case zero`,
    `Case succ k`) as well as numeric patterns (`Case 0`, `Case k + 1`), names the hypothesis
    after the field (ihk), and also accepts ih in justifications for a case's sole structural
    hypothesis. Both readers read `the induction hypothesis` only in a citation; hide an
    enclosing induction's ih in every arm of an inner one, and its ihy in an arm with a field y;
    refuse ih, and ihx for a variable x in scope, as a name the text chooses; let an arm bind anew
    a target's name that the arm does not reuse; and accept a for-list giving its variables' types,
    collections or properties, which the context must witness and this Definition leaves undefined.
    The book reader refuses these names in a sentence's reason, as in `By ihn`, and asks for
    `the induction hypothesis`. It does not count the index of an indexed type as a target: it
    accepts an induction on v : Vec n that does not name n, and refuses one on n and v. It also
    accepts an induction on a fact h that is a derivation of an inductive relation, and
    `for every h` for a fact h. And where `this` repeats a named fact about a target, the induction
    hypothesis takes only the named one.

[^strong]: Known nonconformance: both readers of Arta Lean use ASCII apostrophes for the further
    names, n', m' and k', rather than the Unicode prime of
    [Chapter 2, §2.2](2-concrete-syntax.md#22-tokens). In strong induction on e the book reader's
    equation is e = m, not m = e, in hm and in the hypothesis. It refuses `By hm` and `By ih`. After
    `Let c = e` it takes c for the variable. It also refuses strong induction on n when a local
    definition such as `Let c = n + 1` depends on n. In strong induction on a + b it keeps a fixed,
    as this rule does, unless the sentence ends `, for every a`. The manuscript reader does as this
    rule says.

[^no-hypothesis]: Known nonconformance: Arta Lean's book reader accepts an induction by a principle
    that declares no hypothesis, such as one on a `Bool` or an `Option`, or one `using Nat.casesOn`.
    The manuscript reader refuses it.

[^split-parts]: Known nonconformance: in a multi-part `Proof of (ℓᵢ)` split, Arta Lean's manuscript
    reader binds each earlier part under its label `(ℓᵢ)` so later parts can cite it by label,
    but its reading observer serializes those names with `Name.toString`, adding Lean guillemets
    (emitting `«(a)»` and `«(b)»` for part names and `«(a)»` for the earlier part's binder instead
    of `(a)` and `(b)`). Arta Lean's book reader emits unescaped part names `(a)` and `(b)` for
    the part children, but for `Proof of (ℓᵢ)` blocks (`Rule.parts` via `aimAtExpression`) it
    introduces each earlier part's fact into the remaining goal under `this` rather than its label
    (unlike inline parts, such as inline `(a)`, which binds `part_a`), so its reading observer
    suppresses the earlier part's binder name to `null`. Because no `part_a` binder exists, native
    label lookup `By (a)` in a later `Proof of (b)` block falls through in the book reader
    (`itemFact`): it first tries projecting part (a) from the latest in-scope fact stating the
    whole list's conjunction (`fromWholeList?`, preferring a named fact over `this`), and only then
    searches in-scope facts and their reducible conjuncts in context order, earliest first, up to
    definitional equality (`factFor?`). That fallback resolves to part (a)'s `this` only when no
    in-scope fact states the whole list and no earlier fact or conjunct matches part (a)'s
    formula; otherwise it can select a whole-list projection or an earlier matching fact or
    conjunct instead of part (a)'s proof. Settled in Round 7 of the Arta Lean in-sync plan
    (Chapter 6, §§6.8–6.13). In the proof of (a), before that of (b), the book reader accepts
    `By (b)` when some fact states what (b) does; otherwise it ends with an internal error and no
    verdict.

[^parts]: Known nonconformance: Arta Lean's manuscript reader accepts only the first, second, fourth
    (matching an Iff goal by weak-head normal form) and fifth rows, refusing inline part labels
    (third row) and the frames `We need to show`, `To prove that` and `To do this` (sixth through
    eighth rows). Arta Lean's book reader accepts all eight rows, matching the fourth row's Iff
    goal by reducible unfolding rather than full weak-head normal form. Both readers also accept
    headings left undefined here: equivalent conditions, as in `Proof of (a) implies (b)` and
    `Proof that (a) implies (b)`, the parts of a registered introduction rule, such as `Proof of
    existence` and `Proof of uniqueness` for ∃! or parts under ∀, a structure's fields (such as
    `Proof of (mul assoc)`), and a part named by its formula or as `… is well defined`. The book
    reader also accepts labels for a conjunction that the statement does not label,
    `Proof of the base case`, `To prove that q` where q is only a part of the goal or a claim used
    later, and `To complete the proof that p`. It also accepts `Proof of the inductive step`. In a
    proof divided by labels it reads a label that the statement does not have by its place in the
    alphabet, so under parts (i) and (ii) `(a)` proves (i). It accepts a label where the statement
    has no parts, and a later part without its label. In a proof that conditions are equivalent it
    counts every implication that a fact in scope states: a text may leave that implication out, and
    is refused if it states one after the conditions are connected.

[^undefined-forms]: Known nonconformance: Arta Lean's manuscript reader refuses all of these forms,
    as this section requires, but for `Similarly, suppose p` and `Similarly, let x ∈ τ`. Both
    readers refuse naming an intermediate link of a chain; Arta Lean's book reader further diverges
    from [Chapter 6, §6.4](#64-chains) and the manuscript reader (which accept a naming clause on
    either the first or the last link) by refusing first-link naming as well and allowing placement
    only on the last link. Arta Lean's book reader accepts the remaining forms above: `Taking`,
    `Replacing` and `Substituting`; `Now suppose` as a subsequent case; `By definition`; trailing
    `, since ψ` on a claim or chain link; inline consequences such as `, so ψ` and
    `, which implies that ψ`; `Similarly`, and `Without loss of generality` whenever Mathlib's
    `wlog` tactic is in scope (a book refuses direct `import Mathlib.Tactic.WLOG`, so inside a book
    `wlog` must enter transitively through an allowed import such as a chunk, another book, or a
    transcribed library); untyped `Choose` ([Chapter 6, §6.11](#611-existentials)); a link's range;
    a claim's `, taking x = t`; operations on inequalities by a phrase declared with `@[operation]`;
    other binder predicates in `Let`; local `Define` by a formula or a property; simultaneous
    induction and `We consider how f x was computed`; and frames such as `It remains to show`.
