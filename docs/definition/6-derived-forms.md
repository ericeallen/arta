# 6 Derived forms

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. The translations below are written by hand. The private metatheory at this edition's
pin, 59b079d45, has no surface syntax from which to print them. Each was checked against
Arta Lean's text reader at private commit 31dd5d414, and the footnotes record where that
reader differs.*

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
the earlier applies, and a text with a sentence that no row matches is refused. A lead (Appendix
B), which asserts nothing, may begin any sentence, also where a row does not write L; a reason
stands only where a row writes one.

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
under names fresh for Γ (Chapter 3, Fresh names), but a text reuses names, as in `Case n + 1`
after `We use induction on n`. Here those names are hidden, and σ exchanges each with the name the
text gives its entry, if any: for a field or hypothesis the name [Chapter 6, §6.12](#612-cases-and-induction) gives it, and for a copy
that of the entry copied. σ renames every local name: in an entry's name, type, value and
equation mark; in host terms, supplied inputs included; and in a core proof's binders, labels,
reasons, heads, and the targets and for-lists of Cases. For the arm's context Γ′ and goal G′, the
arm's block translates to p′ in σ(Γ′) at σ(G′), and σ(Γ′) ⊢ p′ ⇐ σ(G′) ⇝ e′ must hold, which
reads each written input by Rd-written, in its own context and mode and at its expected type. The
arm's proof is σ(p′), in which a written input that this derivation reads as e becomes ⌈σ(e)⌉. An
entry whose name the arm reuses is out of reach by that name there, though `this` and ‹φ› may
still reach it. The names an arm gives must be distinct.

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

A justification follows `:=`.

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
   one, and the fifth when it contains none. In the third, f is a fact, or a result r, which the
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
   constant adds data cᵢ, and one that names a local definition adds definition cᵢ.[^citations]
3. Except in the fourth row, L and W are not both empty unless φ begins with a word formula (For
   all, There exists, If, The desired result). A sentence `There exists x such that ψ := j` with
   no ending is a choice ([Chapter 6, §6.11](#611-existentials)), not a claim.
4. φ is one formula, not a chain ([Chapter 6, §6.4](#64-chains)), and the sentence has no ending ([Chapter 6, §6.5](#65-endings)) other than `, and
   call this h`, which the second and third rows do not admit. In the fourth row `that` is
   optional, and neither a reason nor `, using` is written.[^claimforms]
5. h is the name given by `, and call this h`, or else a fresh hidden name.[^names] The naming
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
`Remark:`.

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
   closer of Appendix D, and h₁, …, hₙ are hidden.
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
| L W φ, a contradiction := j | have^arg R h : φ by j · show (plain; h; ) ⌈G⌉ by j′ |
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
   claim state the goal as a reader unfolds it. `, completing the proof` and the last row require
   the sentence to end the whole proof, and `, completing the proof of (ℓ)` the proof of part
   (ℓ).[^completing]
3. k is the fact `this` names, and k₁, …, kₘ the facts c₁, …, cₘ refer to; c₁, …, cₘ refer to
   facts before the sentence. f is h in the third and fourth rows and k in the fifth and sixth. A
   formula *negates* P when its weak-head normal form is Π y : P′ · False with P′ ≡ P.
4. j′ is ⌈absurd e₁ e₂⌉, where e₂'s formula negates e₁'s. With no partner, one of the two is f
   and the other a fact of Γ, either possibly projected onto a conjunct, the facts tried from the
   latest, f included; with no pair, j′ is the inspection closer evident[⌈f⌉, ⌈k̄⌉] (Appendix D)
   for some facts k̄ of Γ. With one partner the pair is f and k₁, either possibly projected. With
   several, e₂ is one of f, k₁, …, kₘ and e₁ conjoins the others in written order, nested to the
   right, so that every cited fact is used. A sentence that names a partner and gives no pair is
   refused.[^negation]
5. In the seventh row c₁, …, cₘ add to R as a `By` list does, and j is ⌈k⌉ when the sentence
   writes none.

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
| Let B be such that φ  s̄ | ⟦Let B  Suppose φ  s̄⟧ |

**Side conditions.**

1. In the first row n ≥ 1 and in the second n ≥ 2, and the names of a sentence are distinct.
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
   [Chapter 6, §6.10](#610-suppositions).[^suchthat]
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
5. After `Now` or `Similarly`, neither the third row nor the last applies.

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
   z ∈ S′ y. P y z is φ's reading with z for x y. eachChoice is the result
   (∀ y, ∃ z, Q y z) → ∃ f, ∀ y, Q y (f y), z's type depending on y. The sentence takes no naming
   clause, so h is hidden.
5. Take's rows apply when whnf(G) = Exists A (λ y : A₁ · F). In the sixth row x names the witness
   for the reader and is not checked, since host terms record no bound names (Chapter 3); in the
   last n ≥ 2.[^take]

## 6.12 Cases and induction

Cases on propositions apply Or.elim, and an induction applies its variable's principle.

| Surface form | Core equivalent |
|---|---|
| L W We consider the cases of φ  Case ψ₁ {p̄₁}  Case ψ₂ {p̄₂} | cases [] for [] via Or.elim [ψ₁, ψ₂] (reason R, side ⌈Classical.em F⌉) {inl [k₁] · keep k₁ as h₁ · ⟦p̄₁⟧, inr [k₂] · keep k₂ as h₂ · ⟦p̄₂⟧} |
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
2. In the first row F is φ's reading, and the headings are φ and its negation, ¬φ, or a ≠ b when
   φ is a = b, in either order; ψ₁ is the heading for φ.
3. In the second and third rows j proves the side premise ψ₁ ∨ ⋯ ∨ ψₙ with the reason R, and each
   arm's heading is one of the ψᵢ. In the third row n ≥ 3, and Ψᵢ is ψᵢ's reading.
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
   entry of Γ bears, or else a hidden name; hm is h followed by m when the text writes `m =`, and
   hidden otherwise; and v̄ is the latest variable e′ mentions that is not a definition, a proof or
   an instance, if there is one, followed by the variables of ȳ not already listed, `, for every
   v̄` being omitted when v̄ is empty.[^strong]
7. Each induction relies on a premise of Cases (Figure 5.7). When Cases has targets,
   some arm's term uses a hypothesis that E declares. Arta Lean's private specification at
   commit 31dd5d414 describes this requirement under "Dependence." So an induction whose
   hypotheses no case uses is refused, and so is one by a principle that declares none.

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
   one as (ℓᵢ). A heading such as `Proof of (a) and (b)` proves its parts' conjunction as one part,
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

Some forms of the earlier Lean implementation have no translation here, and Arta Lean
refuses them too: naming an intermediate link, and a link's range or `since ψ`; a claim's `, so ψ`
or `, taking x = t`; `By definition`; operations on
inequalities, `Taking` and `Replacing`; other binder predicates in `Let`; `Define` by a property;
an untyped `Choose`; simultaneous induction and `We consider how f x was computed`; `Now suppose`
as a new case; `Without loss of generality` and `Similarly`; and the other frames, such as `It
remains to show`. Appendix E records those planned for coming releases.

[^formula]: Known nonconformance: Arta Lean's manuscript reader resolves ‹φ› structurally without
    unfolding, as this rule requires. Arta Lean's book reader through v0.4.1 hands ‹φ› to Lean's
    `assumption`, which compares facts up to unfolding, newest first. It can choose a newer fact
    than the one written, or run out of time before it reaches that fact.

[^equation]: Known nonconformance: Arta Lean resolves `the equation above` only as an
    operation's operand ([Chapter 6, §6.7](#67-operations)), where it finds an equation by unfolding only definitions that are
    neither projections nor instances and have no notation of their own: it passes over a fact
    such as a ≡ b [ZMOD n] to an earlier equation, and refuses that fact cited by name.

[^simp]: Known nonconformance: Arta Lean refuses `simp only` without a bracketed list, and
    reads a closer's name as a term when a local entry bears it.

[^app]: Known nonconformance: Arta Lean reads an application or tuple that contains a closer
    call as a written term, so the closer is not run.

[^citations]: Known nonconformance: Arta Lean records a cited data constant or local
    definition as a result, and accepts it when its name or one of its equations occurs in the
    term, confirming that the constant is data only when an equation occurs. The core requires use
    by credit (Credit.DefinitionMet), so Arta Lean accepts a citation the term mentions but
    does not use.

[^claimforms]: Known nonconformance: Arta Lean accepts a reason before `We claim`, which it
    checks against the block's proof, and refuses `Remark:` before a claim that begins with If.

[^names]: Known nonconformance: Arta Lean refuses a name given by `, and call this h`, here
    and in [Chapter 6, §6.4](#64-chains), [Chapter 6, §6.10](#610-suppositions),
    [Chapter 6, §6.11](#611-existentials) and [Chapter 6, §6.13](#613-parts-and-frames), unless a
    later sentence cites it in a reason, a contradiction's partners, an operation's operand or
    the `using` of `For each`; use in a
    justification or through `this` does not count.

[^symmetry]: Known nonconformance: Arta Lean applies this row only to a single claim whose
    equation is the goal's text with its sides exchanged, up to parentheses and the names that ∃
    binds or ∀ binds without a type. It takes that text from a statement, after a word-form For
    all, a part, `We claim that`, `It suffices to show` or an equivalence's supposition, and keeps
    it unchanged past other sentences, a `Let` or `Suppose` included; after `Take`, and in an
    induction's arm until a chain prints the goal, it has none.

[^closing]: Known nonconformance: Arta Lean compares every last claim with the goal by the
    host's conversion, as it does one that ends `, as desired`, so it accepts a claim that states
    the goal only after unfolding, such as `By h, b ≤ a := h` for the goal `reverseOrder a b`.

[^completing]: Known nonconformance: in a proof with parts Arta Lean refuses `, completing the
    proof` and `This completes the proof`, and `, completing the proof of (ℓ)` in a
    part whose heading names several. It accepts a reason before `This completes the proof`,
    checked against the fact `this` names.

[^negation]: Known nonconformance: Arta Lean unfolds only reducible definitions when it looks
    for a negation or a conjunction, so where more unfolding exposes one it falls back to
    inspection, or refuses if a partner is named. In the fourth row it resolves the partners after
    the claim, so `this` names the claim itself, and it refuses `this` and `the equation above` as
    partners.

[^reasons]: Known nonconformance: Arta Lean refuses every form in this table, `Because` and
    `Since` as outside its release, the others as unsupported.

[^operations]: Known nonconformance: Arta Lean accepts only `Adding t to both sides` of an
    equation.

[^carrier]: Known nonconformance: in the third and fifth rows Arta Lean reads S at an expected
    sort, so the reader inserts any coercion. The core Let reads its domain with no expected
    type, which cannot express that request; the third row reads S as written, and the fifth
    supplies ↥S.

[^groups]: Known nonconformance: Arta Lean refuses a proof `Let` of several groups, such as
    `Let m ∈ ℕ and v : Fin m → V`.

[^suchthat]: Known nonconformance: Arta Lean refuses `Let B be such that φ`.

[^baseline]: Known nonconformance: after `Let x : τ` or `Let x`, but not `Let x ∈ S`,
    Arta Lean lets no earlier fact meet a later consequence word, which hence (Language.met)
    allows.

[^typed]: Known nonconformance: Arta Lean also requires the type it infers for d to be T as a
    term, refusing a definiens whose type is T only up to conversion.

[^choose]: Known nonconformance: Arta Lean refuses the fourth row, and `choose`
    in lower case after a lead or a reason, as in `By h, choose x : τ such that φ := j`. In the
    fifth it requires c to name one fact, takes d's claim to be k₀'s formula rather than the
    sentence's, and refuses a domain written for y.

[^take]: Known nonconformance: Arta Lean requires the x of `Take x = t` to be the name the
    goal binds, and refuses the last row.

[^cases]: Known nonconformance: Arta Lean accepts only the first two rows, with exactly two
    arms, and refuses a naming clause, a label, further patterns or a `where` clause on an arm.

[^induction]: Known nonconformance: for one target of type ℕ by Nat.recAux or Nat.rec
    Arta Lean requires the headings `Case 0` and `Case x + 1`, and names the hypothesis ih, not
    ihx. It reads `the induction hypothesis` only in a citation; hides an enclosing induction's ih
    in every arm of an inner one, and its ihy in an arm with a field y; refuses ih, and ihx for a
    variable x in scope, as a name the text chooses; lets an arm bind anew a target's name that
    the arm does not reuse; and accepts a for-list giving its variables' types, collections or
    properties, which the context must witness and this Definition leaves undefined.

[^strong]: Known nonconformance: Arta Lean's further names are n', m' and k', with an ASCII
    apostrophe.

[^parts]: Known nonconformance: Arta Lean accepts only the first, second, fourth and fifth
    rows, the fourth only when the text writes the goal as a ↔ b and the suppositions repeat its
    sides, up to parentheses and bound names. It also accepts headings left undefined here:
    equivalent conditions, as in `Proof of (a) implies (b)`, the parts of a registered
    introduction rule, such as ∃! or parts under ∀, a structure's fields, and a part named by its
    formula or as `… is well defined`.
