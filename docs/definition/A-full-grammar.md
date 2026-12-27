# Appendix A Full grammar

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. This appendix is not yet mechanized and is written by hand. Its grammar collects the
forms that Chapters 2, 6 and 7 define, and Chapter 6's side conditions decide which form a position
admits. The reserved words, symbols and delimiters were checked against the engine's lexicon at
private commit e739a5fbb, and the stop phrases against Arta Lean at private commit
31dd5d414. The footnotes record nearly all the differences found so far.*

This appendix gives the concrete syntax of every sentence form
([Appendix A, §A.2](#a2-chapters-and-statements) to [Appendix A, §A.4](#a4-citations-and-justifications)),
the phrases at which a formula ends ([Appendix A, §A.5](#a5-stop-phrases)), the reserved words
([Appendix A, §A.6](#a6-reserved-words)), and the symbols and delimiters
([Appendix A, §A.7](#a7-symbols-and-delimiters)). It defines no meaning: Chapter 6 translates each
form, and Chapter 7 reads the items around them.

## A.1 Conventions

The notation is that of [Chapter 2, §2.5](2-concrete-syntax.md#25-the-core-sentences). Words and symbols stand for themselves, square brackets enclose
an optional part, `|` separates alternatives, {p̄} is the block beneath a sentence, and two spaces
separate the sentences of one block. The metavariables are those of Chapters 3 and 6: x, y and h are
names, φ and ψ formulas, τ a type, S a collection, a and t terms, c a citation, j a justification, κ
a closer, ℓ a label, n a number and ρ a relation.

**Lists.** A list X₁, …, Xₙ of citations or of formulas is written as prose writes one: X alone, X
and Y, or X₁, …, Xₙ₋₁[,] and Xₙ, with `and` before the last of two or more items. Chapter 6 writes
such a list as c₁, …, cₙ or as c₁ and … and cₙ, and both stand for this form. The `and` is required,
so that the comma after `By c₁, …, cₙ,` is never read as joining another item. The names of a binder
and the terms of Take are separated by commas alone, the targets of an induction by commas or `and`,
and binder groups by `and`.

**Capitals.** A form's first word is capitalized when it begins the sentence. After a lead, a reason
or a comma it is written in lower case: `Then there exists x such that φ`, `Hence choose x : τ such
that φ`.[^capitals]

## A.2 Chapters and statements

The items of a chapter are those of [Chapter 7, §7.1](7-books-and-modules.md#71-books-chapters-and-items), whose grammar is complete. A heading's statement is

```text
statement   ::=  pre₁  …  preₖ  conclusion
pre         ::=  Let groups  |  Suppose φ [, and call this h]
groups      ::=  group₁ and … and groupₘ [[be] such that φ]
group       ::=  x₁, …, xₙ : τ  |  x₁, …, xₙ ∈ S  |  x be N
conclusion  ::=  Then φ  |  φ  |  Then the following hold: (ℓ₁) φ₁; …; (ℓₘ) φₘ
standing    ::=  Throughout, let groups  |  Throughout, suppose φ
```

in which N is a noun of Appendix B, the conclusion φ without Then begins with a word formula (For
all, There exists, If), and `standing` is the sentence of a `Throughout` item.

## A.3 Sentences

A proof is a block of sentences. A sentence is one of the forms below, grouped by the section of
Chapter 6 that translates it. L, W, U, N and E abbreviate the parts that many forms share:

```text
L  ::=  [lead]                     a lead of Appendix B, such as Then, Note that or We have
W  ::=  [consequence] [By c₁, …, cₙ,]
                                   a consequence word of Appendix B, such as Hence, Thus or So
U  ::=  [[,] using c₁, …, cₙ]
N  ::=  [, and call this h]
E  ::=  , as desired  |  , as required  |  , as claimed  |  , completing the proof [of (ℓ)]
     |  , a contradiction  |  , which contradicts c₁, …, cₘ  |  , contradicting c₁, …, cₘ
```

`, as required` and `, as claimed` mean `, as desired`, and `, contradicting` means `, which
contradicts` ([Chapter 6, §6.5](6-derived-forms.md#65-endings)).[^endings]

**Claims ([Chapter 6, §6.3](6-derived-forms.md#63-claims)) and chains ([Chapter 6, §6.4](6-derived-forms.md#64-chains)).**

```text
s  ::=  L W φ N U := j
     |  L We claim [that] φ N {p̄}
     |  Remark: L W φ N U := j
     |  [Remark:] L W a₀ ρ₁ a₁ N U := j₁ ↵ ρ₂ a₂ U := j₂ ↵ … ↵ ρₙ aₙ [E | N] U := jₙ
```

↵ is a line break before a link: the link's line begins with its relation ([Chapter 2, §2.4](2-concrete-syntax.md#24-layout)). A chain is
named at most once, on its first link or its last ([Chapter 6, §6.4](6-derived-forms.md#64-chains)).

**Endings ([Chapter 6, §6.5](6-derived-forms.md#65-endings)).**

```text
s  ::=  L W φ E U := j
     |  This is a contradiction
     |  This contradicts c₁, …, cₘ
     |  L W The desired result follows [from c₁, …, cₘ] [:= j]
     |  This completes the proof
```

**Reasons ([Chapter 6, §6.6](6-derived-forms.md#66-reasons)).**

```text
s  ::=  L W subject verb that φ := j
     |  L because ψ, W φ := j            (since for because)
     |  L W Recall [that] φ := j         (We know that for Recall [that])
     |  L W That is, φ := j
     |  L W Clearly φ := j
subject  ::=  c₁, …, cₙ  |  This  |  The equation above  |  The induction hypothesis
verb     ::=  imply  |  implies  |  show  |  shows  |  give  |  gives  |  mean  |  means
```

A subject that begins a sentence is This, The equation above or The induction hypothesis, since a
sentence begins with a word.

**Operations ([Chapter 6, §6.7](6-derived-forms.md#67-operations)).**

```text
s    ::=  Ω, we get φ := j  |  Ω gives φ := j
Ω    ::=  Applying g to both sides of c  |  Adding t to both sides of c
       |  Subtracting t from both sides of c  |  Dividing both sides of c by t
       |  Multiplying both sides of c by t [on the right]
```

`, we get` may be `, we have`, `, we obtain`, `, we find that`, `, we see that` or `, getting`, and
`gives` may be `produces`, `yields` or `shows that`. c may be `this equation` or `the last
equation`, which mean `the equation above`.

**Binders ([Chapter 6, §6.8](6-derived-forms.md#68-binders)), definitions ([Chapter 6, §6.9](6-derived-forms.md#69-definitions)) and suppositions ([Chapter 6, §6.10](6-derived-forms.md#610-suppositions)).**

```text
s       ::=  Let x  |  Let pgroup₁ and … and pgroupₘ [[be] such that φ]
          |  Let x = t  |  Let x : τ = t          (Define for Let)
          |  Suppose φ₁ N₁, …, φₙ Nₙ
          |  Suppose for a contradiction [,] [that] φ N
          |  Suppose not
pgroup  ::=  x₁, …, xₙ : τ  |  x₁, …, xₙ ∈ S
```

`Assume` may replace `Suppose`, and `that` may follow either.

**Existentials ([Chapter 6, §6.11](6-derived-forms.md#611-existentials)).**

```text
s  ::=  L W Choose x : τ such that φ N U := j
     |  L W Choose x ∈ S such that φ N U := j
     |  L W Choose x₁, x₂, …, xₙ D such that φ N U := j
     |  For each y, choose x y D such that φ, using c := j
     |  Take x = t  |  Take t₁, …, tₙ
D  ::=  : τ  |  ∈ S
```

`There exists`, `There exist` and `There is` may replace `Choose`.

**Cases and induction ([Chapter 6, §6.12](6-derived-forms.md#612-cases-and-induction)).**

```text
s  ::=  L W We consider the cases ψ₁ and ψ₂  Case ψ₁ N {p̄₁}  Case ψ₂ N {p̄₂}
     |  L W We consider the cases ψ₁, …, ψₙ U := j  Case ψ₁ N {p̄₁}  …  Case ψₙ N {p̄ₙ}
     |  Q  In each case, {p̄}
     |  Q  Case ψ₁ N {p̄₁}  …  Case ψₖ N {p̄ₖ}  In each remaining case, {p̄}
     |  We use induction on x₁, …, xₖ [using E] [, for every y₁, …, yₙ]
            Case π₁ {p̄₁}  …  Case πᵣ {p̄ᵣ}
     |  We use strong induction on [m =] e [, for every y₁, …, yₙ]  s̄
     |  We use [strong] induction on the size [m] of e [, for every y₁, …, yₙ]  s̄
```

In the first form ψ₂ is the negation of ψ₁, which is why it gives no reason. Q is the first
sentence of one of the first two forms, without its arms, and ψ₁, …, ψₖ are some of its cases. E
names an induction principle, m is a variable, and s̄ is the rest of the block.

**Parts and frames ([Chapter 6, §6.13](6-derived-forms.md#613-parts-and-frames)).**

```text
proof  ::=  Proof {body}  |  Proof of (ℓ₁) {p̄₁}  …  Proof of (ℓₙ) {p̄ₙ}
body   ::=  p̄  |  (ℓ₁) p̄₁  …  (ℓₙ) p̄ₙ
s      ::=  First suppose φ₁ N {p̄₁}  Conversely, suppose φ₂ N {p̄₂}
         |  L W It suffices to show [that] φ U := j
         |  We need to show [that] φ
         |  To prove that φ, s
         |  To do this, s
```

The two forms of `proof` are items of a chapter ([Chapter 7, §7.1](7-books-and-modules.md#71-books-chapters-and-items)), and only the block of a single
`Proof` may be divided by labels. `It suffices to prove` is `It suffices to show`; `To show`, `To
check` and `To verify` are `To prove`; `To complete the proof` and `To get started` are `To do
this`; and a part's label may be written `To prove (ℓ),`. A heading `Proof of (ℓ₁) and (ℓ₂)` names
a group of parts.

## A.4 Citations and justifications

```text
c  ::=  x  |  n  |  (ℓ)  |  ‹φ›  |  this  |  the equation above  |  the induction hypothesis
j  ::=  κ  |  κ[t₁, …, tₙ]  |  f a₁ … aₙ  |  ⟨j₁, …, jₙ⟩  |  t
a  ::=  κ  |  κ[t₁, …, tₙ]  |  _  |  t
```

A number n is a heading's number ([Chapter 7, §7.3](7-books-and-modules.md#73-numbers-and-citations)). In a justification the brackets of κ[t₁, …, tₙ] are
written, and a justification begins after `:=`, on the sentence's line or on a later line indented
beneath it ([Chapter 2, §2.4](2-concrete-syntax.md#24-layout)).

## A.5 Stop phrases

A formula ends at the end of its sentence, before `:=`, before a line that begins a link, and before
a stop phrase outside brackets. Each stop phrase ends the formula of one place in a form:

| Place | The formula ends before |
|---|---|
| a claim or a link of a chain | `, and call this`, `, and call it`, `, using`, `using`, and each ending E of [Appendix A, §A.3](#a3-sentences) |
| a binder group of Let, Choose or a statement, or a supposition | `and`, `such that`, `be such that`, `, and call this` |
| the subject of a reason | `imply`, `implies`, `show`, `shows`, `give`, `gives`, `mean`, `means` |
| `because ψ,` and `To prove that φ,` | the comma |
| the term or the fact of an operation | `to both sides`, `from both sides`, `by`, `on the`, the comma before `we get` and its variants, `gives` and its variants |
| the cases of `We consider the cases` | `,`, `and`, `using`, `:=` |
| the target of an induction | `using`, `, for every` |
| `The desired result follows from` | the end of the citation list |

A comma clause also ends a formula in any place: `, and`, `, so`, `, thus`, `, hence`, `, showing`,
`, which`, `, taking`, `, since`, `, then`, `, where`, `, for`, `, as desired`, `, a contradiction`,
`, contradicting`, `, completing the proof` and `, proving that`. Some of these begin forms that
Chapter 6 does not define ([Chapter 6, §6.14](6-derived-forms.md#614-forms-not-defined-here)), and a sentence that uses one is refused.

## A.6 Reserved words

A *reserved word* may not be a binder, a public name or a proof label; it may appear only as a word
of a form or of a phrase. The check ignores case and applies to a whole word token, so `then`,
`Then` and `THEN` are reserved but `then_x`, `then₁` and `then′` are not, and a public name's parts
are not checked against the list.[^reserved] The reserved words are these 139:

> theorem lemma proposition corollary example exercise conjecture definition proof throughout remark
> case then also furthermore moreover but yet however indeed course conversely now finally first
> similarly likewise hence thus so therefore consequently clearly recall know note particular since
> because see deduce conclude let suppose assume define choose take consider use induction strong
> size cases unfolding substituting adding subtracting applying multiplying dividing replacing
> taking both sides gives yields produces shows shown proving showing completing completes follows
> suffices show need remains prove check verify contradiction contradicts desired result holds hold
> following equivalent simultaneously without loss generality think derived computed remaining is
> are be to of the such that for every all each some there exists exist unique and or not if iff
> else with by using call it this which where from in on at as under we have claim fun

The names of the Greek letters, alpha to omega, are not reserved, but a name that is one is refused
with the letter to write instead ([Chapter 2, §2.2](2-concrete-syntax.md#22-tokens)).

## A.7 Symbols and delimiters

**Fixed symbols.** The reader reads these seventeen symbols in every book, and gives each but * a
fixed meaning:[^meanings]

> √ ¬ → ↔ ∨ ∧ = ≠ ≤ < + - ⋅ / • ^ *

It also reads in every book `+ ⋯ +`, one symbol, which stands for the terms left out of a sum, and
the postfixes ² and ⁻¹.[^ellipsis] A run of the superscripts ⁰¹²³⁴⁵⁶⁷⁸⁹⁻⁺ is one token, and any run but these
two is refused. Every other operator symbol, such as >, ≥ or ⊆, is a *book symbol*: it has a meaning
only where a notation row of Appendix B installs it, and a book symbol is `|_` or a run of
characters from `+ - * / ^ = < > ~ & % ¬ † •` and the blocks U+2190–22FF, U+25A0–25FF, U+27C0–27EF
and U+2A00–2AFF, except ← ↦ ∀ ∃ ∈ ∑ ∏ ⋯ and the angle and white brackets.[^symbols]

**Separators.** `:=`; the comma, colon and semicolon; ← ↦ ∀ ∈ ∑ ∏; ∃ and ∃!; the ellipses … and ⋯;
and `}^{`, which stands between the bounds of a sum or product such as ∑_{i = a}^{b}. The period is
not a separator, and no sentence ends with one ([Chapter 2, §2.3](2-concrete-syntax.md#23-where-a-sentence-begins-and-ends)).

**Delimiters.** Eleven pairs, ( ), [ ], { }, ⟨ ⟩, ⟪ ⟫, ⟦ ⟧, ⌊ ⌋, ⌈ ⌉, 〈 〉, ⟬ ⟭ and ‹ ›; the bars
| and ‖, which stand on both sides of what they enclose; and the openers `![`, closed by `]`, and
`∑_{` and `∏_{`, closed by `}`.

**Refused spellings.** Each of these is refused, and the second column is the spelling to use:

| Refused | Write |
|---|---|
| `<=`, `>=`, `->`, `=>`, `!=` | ≤, ≥, →, ↦, ≠ |
| `\|\|`, `\|->` | ‖, ↦ |
| · (U+00B7), − (U+2212) | ⋅, - |
| `*` between two operands | ⋅ |
| `x'` and `x''`, or `’`, `ʹ`, `"`, `”` and `ʺ` as primes | x′ and x″ |
| x1 | x₁, or x 1 for an application |
| x_1, x_bar, x_hat, x_vec, x_dot, x_prime | x₁, x̄, x̂, x⃗, ẋ, x′ |
| alpha, …, omega; RR, NN and the like | α, …, ω; ℝ, ℕ |
| 𝓁 | ℓ |
| a letter with a combining accent | the precomposed letter |

**Look-alike letters.** A Greek or Cyrillic letter that looks like a Latin one is refused with the
Latin letter, and a variant form of a Greek letter with its usual form:

| Refused | Write |
|---|---|
| Greek Α Β Ε Ζ Η Ι Κ Μ Ν Ο Ρ Τ Χ ο | A B E Z H I K M N O P T X o |
| Cyrillic А В Е К М Н О Р С Т Х а е о р с х у | A B E K M H O P C T X a e o p c x y |
| µ (U+00B5) ϕ ϑ ϵ ϱ ϖ ς | μ φ θ ε ρ π σ |

Also refused, with no replacement to name: `!` outside `![`, more than three primes, such as ⁗, a
backslash, an unknown run of symbols such as `<->`, and the source characters of [Chapter 2, §2.1](2-concrete-syntax.md#21-characters).

[^capitals]: Known nonconformance: neither reader of Arta Lean checks every capital in a proof. A
    sentence may begin with `then` or `hence`, and the book reader accepts `Then Hence b = a`,
    though it refuses a sentence that begins with `choose`, `case` or `define`. Both refuse a
    heading such as `theorem t`, the word `proof`, and a statement's `let` or `then` in lower case,
    though a statement may begin with `the following hold` or with a formula such as `n > 0`.

[^endings]: Known nonconformance: neither reader of Arta Lean accepts `, as required` or
    `, as claimed` (the shared claim-ending grammar accepts only `, as desired`).

[^reserved]: Known nonconformance: neither reader of Arta Lean reserves these 139 words, nor
    enforces the lexicon's identifier-spelling and Greek look-alike rules of
    [Chapter 2, §2.2](2-concrete-syntax.md#22-tokens) and
    [Appendix A, §A.7](#a7-symbols-and-delimiters). As a chosen name both readers refuse only
    `this`, `ih`, ih followed by a variable name in scope, Lean's own keywords, and the words
    that a citation reads as words: the leads and reason words, `and`, `definition`, `assumption`,
    `hypothesis` and `extensionality`. But the manuscript reader accepts `this`, `ih` and
    `assumption` after `Define`. A theorem may bear any of these words but Lean's keywords, as in
    `Theorem this`.

[^meanings]: Known nonconformance: in Arta Lean's book reader these symbols have the meaning that
    Lean gives them at the type it finds, and the page does not always show that type. A quotient of
    numerals in an exponent, before • or in the terms of a sum with ⋯ is taken in ℕ and rounded
    down, so `(2 : ℝ) ^ (1 / 2) = 1` is accepted, and so is `(1 / 2) • x = 0` for a real x. Between
    functions, vectors or pairs a symbol acts value by value: `f⁻¹ 1 = (f 1)⁻¹` is accepted, `x ⋅ y`
    is no scalar product, and `0 - f = 0` is accepted for f : ℕ → ℕ. No row of
    [Appendix B, §B.3](B-vocabulary-and-notation.md#b3-notation-rows) gives these meanings.

[^ellipsis]: This Definition does not say which terms are left out. Where the two ends differ in one
    place, as in `1 ⋅ x + ⋯ + n ⋅ x`, Arta Lean's book reader runs through the whole numbers between
    the two at that place. Where they differ as wholes, it takes the ends themselves as the first
    and the last of consecutive whole numbers, whatever step the page suggests. So `x + ⋯ + n ⋅ x`
    is not `x + 2 ⋅ x + ⋯ + n ⋅ x`: for x = 2 and n = 3 it is `2 + 3 + 4 + 5 + 6`.

[^symbols]: Known nonconformance: Arta Lean refuses ², which nothing in it declares. A book that
    imports only `ArtaReader` cannot use √ or `+ ⋯ +`, which a chunk brings. The book reader reads
    >, ≥, ⊆ and × although no row of Appendix B installs them. The manuscript reader has a fixed
    list of notations: among the symbols of this section it refuses √, /, ∈, ∏, ⁻¹, `+ ⋯ +`, |x| and
    { }.
