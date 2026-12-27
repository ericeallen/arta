# Appendix B Vocabulary and notation

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. Table. The phrases of [Appendix B, §B.1](#b1-claim-words) come from the word table, `Arta.claimWords`, as printed in
Arta Lean's private specification at commit 31dd5d414. They are unchanged in the engine at
e739a5fbb. Chapter 6 gives what each group asserts. [Appendix B, §B.2](#b2-relation-table) is not yet mechanized and is written by
hand. The rows of [Appendix B, §B.3](#b3-notation-rows) are transcribed by hand from the almanac's chunks, unchanged over the same
commits.*

A sentence may begin with a lead or a reason word, and [Appendix B, §B.1](#b1-claim-words) lists them with what each asserts. A
chain composes the relations of its links by the table of [Appendix B, §B.2](#b2-relation-table). And the reader of Chapter 4 reads a
book's formulas with the notation rows of the chunks it imports, which [Appendix B, §B.3](#b3-notation-rows) lists.

## B.1 Claim words

Each phrase belongs to one group, and the group decides what the phrase asserts. A bracketed word is
optional, any phrase may be followed by a comma, and a phrase's first word is written in lower case
after another word (Appendix A).

| Group | Phrases | What a phrase of the group asserts |
|---|---|---|
| lead | Note [that], Also, Furthermore, Moreover, Then, But, But then, Yet, However, Indeed, Of course, Conversely, We have, Now, Finally | nothing: L of [Chapter 6, §6.3](6-derived-forms.md#63-claims), whose reason is plain |
| consequence | Hence, Thus, So, Therefore, Consequently, It follows that, We see that, We deduce that, We conclude that, In particular | the reason hence of [Chapter 6, §6.3](6-derived-forms.md#63-claims): the justification's term uses some local fact (Language.met, Appendix D) |
| clearly | Clearly | the claim closes by inspection from facts of the context ([Chapter 6, §6.6](6-derived-forms.md#66-reasons), fifth row) |
| recall | Recall [that], We know that | the claim is a fact of the context, up to conversion, or the sentence cites a result ([Chapter 6, §6.6](6-derived-forms.md#66-reasons), third row) |
| restatement | That is | the claim restates the fact that `this` names, with definitions unfolded ([Chapter 6, §6.6](6-derived-forms.md#66-reasons), fourth row) |

The word table has four more groups, which no phrase makes. Citations make three of them, `this` for
the latest fact, `the equation above` for the latest equation and `the induction hypothesis` for the
hypothesis of an induction's arm ([Chapter 6, §6.1](6-derived-forms.md#61-conventions)); the fourth, `By definition`, is a form this edition does not
define ([Chapter 6, §6.14](6-derived-forms.md#614-forms-not-defined-here)). Similarly and Likewise are reserved words but not leads.[^consequence]

## B.2 Relation table

A chain a₀ ρ₁ a₁ ↵ ρ₂ a₂ ↵ … ↵ ρₙ aₙ proves a₀ ρ aₙ, where ρ composes ρ₁, …, ρₙ from the left by
this table ([Chapter 6, §6.4](6-derived-forms.md#64-chains)). The relations ≥ and > compose as ≤ and < with their sides exchanged.

| First relation | Next relation | Composed relation |
|---|---|---|
| = | any relation ρ | ρ |
| any relation ρ | = | ρ |
| ↔ | ↔ | ↔ |
| ≤ | ≤ | ≤ |
| ≤ | < | < |
| < | ≤ | < |
| < | < | < |
| ⊆ | ⊆ | ⊆ |
| ∣ | ∣ | ∣ |

So = composes with every relation, including ≠ and ∈, and no other pair composes: ≠ with ≠, ≤ with
≥, ∣ with ≤, and ∈ with ⊆ do not. A chain whose relations the table does not compose is refused, and
each composition of the table is one that the pinned host proves.[^trans]

## B.3 Notation rows

A *notation row* pairs a pattern of words and symbols with the host term it stands for, which the
reader interprets as data and never runs (Chapter 4). A chunk declares rows of four kinds: the
operations of a structure, the noun that names the structure, phrases, and symbols. A book reads
with the rows of the chunks it imports, directly or not. The rows for nouns, phrases and the inner
product ⟪u, v⟫ are *scoped*: a book reads them only where it opens the namespace that declares
them ([Chapter 7, §7.1](7-books-and-modules.md#71-books-chapters-and-items)).[^rows]

**Operations.** A structure's definition says how each of its operations is written. These are the
rows of the almanac's structures:

| Structure | Operation | Written |
|---|---|---|
| field F | addition, multiplication | a + b, a * b, for a, b ∈ F |
| | negation, inversion | -a, a⁻¹, for a ∈ F |
| | zero, one | 0, 1 |
| group G | multiplication, inversion, identity | a * b, a⁻¹, 1 |
| additive commutative group A | addition, negation, zero | a + b, -a, 0 |
| ring R | multiplication, one | a * b, 1 |
| algebra A over R | scalar multiplication, scalar embedding | r • a, embed r, for r ∈ R and a ∈ A |
| vector space V over F | addition, negation, zero | u + v, -v, 0 |
| | scalar multiplication | a • v, for a ∈ F and v ∈ V |
| inner product space V over F | inner product | ⟪u, v⟫ ∈ F, for u, v ∈ V |
| normed space V | norm | ‖v‖ ∈ ℝ |
| measurable space X | measurability | measurable_set s, for s : Set X |
| measure space X | measure | mass s ∈ ℝ≥0∞, for s : Set X |
| topological space X | openness | open_set s, for s : Set X |

These definitions write multiplication as the host does, a * b. A formula writes it a ⋅ b, since the
reader refuses * between two operands (Appendix A).

**Nouns.** Each structure is named by a noun, which `Let x be N` and `Throughout, let x be N` use
([Chapter 7, §7.2](7-books-and-modules.md#72-headings-and-statements)): field, group, commutative group, additive commutative group, ring, commutative ring,
ring homomorphism, algebra, algebra homomorphism, vector space, finite dimensional vector space,
linear map, inner product space, normed space, measurable space, measure space and topological
space. A noun takes its article, `a` or `an`, and the parameters that its definition writes with it,
such as `over F` in `Let V be a vector space over F`.[^nouns]

**Phrases.** A phrase definition reads a sentence of words as a proposition, and a parenthesis after
a noun gives its plural. The almanac has forty. A phrase can be used only for the types in the
second column. ℕ contains 0, there as everywhere in Arta.

| Phrase | For | Means |
|---|---|---|
| f has derivative d at x | f : ℝ → ℝ and d, x ∈ ℝ | HasDerivAt f d x |
| f is differentiable at x | f : ℝ → ℝ and x ∈ ℝ | DifferentiableAt ℝ f x |
| f is differentiable | f : ℝ → ℝ | Differentiable ℝ f |
| f is smooth | f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f |
| f is integrable from a to b | f : ℝ → ℝ and a, b ∈ ℝ | IntervalIntegrable f MeasureTheory.volume a b |
| z is real | z ∈ ℂ | z.im = 0 |
| x is a positive real | x ∈ ℝ | 0 < x |
| x is a nonnegative real | x ∈ ℝ | 0 ≤ x |
| x is finite | x ∈ ℝ≥0∞ | x ≠ ⊤ |
| v is linearly independent | v : I → V, V a vector space | LinearIndependent F v |
| S is nonempty | S : Finset X | S.Nonempty |
| K is a subfield of L via f | f : K → L, K and L with the host's Field | Function.Injective f ∧ f 0 = 0 ∧ f 1 = 1 ∧ (∀ a b, f (a + b) = f a + f b) ∧ (∀ a b, f (a ⋅ b) = f a ⋅ f b) |
| M is an ordered submonoid of N via f | f : M → N, M and N with the host's AddCommMonoid, PartialOrder and IsOrderedAddMonoid | Function.Injective f ∧ f 0 = 0 ∧ (∀ a b, f (a + b) = f a + f b) ∧ (∀ a b, f a ≤ f b ↔ a ≤ b) |
| u is orthogonal to v | u, v ∈ V, V an inner product space | (⟪u, v⟫ : F) = 0 |
| v is orthonormal | v : I → V, V an inner product space | Orthonormal F v |
| U is a subspace | U ⊆ V, V a vector space | (0 : V) ∈ U ∧ (∀ u ∈ U, ∀ v ∈ U, u + v ∈ U) ∧ ∀ a : F, ∀ u ∈ U, a • u ∈ U |
| v is a basis (plural bases) | v : I → V, V a vector space | v is linearly independent ∧ Submodule.span F (Set.range v) = ⊤ |
| S is a subalgebra | S ⊆ A, A an algebra | (0 : A) ∈ S ∧ (1 : A) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ (∀ a ∈ S, ∀ b ∈ S, a ⋅ b ∈ S) ∧ ∀ r : R, embed r ∈ S |
| I is an ideal of R | I ⊆ R, R a commutative ring | (0 : R) ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧ (∀ a : R, ∀ b ∈ I, a ⋅ b ∈ I) |
| p is a polynomial function | p : F → F, F with the host's Field | ∃ m : ℕ, ∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val |
| u converges to L | u : ℕ → X and L ∈ X, X with the host's TopologicalSpace | Filter.Tendsto u Filter.atTop (nhds L) |
| f tends to L along l | f : I → X, L ∈ X and l : Filter I, X with the host's TopologicalSpace | Filter.Tendsto f l (nhds L) |
| u tends to infinity | u : ℕ → ℝ | Filter.Tendsto u Filter.atTop Filter.atTop |
| p holds eventually | p : ℕ → Prop | Filter.Eventually p Filter.atTop |
| u has sum s | u : ℕ → ℝ and s ∈ ℝ | HasSum u s |
| u is summable | u : ℕ → ℝ | Summable u |
| s is measurable | s ⊆ X, X a measure space | measurable_set s |
| f is integrable with respect to μ | f : X → ℝ and μ a measure on X, X a measure space | Integrable f μ |
| μ is a probability measure (plural measures) | μ a measure on X, X a measure space | μ Set.univ = 1 |
| a is congruent to b modulo n | a, b, n ∈ ℕ | a = (b : ZMod n) |
| m divides n | m, n ∈ ℕ | m ∣ n |
| x is a root of p | x ∈ R and p : Polynomial R, R a commutative ring | evaluate p x = 0 |
| p is a prime | p ∈ ℕ | Nat.Prime p |
| x is nonnegative | x ∈ ℝ | 0 ≤ x |
| x is positive | x ∈ ℝ | 0 < x |
| A is disjoint from B | A, B ⊆ X | Disjoint A B |
| s is open | s ⊆ X, X a topological space | open_set s |
| s is closed | s ⊆ X, X a topological space | sᶜ is open |
| s is compact | s ⊆ X, X a topological space | IsCompact s |
| f is continuous | f : X → Y, X and Y topological spaces | Continuous f |

Fourteen more phrases name predicates and classes that are already declared:

| Phrase | For | Means |
|---|---|---|
| K is ℝ or ℂ | K a type | RCLike K |
| α is a commutative ring | α a type | CommRing α |
| α is linearly ordered | α a type | LinearOrder α |
| α has at least two elements | α a type | Nontrivial α |
| X is a set, X is a sort | X a type, X a sort | IsSet X, which holds of every type; IsSort X, which holds of every sort |
| X has no elements | X a type | HasNoElements X, that is, ∀ _ : X, False |
| f is injective, f is surjective, f is a bijection | f : α → β | Function.Injective f, Function.Surjective f, Function.Bijective f |
| f is monotone, f is strictly increasing | f : α → β, α and β with the host's Preorder | Monotone f, StrictMono f |
| s is nonempty, s is finite | s : Set α | Set.Nonempty s, Set.Finite s |

In a statement, `Let x be P` reads the P of a phrase `x is P` as it reads a noun ([Chapter 7, §7.2](7-books-and-modules.md#72-headings-and-statements)). So
`Let F be ℝ or ℂ` binds F and its structure RCLike F, and `Let X be a set` binds a type X and
nothing more.

`S is nonempty` and `s is nonempty` have the same words, and so have `x is finite` and
`s is finite`. Arta Lean refuses such a sentence where the chunks of both rows are open, so a
chapter opens only one of the two.

**Symbols.** These rows install book symbols (Appendix A). Each negated relation binds at precedence
50, as the relation it negates does, and may also bound a quantifier, as in ∀ x ≰ y, ….

| Written | Means |
|---|---|
| a ≰ b, a ≱ b, a ≮ b, a ≯ b | ¬ (a ≤ b), ¬ (a ≥ b), ¬ (a < b), ¬ (a > b) |
| a ⊈ b, a ⊄ b, a ⊉ b, a ⊅ b | ¬ (a ⊆ b), ¬ (a ⊂ b), ¬ (a ⊇ b), ¬ (a ⊃ b) |
| a ∤ b | ¬ (a ∣ b) |
| a ≢ b [MOD n], a ≢ b [ZMOD n] | ¬ (a ≡ b [MOD n]), ¬ (a ≡ b [ZMOD n]) |
| π | Real.pi |
| ℕ ∪ {-∞}, -∞ | WithBot ℕ, its least element ⊥ |

The rows for π, ℕ ∪ {-∞} and -∞ are also scoped. A scoped chunk of ranges adds the index range
{m, …, n} and the bounded sum and product ∑_{i = m}^{n} t and
∏_{i = m}^{n} t over it. Its origin m is a numeral, which must be 0 or 1 unless n is a numeral too.

[^consequence]: The word table's own text for the consequence group, printed in
    Arta Lean's private specification at commit 31dd5d414, states Arta Lean's stricter rule: the
    justification must use a fact introduced since the last variable introduced alone. That
    rule is a known nonconformance of both readers of Arta Lean ([Chapter 6, §6.8](6-derived-forms.md#68-binders)), not a rule of this Definition.

[^trans]: Known nonconformance: Arta Lean's manuscript reader composes any two relations that an
    instance of the host's Trans class composes, and Arta Lean's book reader does the same for
    non-membership relations. Those include every relation with a transitivity instance composed
    with itself, a set with no fixed bound, and both readers therefore accept chains that this
    table refuses. For membership (`∈`), however, Arta Lean's book reader bypasses `Trans`: a
    chain ending in `∈` is accepted only after `=` (refusing, for example, `≤` followed by `∈`
    even when a `Trans` instance exists), while a chain starting from `x ∈ S` continues only by
    `=` or a relation carrying members of `S` along (such as `⊆`, which this table refuses after
    `∈`). And a book refuses some chains that this table composes, because the instance that
    composes them is outside its scope: ≥ and > with themselves and with each other, ∣ with ∣, and
    over ℝ also < with < and < with ≤. It refuses a negated relation other than ≠, such as ∤ or
    ∉, in a chain.

[^rows]: Known nonconformance: three chunks of the almanac in Arta Lean v0.4.2, `DirichletZeros`,
    `PrimeTransforms` and `PrimeWeights`, declare 30 rows that this section does not list. No chunk
    declares the range {m, …, n}, or the bounded sum and product over it. And three phrases can be
    used only where `Throughout`, not a statement's own `Let`, introduces the structure:
    `x is a root of p`, `f is integrable with respect to μ` and `μ is a probability measure`. After
    a statement's own `Let R be a commutative ring`, a type of Mathlib's that needs the ring, such
    as `Polynomial R`, is refused too.

[^nouns]: The engine at e739a5fbb reads no noun from a chunk. It has a fixed table of three, `ℝ or
    ℂ`, `a vector space over F` and `an inner product space over F`, which the almanac declares too,
    and binds them to the constants that Axler's book declares for them, not to the almanac's. It
    gives no verdict for a statement that uses another.
