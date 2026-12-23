# 7 Books and modules

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. This chapter is not yet mechanized: the metatheory has no abstract syntax for books,
and the chapter is written by hand, except the signature-order clauses of [Chapter 7, §7.5](#75-the-signature), which are
printed from `host.md` in the private metatheory at commit 59b079d45. Its rules for chapters and
statements were checked against the engine at private commit e739a5fbb, which reads statements, and its
rules for proofs against Arta Lean at private commit 31dd5d414, which reads proofs. The
footnotes record most of the differences found so far.*

Chapters 5 and 6 check one proof against one goal, in one context and one signature. This chapter
says where those come from. A book is divided into chapters and a chapter into items ([Chapter 7, §7.1](#71-books-chapters-and-items)).
A heading and its statement declare a result and give its proof the goal G and the context Γ
([Chapter 7, §7.2](#72-headings-and-statements)). Results are numbered and cited by number ([Chapter 7, §7.3](#73-numbers-and-citations)). A chapter may use only what
its imports bring into scope ([Chapter 7, §7.4](#74-imports-and-scope)), and its declarations form the signature Σ in a fixed
order ([Chapter 7, §7.5](#75-the-signature)). [Chapter 7, §7.6](#76-judgments) collects the conditions into two judgments: a book is well formed,
and a citation resolves.

## 7.1 Books, chapters and items

A *book* is a sequence of chapters with three attributes: a *namespace root*, under which every
declaration of its chapters is named; a *published source*, the key of the work the book presents,
such as Axler2024; and a *kind*, ordinary or statement. A *statement book* states results that it
does not prove (Chapter 8). A *chapter* is a text, and its chapters are ordered so that each comes
after every chapter it imports. A *chunk* is a book of the Almanac, which adapts a host library's
definitions and theories for books to import.

By Chapter 2, a line of code at column zero begins an item, and the lines indented beneath it form
the item's block. A chapter is its imports followed by its other items. The grammar retains the
historical directive spellings of Arta Lean:[^directives]

```text
chapter  ::=  import M₁  …  import Mₖ  item₁  …  itemₙ
item     ::=  compass_book source K
           |  namespace N  |  section [N]  |  end [N]  |  open N …
           |  Throughout, s
           |  compass_counterparts n c₁ … cₘ
           |  heading  statement  [proof]
heading  ::=  kind [n] x [(title)]
kind     ::=  Theorem | Lemma | Proposition | Corollary | Example | Exercise | Conjecture
n        ::=  d₁.d₂. … .dₖ [(ℓ)]
proof    ::=  Proof {p̄}  |  Proof of (ℓ₁) {p̄₁}  …  Proof of (ℓₘ) {p̄ₘ}
```

Here M is a chapter or a chunk, K a published source, N a namespace, x a public name (Chapter 2),
each dᵢ a numeral, ℓ a label and s a sentence of a statement's preamble, Let or Suppose, written in
lower case after the comma. The title is any text in parentheses, up to the end of the line. A
heading's block is its statement, and a proof item's block is its proof; no other item has a block.[^headings]

The items are these.

1. `import M` makes M's declarations available to the chapter ([Chapter 7, §7.4](#74-imports-and-scope)). Imports precede every
   other item, and no chapter imports itself or names one chapter twice.
2. `compass_book source K` states that the chapter belongs to the book whose published source is K.
   It precedes every heading.
3. `namespace`, `section` and `end` open and close scopes, which nest; `end N` closes the innermost
   scope, which must be named N, and every scope a chapter opens it closes. `open` makes the
   declarations of a namespace available by their short names until the scope that contains it ends.
   Every declaration of the chapter is named within the book's root.[^scopes]
4. `Throughout, s` makes a standing assumption, which lasts until the end of the scope that contains
   it ([Chapter 7, §7.2](#72-headings-and-statements)).[^applications]
5. `compass_counterparts` declares library counterparts of a numbered result ([Chapter 7, §7.3](#73-numbers-and-citations)).
6. A heading, its statement and its proof declare one result ([Chapter 7, §7.2](#72-headings-and-statements)).

The four words Theorem, Lemma, Proposition and Corollary mean the same, and the choice among them is
the author's. Example and Exercise name a result in the same way; an exercise appears only with its
proof. A Conjecture states a proposition and has no proof; a result that rests on it supposes it in
its statement.[^items]

## 7.2 Headings and statements

A heading's block is its *statement*: a *preamble* of Let and Suppose sentences, then one
*conclusion*, `Then φ` or, when φ begins with a word formula such as For all, φ alone.[^prose-false] A statement
has no goal, so its sentences do not take the goal-directed forms of [Chapter 6, §6.8](6-derived-forms.md#68-binders). Each preamble sentence
binds, with every type read in the binders before it:

- `Let x₁, …, xₙ : τ` binds variables of type τ, and `Let x₁, …, xₙ ∈ S`, where S reads as a type,
  binds variables of type S;
- `Let x be N`, for a noun N of Appendix B, binds x and what N's row adds, such as the structure
  that makes x a vector space;
- `Let B₁ and … and Bₖ` binds each group in turn, and `Let B be such that φ` binds B and then the
  fact φ; and
- `Suppose ψ [, and call this h]` binds the fact that ψ reads as, at Prop, named h or
  hidden.[^clauses] [^preamble]

A proof refers to a hidden fact as Chapter 6 refers to any fact, as ‹ψ› or this. A conclusion may be
stated in parts, `Then the following hold: (ℓ₁) φ₁; …; (ℓₘ) φₘ`. Its reading is then the conjunction
of the parts' readings, nested to the right, and ℓ₁, …, ℓₘ are the labels that the part headings of
[Chapter 6, §6.13](6-derived-forms.md#613-parts-and-frames) name.

**Standing assumptions.** The standing assumptions *in force* at a heading are those of the
`Throughout` items before it whose scopes contain it. A heading *keeps* a standing variable when its
statement mentions the variable or the type of another kept binder mentions it, and keeps a standing
fact when it keeps every variable the fact mentions. It keeps no other, so a result takes a standing
variable only when its statement uses it.[^standing]

**Goal and context.** Let the kept standing binders, in the order of their `Throughout` items, be
followed by the preamble's binders, in the order of its sentences, and let Γ be the telescope of
these binders, each with its type read in the entries before it. Then:

- the proof's starting context is Γ;
- its goal G is the conclusion's reading, Σ; U; Γ ⊢ read[stated](φ, some Prop) = G; and
- the result's type is the product Π Γ · G, its universe parameters U those that its binders and G
  use.

A proof that Chapter 6 translates to p is accepted when Γ ⊢ p ⇐ G ⇝ e has a derivation (Chapter 5),
and the result's value is then λ Γ · e. A preamble's binders are therefore in scope throughout the
proof, which does not introduce them again. A statement with no preamble and no kept binders has the
empty context, and its proof introduces what its conclusion quantifies, as the example of [Chapter 1, §1.3](1-introduction.md#13-how-a-proof-is-checked) does.

**Binder kinds.** Each binder of Π Γ · G has a kind, which governs how a citation of the result
supplies arguments (J-App, Appendix D). A binder whose type is a class, such as the structure that
`Let V be a vector space over F` binds, is an instance argument. Any other variable, standing or
not, is implicit exactly when the type of a later binder mentions it, and any other fact is
explicit.[^kinds]

**Holes.** A heading of any kind but Exercise and Conjecture may have no proof. It then declares a
result that the chapter does not prove. In an ordinary book that result is a hole, and a result
whose proof depends on it is accepted relative to it (Chapter 8). In a statement book every result
is stated without proof.[^holes]

**Definitions and structures.** In this edition a book's definitions and structures are host
declarations, brought into scope by its imports ([Chapter 7, §7.4](#74-imports-and-scope)). The language has no item that
declares one;[^definitions] Appendix E records the planned `Definition` forms. A proof makes local definitions
with `Let x = t` ([Chapter 6, §6.9](6-derived-forms.md#69-definitions)).

## 7.3 Numbers and citations

A heading's number n *numbers* its result, and a result without a number is unnumbered. Numbers are
compared component by component, as sequences of natural numbers, so 1.9 comes before 1.30, and a
part label orders the parts of one number in the order they are written. No two results of a book
have the same number.[^numbers]

**Citation by number.** A citation c = n in a proof ([Chapter 6, §6.1](6-derived-forms.md#61-conventions)) cites the result that the book numbers n.
It resolves when exactly one result of the book has that number and that result is in the proof's
signature ([Chapter 7, §7.5](#75-the-signature)). A citation by name resolves to the declaration of that name in the
signature, its short name taken through the namespaces that are open.[^cited-parts]

**Numbered order.** A book that transcribes a textbook proves results that a host library may
already prove, under other names. It declares them, by number:

```text
compass_counterparts 6.15 norm_inner_le_norm
```

states that the library constant norm_inner_le_norm states the book's result 6.15 or generalizes it.
A result stated without a number of its own is declared at the number it follows. A book that
declares counterparts is held to its numbered order: the proof of a result numbered n may not use a
result of the book numbered n or later, nor a counterpart of one. The rule applies to what the proof
uses directly, through an unnumbered result of the book, and through the proof of a chunk's theorem.
It does not look into a counterpart, which stands for the result it states, nor into the value of a
definition or an instance. A book that declares no counterparts, such as a paper that states its
main theorem first and proves it last, is held only to the order of [Chapter 7, §7.5](#75-the-signature) and to its
scope.[^book] [^order]

## 7.4 Imports and scope

A chapter imports chapters of books and chunks, and nothing else: a host library reaches a book only
through the chunks that adapt it. The *scope* of a chapter is

1. the declarations of the chapters and chunks it imports, directly or not;
2. its own declarations;
3. the language's core: the pinned host foundation, the rule and host constants of [Chapter 3, §3.6](3-abstract-syntax.md#36-rule-and-host-constants), and
   the plumbing and theories that the imported chunks register; and
4. the theories of the closers that the language registers (Appendix D, Language).

A declaration the host generates from another, such as an equation lemma, a recursor or a
constructor, belongs to the scope of the declaration it is generated from.

**The scope guarantee.** Every constant in every declaration of a chapter, in its statements and in
the terms its proofs assemble, lies in the chapter's scope.[^scope-cache][^scope-irreducible] Statements are read in the scope, so a
formula can name only what the scope declares.[^scope-names] And the signature of every proof is drawn from the
scope ([Chapter 7, §7.5](#75-the-signature)), so no rule of Chapter 5, and no closer, can reach past it. An import that is
not a chapter or a chunk is refused.[^imports] A learner's book can therefore import prerequisites that do not
contain the mathematics it proves, and a transcription cannot rest on the library's proof of the
result it transcribes, since that proof is not in scope.[^scope]

Each import names one chapter, and the chapters of a book form no cycle. When a chapter is reached
along several paths of imports, every path reaches the same chapter, with the same interface: the
statements of its results, which do not change when only its proofs do.

## 7.5 The signature

The signature Σ of Chapter 5 is a list of declarations in *declaration order*, each declared after
everything it mentions. A proof's signature is its chapter's scope in this order, up to the result
being proved: the imported declarations, the core and the theories in an order in which each follows
its dependencies, then the chapter's own results before the one being proved, in the order of their
headings. The result being proved is not in its own signature. It enters the signature of every
later heading, with the type and binder kinds of [Chapter 7, §7.2](#72-headings-and-statements), whether it is proved or a hole.

A signature is well formed when each declaration is fresh and its type, and its body if it has one,
is typed in the signature before it (Appendix D, SigWellFormed). A result enters as an opaque
declaration: its type is what later proofs may use, and its proof is not unfolded. A host definition
enters with its body, which conversion may unfold. So a chapter's order is the order in which the
metatheory builds a well-formed Σ, and a statement can mention only declarations before it.

The rules of Chapter 5 use the order through the host contract. A closer's term is typed in a
restricted signature, a closed subsequence of Σ in declaration order (Appendix D, CloserInstance).
The proof of Theorem T1⁺ carries its typing back to Σ with two clauses of Appendix C: X4 makes the
restricted signature well formed, and H2_sigType extends the typing to Σ. They are printed here as
they are there, with H2_sigEqual, the companion of H2_sigType for equality, which no theorem of
Chapter 9 uses:

| Label | Field | Statement | Meaning |
| --- | --- | --- | --- |
| H2 | `H2_sigType` | `∀ (S Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term), WFsig(S) → WFsig(Σ) → Sublist(S, Σ) → (S; U; Γ ⊢ a : A) → Σ; U; Γ ⊢ a : A` | H2. Extending a well-formed signature in declaration order preserves typing. |
| H2 | `H2_sigEqual` | `∀ (S Σ : Signature) (U : Nat) (Γ : Telescope) (a b : Term), WFsig(S) → WFsig(Σ) → Sublist(S, Σ) → (S; U; Γ ⊢ a ≡ b) → Σ; U; Γ ⊢ a ≡ b` | H2. Extending a well-formed signature in declaration order preserves equality. |
| X4 | `X4` | `∀ (Σ S : Signature), WFsig(Σ) → Sublist(S, Σ) → ClosedIn(Σ, S) → WFsig(S)` | X4. A closed subsequence of a well-formed signature is well formed. |

H2_sigType and X4 are clauses of Host, and H2_sigEqual of FullHost. Appendix C marks X4 open for
Lean when the subsignature contains opaque entries without bodies. All three need Σ well formed,
which is to say in declaration order. Sublist(S, Σ) keeps that order, and ClosedIn(Σ, S) says that S
contains every declaration on which its own declarations depend.

## 7.6 Judgments

Two judgments summarize the chapter.

**A book is well formed**, ⊢ B book, when:

1. its chapters are ordered after their imports, without cycles, each import naming one chapter or
   chunk with one interface ([Chapter 7, §7.4](#74-imports-and-scope));
2. each chapter's items obey [Chapter 7, §7.1](#71-books-chapters-and-items): imports first, its book's source stated before every heading, its
   scopes nested and closed, and its declarations named within the book's root and distinct;
3. each statement reads in its scope: every preamble type reads at a sort, every supposition and
   every conclusion at Prop, with the binders before it ([Chapter 7, §7.2](#72-headings-and-statements));
4. each proof is accepted at its result's goal and context, in its signature
   ([Chapter 7, §7.2](#72-headings-and-statements), [Chapter 7, §7.5](#75-the-signature)), and
   every constant of every declaration lies in the scope ([Chapter 7, §7.4](#74-imports-and-scope));
5. each Conjecture has no proof, each Exercise has one, and each other result without one is a
   hole, unless the book is a statement book ([Chapter 7, §7.2](#72-headings-and-statements));
6. no two results have the same number, and in a book that declares counterparts every proof keeps
   numbered order ([Chapter 7, §7.3](#73-numbers-and-citations)); and
7. the signature of each proof is well formed ([Chapter 7, §7.5](#75-the-signature)).

**A citation resolves**, Σ ⊢ c ⇒ d, when c is a name and d the declaration of Σ it names ([Chapter 7, §7.3](#73-numbers-and-citations)), or
when c is a number n and d is the one result of the book numbered n, d is in Σ, and, in a book that
declares counterparts, n comes before the number of the result being proved.

[^directives]: Known nonconformance: Arta Lean's book reader spells these directives `arta_book`
    (with optional `source K` and `transcribing L …`, plus `arta_chunk` for Almanac chunks) and
    `arta_counterparts`, rather than `compass_book` and `compass_counterparts`. Arta Lean's
    manuscript reader checks single theorem proofs rather than chapter directives.

[^headings]: Known nonconformance: both readers of Arta Lean read a heading's number as one of
    Lean's decimals. So they refuse `1`, `1.1.1` and `1(a)`, and accept `1e5` and `1.`. Both refuse
    a title whose brackets do not pair, such as `(the interval [0, 1) is half-open)`. The book
    reader also accepts a modifier or an attribute before the kind, such as `private` or
    `@[junk_condition]`, and Lean's own form of a statement, as in
    `Theorem 1.1 x (n : Nat) : n = n`. A theorem which says that a type is a vector space declares
    two names, x and x.axioms.

[^scopes]: Known nonconformance: Arta Lean's book reader accepts a scope that nothing closes, one
    `end` that closes two, a result named outside its book's root, and a book directive after a
    heading. One chapter may also name two sources.

[^applications]: Known nonconformance: beyond `Throughout, let` and `Throughout, suppose`, Arta
    Lean's book reader accepts `arta_application op "wording"` (which registers an unambiguous
    operation with exactly two explicit arguments and no proof arguments under a wording whose
    token sequence is nonempty and contains no standalone `.` token, provided both the operation
    and the normalized wording — its tokens joined by single spaces — are new) and
    `Throughout, we apply <wording>` (which activates that convention to the end of the current
    section; Arta Lean's manuscript reader accepts neither). Because `arta_application` does not
    forbid wordings that contain or are continued by a top-level command, under layout delimiting
    (from v0.4.2) the book reader detects a second command joined onto a wrapped
    `Throughout, we apply` wording by checking whether the suffix after a registered wording parses
    as a command at the wrapped command's margin. When a book registers both a shorter wording and
    a longer wording (for another operation) that continues it with another command containing a
    parenthesized quantifier or an inline `let`, the joined command can silently adopt the longer
    wording (changing the active operation and dropping the second command) or still be refused for
    the same two wordings at the same columns, depending on where the line break falls.
    Specifically, with `Nat.add` registered as `"f"` and wrapped at column 2 alongside a `Nat.mul`
    wording continuing `"f"` with `Conjecture c …`: on the joined line, for
    `True ∧ (for all x : Nat, x = x)` continued at column 2, breaking before `Nat` adopts `Nat.mul`
    while breaking before the final `x` is refused at `Conjecture` (Lean's `paren` clears the saved
    position; the binder saves `x` and uses its line's indentation as the bound); for
    `let u := Nat.succ 0; u = 1` continued at column 17, breaking before `0` adopts `Nat.mul` while
    breaking before `Nat.succ` is refused at `Conjecture` (Lean checks the argument to `Nat.succ`
    against the shifted `let` column in the joined layout). No published book registers such a
    wording: across the published books, the only `arta_application` registration is
    `"polynomial functions to operators"` for `polynomialEvaluation` in Axler's Chapter 5A, none of
    whose words begins an Arta or Lean command. Restricting what a book may register as a wording
    is tracked in the Arta Lean in-sync plan. The book reader also accepts
    `Throughout, we think of ℝ as a subfield of ℂ`.

[^items]: Known nonconformance: the engine at e739a5fbb reads Theorem and Conjecture headings only,
    and gives no verdict for the other five kinds and for `Proof`. It reads `Throughout, let` only,
    and it does not read `compass_counterparts`.

[^prose-false]: Known nonconformance: under `--prose-strict` (`arta.prose.strict`), Arta Lean's
    book reader refuses any visible `False` in a statement or proof, including a statement
    conclusion `Then False` that negates a data type (`Let e ∈ τ` followed by `Then False`, whose
    type `τ → False` cannot be written `¬ τ`), and Arta Lean's manuscript reader independently
    refuses visible `False` (and `True`) in a statement, hypothesis or claim (`Then False`
    included). [Appendix B, §B.3](B-vocabulary-and-notation.md#b3-notation-rows) already provides
    the type-preserving prose phrase `X has no elements` (`HasNoElements X`, definitionally
    `X → False`), which strict mode accepts when `ArtaReader.Almanac.Sets` is imported (directly or
    transitively) and its scoped notation is opened (`import ArtaReader.Almanac.Sets` and
    `open scoped Arta.Almanac.Sets`); chapters without that import and scoped opening cannot use
    that phrase.

[^clauses]: Known nonconformance: the engine at e739a5fbb gives no verdict for a conclusion without
    `Then`, and it refuses a `Suppose` that names its fact and `Let B be such that φ`.

[^preamble]: Known nonconformance: Arta Lean's book reader accepts a statement that gives a variable
    no type, and Lean then often takes ℕ. So after `Let ε > 0` and `Suppose ε < 1` it accepts
    `Then 1 = 2`, since no natural number lies between 0 and 1, and it does so after
    `Let ε ∈ Set.Ioo 0 1`. It refuses `Let X : Type`, which it wants as `Let X be a set`. And it
    accepts sentences that [Appendix A, §A.2](A-full-grammar.md#a2-chapters-and-statements) does not
    have: plural nouns, `Let x ∈ ℕ, y ∈ ℕ`, `Let x ∈ S` for a set S, `Let x ∈ ℕ such that φ` without
    `be`, `Suppose that ψ`, `Suppose ψ₁, ψ₂, and ψ₃`, a fact noted with its justification,
    `Throughout, let x ∈ ℕ, and suppose ψ`, `Then, under C, φ`, and `Then (a) φ, and (b) ψ`. The
    manuscript reader too accepts `such that` without `be`, `Suppose that ψ` and a list of
    suppositions.

[^standing]: Known nonconformance: in Arta Lean's book reader a second `Throughout` about a variable
    replaces the first, and is refused where the type of another standing variable mentions that
    variable. A standing type is always an implicit argument. Another standing variable is implicit
    only when the same `Throughout` goes on to a variable or a structure whose type mentions it. So
    after `Throughout, let n ∈ Nat`, a theorem with `Suppose n > 0` takes n explicitly, not
    implicitly as [this section](#72-headings-and-statements) says under **Binder kinds**.

[^kinds]: Known nonconformance: the engine at e739a5fbb makes every standing variable implicit, and
    every variable and fact of a preamble explicit; only the structure that a noun binds is an
    instance argument there. It knows three nouns, and gives no verdict for a statement that uses
    another.

[^holes]: Known nonconformance: Arta Lean's book reader refuses a Theorem, Lemma, Proposition,
    Corollary or Example without a proof, unless its title is a citation, `(cited: SOURCE, ITEM)`. A
    result with such a title may not have a proof. The manuscript reader accepts a Conjecture that
    has a proof, and the book reader refuses it.

[^definitions]: Known nonconformance: Arta Lean's book reader accepts `Definition` items as primary
    chapter items (explicit `Define … = e`, by action `Define … : τ by …`, by property `… iff …`,
    recursion by equations, inductive sets, and unique specification `Define … to be the unique …`,
    together with `Proof` blocks discharging their obligations), which this edition does not
    define ([Appendix E, §E.3](E-planned-language.md#e3-version-060-complete)). Arta Lean's
    manuscript reader checks single theorem proofs only and accepts no `Definition` items. The book
    reader also accepts the definition of a structure, as in
    `A vector space over F is a set V together with …`, and of a kind of map, as in
    `A linear map from V to W is a function …`. And it accepts many of Lean's own items, though not
    `axiom`, `notation`, `#eval` or a `theorem` proved in Lean: `def`, `abbrev`, `structure`,
    `class`, `inductive`, `opaque`, some uses of `instance` and `attribute`, `variable`,
    `set_option`, `noncomputable section`, `open` with `scoped`, `hiding` or `renaming`, `#check`,
    `export`, and a `theorem` proved in Arta's sentences. It also reads
    `Theorem 4.8 of Axler2024 is proved by x`, where x proves a cited result.

[^numbers]: Known nonconformance: Arta Lean's book reader compares numbers as they are spelled, and
    only those in open scope. So two results of one book may share a number, in two namespaces or in
    two chapters, and 1.1 may stand beside 1.01. A citation by number then takes the newest such
    result in open scope, which can be another book's.

[^cited-parts]: Known nonconformance: Arta Lean's book reader also accepts a citation of one part of
    a result, as `By 1.1(b)` where 1.1 has the parts (a) and (b). It checks that the part exists,
    and then only that the proof uses 1.1, so a proof that uses part (a) alone passes. The
    manuscript reader refuses such a citation.

[^book]: The engine at e739a5fbb checks one chapter at a time. It checks none of the conditions of
    this section on a whole book: distinct numbers, citation by number and numbered order.

[^order]: Known nonconformance: Arta Lean's book reader keeps numbered order within one namespace,
    and against the counterparts that the chapter imports. A proof in another namespace of the book,
    or in a chapter that does not import a counterpart's declaration, may use that counterpart too
    early. Parts are ordered by their labels, and a single letter counts by its place in the
    alphabet: (i) is the ninth part, so 1.1(ii) may not use the 1.1(i) above it.

[^scope-cache]: Known nonconformance: through v0.4.2, Arta Lean's book reader decides once for a
    file which classes of a registered pattern carry proofs, under the Lean options in force at the
    first declaration it judges. A book that changes `backward.whnf.reducibleClassField` later in
    the file is judged by the earlier setting: an instance can be admitted as plumbing that a fresh
    computation refuses, or refused that it admits.

[^scope-irreducible]: Known nonconformance: Arta Lean's book reader does not always see that data
    holds a proof. In v0.4.2, as in v0.4.0, it misses at least three cases: the library that defines
    the data's type marks that type `irreducible`; the type applies a type former inside itself, as
    the triple `ℕ × ℕ × {n : ℕ // P n}` does; or the data brings its own type with it, as a
    structure with fields `X : Type` and `x : X` does. A book that uses such data from a library
    outside its scope is accepted, and a lemma of the book can then take the proof out. A later
    release will fix this. The reader also misses a theorem that a library's data carries behind a
    quotient, through a function that returns a value of a type that the caller chooses, through a
    function into an empty type, in the index of a type family, or in a part whose type is a
    proposition only at one universe level. And a book that transcribes a library may use that
    library's data in every proof, also data that holds a proof, although only the term of a proof
    marked as a transcription may name the library's theorems, unless they come from a book or from
    one of Lean's logic modules, such as `Init.Data.Prod`.

[^scope-names]: Known nonconformance: Arta Lean's book reader checks the scope of proofs, and of
    data that hold proofs, but not of the notions that a formula names. So a statement or a
    definition may name one that no import declares, such as `Function.Involutive`, where the
    library behind an imported chunk has it.

[^imports]: Known nonconformance: Arta Lean's book reader also accepts an import of `ArtaReader`,
    the reader itself; of Lean's own `Init`, `Std` and `Lean`; of a library that the book
    transcribes; and of a module that only imports others. It accepts one import written twice.

[^scope]: Known nonconformance under [Chapter 8, §8.1](8-checking.md#81-verdicts). At e739a5fbb the public check reads a page against
    the host signatures registered with it, and a formula there may name only a bound variable or a
    host name that the registration lists as visible. No registration has an import. The engine
    refuses a page that adds a legal import. A conforming check that cannot read the import gives
    no verdict. The engine's reader of whole books, which only its validation controls run, reads
    a chapter against the installed host with the namespaces of the installed books removed, and
    adds exactly the chapters it imports, directly or not.
