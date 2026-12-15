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
footnotes record where they differ.*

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
directive spellings of Arta Lean:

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
heading's block is its statement, and a proof item's block is its proof; no other item has a block.

The items are these.

1. `import M` makes M's declarations available to the chapter ([Chapter 7, §7.4](#74-imports-and-scope)). Imports precede every
   other item, and no chapter imports itself or names one chapter twice.
2. `compass_book source K` states that the chapter belongs to the book whose published source is K.
   It precedes every heading.
3. `namespace`, `section` and `end` open and close scopes, which nest; `end N` closes the innermost
   scope, which must be named N, and every scope a chapter opens it closes. `open` makes the
   declarations of a namespace available by their short names until the scope that contains it ends.
   Every declaration of the chapter is named within the book's root.
4. `Throughout, s` makes a standing assumption, which lasts until the end of the scope that contains
   it ([Chapter 7, §7.2](#72-headings-and-statements)).
5. `compass_counterparts` declares library counterparts of a numbered result ([Chapter 7, §7.3](#73-numbers-and-citations)).
6. A heading, its statement and its proof declare one result ([Chapter 7, §7.2](#72-headings-and-statements)).

The four words Theorem, Lemma, Proposition and Corollary mean the same, and the choice among them is
the author's. Example and Exercise name a result in the same way; an exercise appears only with its
proof. A Conjecture states a proposition and has no proof; a result that rests on it supposes it in
its statement.[^items]

## 7.2 Headings and statements

A heading's block is its *statement*: a *preamble* of Let and Suppose sentences, then one
*conclusion*, `Then φ` or, when φ begins with a word formula such as For all, φ alone. A statement
has no goal, so its sentences do not take the goal-directed forms of [Chapter 6, §6.8](6-derived-forms.md#68-binders). Each preamble sentence
binds, with every type read in the binders before it:

- `Let x₁, …, xₙ : τ` binds variables of type τ, and `Let x₁, …, xₙ ∈ S`, where S reads as a type,
  binds variables of type S;
- `Let x be N`, for a noun N of Appendix B, binds x and what N's row adds, such as the structure
  that makes x a vector space;
- `Let B₁ and … and Bₖ` binds each group in turn, and `Let B be such that φ` binds B and then the
  fact φ; and
- `Suppose ψ [, and call this h]` binds the fact that ψ reads as, at Prop, named h or
  hidden.[^clauses]

A proof refers to a hidden fact as Chapter 6 refers to any fact, as ‹ψ› or this. A conclusion may be
stated in parts, `Then the following hold: (ℓ₁) φ₁; …; (ℓₘ) φₘ`. Its reading is then the conjunction
of the parts' readings, nested to the right, and ℓ₁, …, ℓₘ are the labels that the part headings of
[Chapter 6, §6.13](6-derived-forms.md#613-parts-and-frames) name.

**Standing assumptions.** The standing assumptions *in force* at a heading are those of the
`Throughout` items before it whose scopes contain it. A heading *keeps* a standing variable when its
statement mentions the variable or the type of another kept binder mentions it, and keeps a standing
fact when it keeps every variable the fact mentions. It keeps no other, so a result takes a standing
variable only when its statement uses it.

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
is stated without proof.

**Definitions and structures.** In this edition a book's definitions and structures are host
declarations, brought into scope by its imports ([Chapter 7, §7.4](#74-imports-and-scope)). The language has no item that
declares one; Appendix E records the planned `Definition` forms. A proof makes local definitions
with `Let x = t` ([Chapter 6, §6.9](6-derived-forms.md#69-definitions)).

## 7.3 Numbers and citations

A heading's number n *numbers* its result, and a result without a number is unnumbered. Numbers are
compared component by component, as sequences of natural numbers, so 1.9 comes before 1.30, and a
part label orders the parts of one number in the order they are written. No two results of a book
have the same number.

**Citation by number.** A citation c = n in a proof ([Chapter 6, §6.1](6-derived-forms.md#61-conventions)) cites the result that the book numbers n.
It resolves when exactly one result of the book has that number and that result is in the proof's
signature ([Chapter 7, §7.5](#75-the-signature)). A citation by name resolves to the declaration of that name in the
signature, its short name taken through the namespaces that are open.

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
scope.[^book]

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
the terms its proofs assemble, lies in the chapter's scope. Statements are read in the scope, so a
formula can name only what the scope declares. And the signature of every proof is drawn from the
scope ([Chapter 7, §7.5](#75-the-signature)), so no rule of Chapter 5, and no closer, can reach past it. An import that is
not a chapter or a chunk is refused. A learner's book can therefore import prerequisites that do not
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

[^items]: Known nonconformance: the engine at e739a5fbb reads Theorem and Conjecture headings only,
    and gives no verdict for the other five kinds and for `Proof`. It reads `Throughout, let` only,
    and it does not read `compass_counterparts`.

[^clauses]: Known nonconformance: the engine at e739a5fbb gives no verdict for a conclusion without
    `Then`, and it refuses a `Suppose` that names its fact and `Let B be such that φ`.

[^kinds]: Known nonconformance: the engine at e739a5fbb makes every standing variable implicit, and
    every variable and fact of a preamble explicit; only the structure that a noun binds is an
    instance argument there. It knows three nouns, and gives no verdict for a statement that uses
    another.

[^book]: The engine at e739a5fbb checks one chapter at a time. It checks none of the conditions of
    this section on a whole book: distinct numbers, citation by number and numbered order.

[^scope]: Known nonconformance under [Chapter 8, §8.1](8-checking.md#81-verdicts). At e739a5fbb the public check reads a page against
    the host signatures registered with it, and a formula there may name only a bound variable or a
    host name that the registration lists as visible. No registration has an import. The engine
    refuses a page that adds a legal import. A conforming check that cannot read the import gives
    no verdict. The engine's reader of whole books, which only its validation controls run, reads
    a chapter against the installed host with the namespaces of the installed books removed, and
    adds exactly the chapters it imports, directly or not.
