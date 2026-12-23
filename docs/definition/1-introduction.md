# 1 Introduction

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. This chapter is written by hand. It adds no rule to the language: it states what the
Definition claims, where each chapter's rules come from, and the notation the chapters share. The
rule quoted in [Chapter 1, §1.5](#15-notation) is printed from the private metatheory at
commit 3736ceef6.*

This document defines Arta, the language in which an Arta book states theorems and proves them.
It is written in the manner of *The Definition of Standard ML*: small and formal, with the reasons
for its rules intended for a separate Commentary. Like the *Haskell 2010 Report*, it defines most of
the surface language by translation into a small core, so that only the core has rules of its
own. And its rules are not paraphrases. Where the metatheory defines them, they are printed from
its Lean definitions, on which the soundness proofs of Chapter 9 run.

## 1.1 What is defined

The Definition defines the proof language of Arta books: what a statement and a proof may say,
and when a proof proves its statement, as `arta check` checks them.[^preview] It fixes four
things:

1. the texts that are well formed: their characters, tokens, sentences and layout
   ([Chapter 2](2-concrete-syntax.md)), the abstract syntax of core proofs
   ([Chapter 3](3-abstract-syntax.md)), and the structure of books and modules
   ([Chapter 7](7-books-and-modules.md));
2. what a written formula may mean, by the contract that every reading obeys
   ([Chapter 4](4-formulas.md));
3. when a core proof proves its goal, and the host term it then assembles
   ([Chapter 5](5-sentences.md)); and
4. what each surface sentence means, by its translation into a core proof
   ([Chapter 6](6-derived-forms.md)).

[Chapter 8](8-checking.md) says what `arta check` decides on that basis, and
[Chapter 9](9-soundness.md) states the soundness theorems behind an acceptance. The appendices
give the full grammar ([A](A-full-grammar.md)), the vocabulary and notation rows
([B](B-vocabulary-and-notation.md)), the assumptions made of the host ([C](C-host-assumptions.md)),
the auxiliary definitions the rules cite ([D](D-auxiliary-definitions.md)), and the language
planned for coming releases ([E](E-planned-language.md)).

Three things lie outside the Definition. The mathematics of a library, its definitions and the
typing of its terms, belongs to the host, Lean, of which the Definition assumes only the contract
of Appendix C. How the reader parses a formula is left to the reader, within the contract of
Chapter 4. And whether a statement says what its source says, which is statement fidelity, is
not a property that any rule can decide; Chapter 8 says what `arta check` leaves to a person.

## 1.2 The normative claim

The Definition is normative: where it and the engine disagree, the engine is wrong. Three things
follow.

**A disagreement is a bug in the engine.** It is fixed in the engine, unless the language itself
should change. A change to the language is a change to this document and to the metatheory
together, never to the engine alone.

**Most known disagreements are recorded where they occur.** A footnote that begins "Known
nonconformance" says what the engine does instead, at the commit its chapter names. A footnote
that says the Definition is weaker than the engine marks the opposite case: a check that the
engine makes and this edition does not yet require.

**Only normative text binds.** In each chapter the rules, grammars, translations and side
conditions are normative. The comments after a figure, the one-sentence statement printed with
each rule, and the examples add nothing to the rules; where one of them seems to say more, the
rule governs. Appendix E and the Commentary are not normative.

## 1.3 How a proof is checked

Checking a proof against the Definition passes through four stages, each taking what the one
before it produces:

1. Chapter 2 divides the text into sentences and blocks, and Chapter 7 reads the book around
   them. It gives a theorem's proof its goal G, from the statement, its starting context Γ, and
   the signature Σ of the declarations the proof may use.
2. Chapter 6 translates the proof's sentences into a core proof p, choosing each translation by
   the goal at the sentence's position.
3. Chapter 5 decides whether the judgment Γ ⊢ p ⇐ G ⇝ e has a derivation. Its rules read each
   written formula through a reading premise, whose reader obeys the contract of Chapter 4, and a
   derivation assembles a host term e.
4. The host's kernel checks e against G. Under the host assumptions of Appendix C, Chapter 9
   proves that the assembled term of every derivation has its goal as its type (Theorem T1⁺), so
   a proof that the rules accept does not fail in the kernel. As published, those assumptions
   contradict one another, so for Lean this is not proved yet
   ([Chapter 9, §9.4](9-soundness.md#94-what-the-theorems-rest-on)). Chapter 8 lists what an
   acceptance then rests on.

A proof proves its statement when the derivation of stage 3 exists. Take this theorem, as a book
might state and prove it:

```text
Theorem 1.1 pos_ne_zero (a positive number is not zero)
  For all x : ℝ, x > 0 → x ≠ 0
Proof
  Let x : ℝ
  Suppose x > 0
  Then x ≠ 0
    := ne_of_gt this
```

The statement gives the goal G, the reading of ∀ x : ℝ, x > 0 → x ≠ 0, and an empty context.
Chapter 6 translates the proof to the core proof

```text
let x : ℝ · suppose h : x > 0 · show (plain; ; ) x ≠ 0 by ne_of_gt h
```

in which h is a hidden name, one that no text can write, and `this` resolves to it. Let opens the
goal G with a variable x of the stated domain, and Suppose opens the remaining goal x > 0 → x ≠ 0
with the fact h. Show then states the goal that remains and discharges it with a term read at
x ≠ 0, for the reason (plain; ; ), which `Then` gives and which requires nothing. The derivation
assembles λ x : ℝ · λ h : x > 0 · ne_of_gt h, with each formula replaced by its reading, and the
kernel checks that this term has type G.

## 1.4 Sources and the pinned commits

Each chapter opens with a status line, in italics, that says where its rules come from. There are
three sources.

- **Metatheory.** The Lean mechanization is private. The printer reads the Lean definitions
  at commit 59b079d45 for this edition. Chapters 3, 5 and 9 and the Show rule in
  [Chapter 1, §1.5](#15-notation) use the later commit 3736ceef6, which adds the restating mode of
  Have and the induction premise of Cases and proves the outline theorem for both.
- **Table.** Appendix B is generated from the almanac and the word table.
- **Not yet mechanized.** Chapters 2, 4, 6, 7 and 8 and Appendix A are written by hand until
  the metatheory covers them. Such a chapter names the development commit it was checked against, and
  it may quote printed definitions, as Chapter 4 quotes the reader's contract.

The engine checks exported proofs. Arta Lean is an earlier Lean implementation
that reads written proofs. The engine and Arta Lean pins `dd8440d14`, `31dd5d414` and
`e739a5fbb` identify private development commits.

A printed block is quoted verbatim, and the text around it is written by hand. The commits
identify the sources of the printed blocks. No chapter quotes the engine's source code. Where a
chapter was checked against the engine, a difference is recorded as the engine's nonconformance,
not adopted as the rule.

## 1.5 Notation

The chapters share these conventions.

- **Metavariables.** Chapter 3 fixes the metavariables, and how primes, subscripts and bars make
  more of them ([Chapter 3, §3.1](3-abstract-syntax.md#31-conventions)).
- **Source text.** Text a book writes is set in `code`. Grammars write ::= and |, square brackets
  enclose an optional part, and {p̄} is the block beneath a sentence (Chapter 2).
- **Host terms.** λ x : A · e is a function, Π y : A · B a product, written A → B when B does not
  mention y, and juxtaposition is application (Appendix D, Term). ≡ is the checker's conversion
  and whnf the weak-head normal form, both under the contract of Appendix C.
- **Telescopes.** A context Γ is a telescope: an ordered list of entries, each a variable, a fact
  or a definition, whose types may mention the entries before it. Γ, x : A extends Γ by one entry
  ([Chapter 5, §5.1](5-sentences.md#51-judgments)).
- **Judgments.** In Γ ⊢ p ⇐ G ⇝ e, ⇐ marks the expected type and ⇝ the assembled term ([Chapter 5, §5.1](5-sentences.md#51-judgments)).
- **Derived-form tables.** Each row of a table in Chapter 6 pairs a surface form with its core
  equivalent, and numbered side conditions say when the row applies. Where two rows match, the
  earlier applies, and ⟦s̄⟧ is the translation of a block.

An inference rule is printed with its name and a one-sentence statement above it, its premises
above the line, each with its own name to the left, and its conclusion below. Show, from Chapter
5, is printed so:

> An obligation for φ closes any goal definitionally equal to φ.

```text
readsClaim   Σ; U; Γ ⊢ read[stated](φ, some Prop) = F
sameGoal   Σ; U; Γ ⊢ F ≡ G
provesClaim   Γ ⊢ₒ R ; J ⇐ F ⇝ e
─────────────────────────────────────────────────────
Γ ⊢ show R φ by J ⇐ G ⇝ e
```

A judgment holds when a finite tree of rule instances derives it, and the premise names are how
comments and proofs refer to a premise: sameGoal is the premise that lets Show close a goal that
differs from its claim only up to conversion.

[^preview]: Known nonconformance: the preview of `arta check` at private commit dd8440d14 does not yet
    read proof text. It checks a statement page against an exported proof, and it refuses a proof
    given as text. Chapter 8 describes the check. The
    [v0.3.0 engine guide](https://github.com/ericeallen/arta/blob/v0.3.0/engine/README.md)
    describes the published preview.
