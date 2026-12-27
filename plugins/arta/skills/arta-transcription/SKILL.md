---
name: arta-transcription
description: Transcribes a mathematics book, a paper or a Lean development into Arta, so that a reader who knows the source recognizes every statement and every step, and the result checks. Use when formalizing an existing proof rather than writing a new one, declaring a source and the results it cites, or reviewing a transcription for fidelity.
---

# Transcribing a source into Arta

A transcription is the source's own proof, checked, and written so that a reader who knows the
source recognizes every statement and every step. It is not a new proof, a Lean library or an
audit trail. Read the `arta-lean` skill first for the language and the check. The `arta-style` skill
says how to choose among accepted sentences where the source leaves the choice open.

<!-- BEGIN ARTA TRACKS -->
Arta has two tracks. Arta Lean checks by running your file's Lean, so it is for authors you trust. The Arta engine
reads the text against a fixed grammar and runs none of the author's code, so it is safe for strangers' proofs.

- **Arta Lean** checks a file of theorems and proofs that you write, with `arta-lean check FILE`. It also checks a
  new proof of an indexed theorem, one whose statement has been reviewed, with `arta-lean check FILE --theorem T`.
  Arta Lean is for cooperative authors. Checking an author file runs its Lean code. Use only files you trust.
- **The Arta engine** checks an exported Lean proof of an indexed theorem against its statement page, with
  `arta check PAGE --theorem T --export FILE`. It checks no other theorems. It does not read written proofs yet.
<!-- END ARTA TRACKS -->

In this release a transcription is an Arta Lean book of one or more author files, each checked with
`arta-lean check FILE`. A book of several files is a Lake project of its own, and the `arta-lean`
skill says where to check it. Transcribe one file at a time.

## Fidelity

- **Statements.** Every numbered result matches a passage of the source and keeps all of its
  hypotheses and quantifiers, in the heading's checked text. Do not repeat the statement in a
  docstring or quote the source beside it. A helper exists only for a proof that cites it, and is
  a lemma with an Arta proof or a short justification.
- **Standing assumptions.** State the source's fixed data and conditions visibly, with
  `Throughout, let F be ℝ or ℂ`, a statement's preamble, or a structure the source defines. That
  sentence needs `import ArtaReader.Almanac.RealOrComplex`, and `open scoped Arta.Almanac.RealOrComplex`
  below the imports.
  Never hide a hypothesis in a Lean section variable. The check refuses most of these, but it misses
  one in a theorem whose conclusion has labeled parts, and one that a variable's type carries, as
  `i : Fin k` carries `i < k`.
- **Natural numbers.** Arta's `ℕ` contains 0. If the source's begins at 1, write `n ≥ 1` in each
  statement that needs it, those of cited results included. "Every n ∈ ℕ has n ≥ 1", cited as such a
  source has it, gives `1 = 2`.
- **Side conditions.** Lean makes every operation total with a junk value (`1/0 = 0`, `5 - 7 = 0`
  in `ℕ`, `log 0 = 0`). The source's reader supplies the side condition silently, so the text must
  state it, as a premise of the statement or inside the definition it appears in. These carry
  their conditions:
  - every division and inverse, and natural subtraction;
  - `log`, `sqrt`, `tsum`, integrals, derivatives and limits;
  - every choice made at a degenerate input.

  Where the source relies on a junk value on purpose, cite the convention
  (`Then, under total real division, q`, with `import ArtaReader.Almanac.Reals`). The check fails on
  an unacknowledged junk value that it knows, unless you pass `--junk=report`, which only lists them.
  It misses others: it accepts `1 / 2 = 0` in `ℕ`, so write such a division in `ℚ` or `ℝ`.
- **Steps.** One sentence per step the source writes, in its order and, as far as Lean allows,
  its words: "hence", "since" and "consequently" become the matching claim words. Write a step
  Lean needs that the source leaves implicit as a sentence of its own, and keep these rare. What
  Lean needs beyond that goes into justifications, never into the text.
- **The source's small words.** Write `, as desired` where the source writes it, and otherwise only where
  the last sentence is not the goal in the goal's own words. Write `Clearly` only where the source does and
  the check accepts it.
- **Reasons.** Cite a result by the source's number. A result without a number is not named in the text:
  state the fact that gives the step, or nothing if the text has just said it. The Lean name stays in the
  justification. A step by definition names the definition, or gives its number.
- **Cases.** If the source splits on p or not p and one case is a single sentence, write `If p, then …` and
  then `Now suppose ¬ p` with the reason `:= by inspection`. Announce the cases otherwise:
  `We consider the cases p and ¬ p`.
- **Parts.** A theorem may use a bare `Proof`, or divide the argument under `Proof of …` or
  `Proof that …`, naming each part exactly once.

## What the source cites

The source's citations are the book's assumptions. Do not prove what the source cites.

- Inventory every citation first, and every step called "standard", "well known" or
  "classical", with the exact statement the source uses.
- Each cited result is a heading with `(cited: Source, Item)` and no proof, stated exactly as the
  cited source states it, or as the specialization the source uses, never stronger. It is a
  parameter of the theorems that use it, never an axiom, and a passing check lists it.
- A book cites no Mathlib theorem by name, and imports no Mathlib module: the Almanac's chunks
  provide what it assumes.
- Never assume a library's proof of one of the source's own results.
- A conjecture the source's result depends on is a `Conjecture`, and the result says so in its
  statement. Where the source only gestures at a result, record a gap; do not invent a statement.
- Where the source cites one of its own later results, declare the source's key,
  `arta_book source Axler2024`, cite it as `(cited: Axler2024, Theorem 4.8)`, and discharge it
  where the book proves it: `Theorem 4.8 of Axler2024 is proved by zeros_le_degree`.
- Where a library proves the source's results, declare the library's versions by number with
  `arta_counterparts` in the book's namespace, in a file that every chapter imports. The check
  refuses a numbered theorem in that namespace whose proof's term names its own or a later counterpart,
  except for proofs in a nested namespace or marked `@[transcribes]`. It does not ask the proof inside a
  numbered definition, such as a `Proof of existence and uniqueness`, so compare that one yourself.

## A Lean source

When the source is a Lean library, declare it with `transcribing` and mark each result with the
library theorem it restates. Only on this route does the check compare each statement with the
library's and hold each proof to the library's order; source keys, citations and counterparts do
not. This book transcribes two results of Lean's list library and checks as it stands:

```arta-lean accept --prose-strict
import ArtaReader
import ArtaReader.Almanac.Sets

namespace Lists

arta_book transcribing Init.Data.List

open Arta.Almanac.Sets

@[transcribes List.length_cons]
Theorem 1.1 length_cons
  Let α be a set
  Let a ∈ α and as : List α
  Then (a :: as).length = as.length + 1
Proof
  By the definition of List.length, (a :: as).length = as.length + 1
    := rfl

@[transcribes List.length_singleton]
Theorem 1.2 length_singleton
  Let α be a set
  Let a ∈ α
  Then [a].length = 1
Proof
  By 1.1, [a].length = ([] : List α).length + 1
    := length_cons a []
  Hence [a].length = 1
    := this

end Lists
```

```text
Arta Lean · author file · book
…/Lists.lean: accepted — 3 sentences justified, proofs correspond to their text, standard axioms only
```

- **Same statement.** `@[transcribes R]` refuses a result whose statement is not `R`'s up to
  definitional equality. Binder style may differ (the library's `{a : α}` is the book's
  `Let a ∈ α`), and the book may be more universe-polymorphic. Stating `length_cons` as
  `(a :: as).length = 1 + as.length` is refused with ``line 10: `Lists.length_cons` does not
  state `List.length_cons`: its statement … is not the library's …``. Restate the library's
  result; never change it to fit a proof.
- **Earlier results only.** A transcription's proof may use only the library's results before
  the one it transcribes, and never that result itself: proving `length_reverse` by
  `List.length_reverse` is refused with "a transcription may assume only the results before the
  one it transcribes". Cite the book's own earlier transcriptions by number, as `length_singleton`
  cites 1.1.
- **Library results only in transcriptions.** `transcribing L` admits `L`'s results only in the
  proofs of `@[transcribes]` results. Elsewhere the check refuses a proof whose term names them
  ("in a proof that transcribes nothing … cite the book's own transcription of it"), unless they
  come from a book or from one of Lean's logic modules, such as `Init.Data.Prod`. Those results
  are in scope in an unmarked proof too. A marked proof still has to keep the library's order.
- Do not transcribe Mathlib, ArtaReader or a library that contains the book itself. The check does
  not yet refuse every such tag.
- **Chunks of the project's own.** A transcription may import external chunks (the `arta-lean` skill
  says how, and that the user must consent). Three things are different here:
  - The first word of the chunk's module name may not be that of the library. For a book that says
    `transcribing Source.Basic`, or only marks a result `@[transcribes Source.right_zero]`, the
    chunk `Source.Chunks.Copy` is refused with any consent. Name it under the book's own library.
  - `arta_plumbing "…" sources c` in an external chunk does not let a proof take a theorem out of `c`
    if `c` is the library's. Transcribe the theorem instead.
  - The check does not see that a chunk, or a module that it imports, reuses the library's proof of
    the very result, or of a later one. So read each chunk and its imports for reused proofs, for its
    Lean setup and for rules that it gives to automation, and report what you found.
- Declare a library `mutual` block as one result with parts:
  `@[transcribes R₁ R₂]`, stating the conjunction of the block's theorems in order.

## Order of work

1. **Read and inventory**: numbered results with their numbers, proofs, citations and standing
   assumptions.
2. **Transcribe one representative proof first and show it** before scaling: a statement, a
   definition if the source uses one, and the proof's main sentence forms. Agree on conventions
   there.
3. **Skeleton.** Write the definitions, statements and every proof's sentences with their
   justifications open, under `set_option arta.phase "statements"`. Read it against the source
   before writing any justification: a weakened statement found now costs minutes. Include the
   junk-value pass: for each definition, `Choose` and statement, ask what Lean's total
   conventions admit that the source excludes. A hypothesis a degenerate witness satisfies makes
   a later claim unprovable; a conclusion that may hold only by its junk value certifies less
   than the source says.
4. **Justify**, leaves first. Never bend the text to fit existing code.
5. **Check**: remove the phase option, run `./arta-lean check FILE --json` until it is
   `accepted` with scope `book`, standard axioms only and no opt-outs, then
   `--prose-strict`. If the book has external chunks, the scope is `book (external chunks)`.
6. **Audit for unchecked mathematics.** No file of the book passes without it. Nothing that the
   reader relies on may be mathematics that Lean did not check. Every definition that a statement or
   a proof uses is a `Definition` or a `Define` sentence of the text, never a description in prose
   with the definition itself in plain Lean elsewhere, in the setup, in another file or in the source
   library. Where a statement must keep a library's own definition, the book's definition stands in
   the text, and a comparison proof shows that the two agree. Every formula that a page of
   `arta-lean render` prints reads back to its Lean term. Whatever else the text states without a
   check is marked as prose. `arta-lean check` does not make this audit, so have a reader who did not
   write the text, such as one from another model family, read it for this alone.
7. **Read the result against the source**, sentence by sentence: labels, omitted or added
   steps, reasons, terminology and order. The check cannot see these.

## Acceptance

A transcription is done when its check passes as above and it reads like the source. It is not done
while any definition it uses stands only in prose, or anything else the reader relies on is unchecked
and unmarked. Report what was checked and what it showed; a partial transcription is reported as
partial. Use the check itself as the measure of progress, per section of the source, not counts of
files or commits.
