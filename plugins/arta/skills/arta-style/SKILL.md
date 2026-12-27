---
name: arta-style
description: Chooses among the sentences that Arta accepts, so that a checked proof reads like mathematical prose and like its source. Use when writing, revising or reviewing an Arta proof for style, or when grading how one reads.
---

# Writing Arta that reads like mathematics

`arta-lean check` accepts many texts that no book would print. This skill says which of the accepted sentences to write.
The `arta-lean` skill covers the language and the check, and `arta-transcription` covers a text that follows a book or a
paper. If the source itself uses one of the accepted sentences, keep the source's.

Style never changes what a text says. Do not weaken a statement, leave out a condition or drop a step to make a sentence
shorter.

## One theorem, two texts

Arta Lean accepts both of these files, also with `--prose-strict`. The first reads like a program:

```arta-lean accept --prose-strict
import ArtaReader
import ArtaReader.Almanac.Calculation
import ArtaReader.Almanac.Reals

namespace Inverses

arta_book

open Arta.Almanac.Reals

Theorem exists_quasi_inverse
  Let x ∈ ℝ
  Then ∃ y : ℝ, x ⋅ y ⋅ x = x
Proof
  We consider the cases x = 0 and x ≠ 0
  Case x = 0
    Take 0
    By multiply_zero, x ⋅ 0 ⋅ x = x, as desired
      := by rw [multiply_zero, zero_multiply, ‹x = 0›]
  Case x ≠ 0
    Take 1 / x
    By divide_multiply, x ⋅ (1 / x) = 1, and call this h
      := by linarith [divide_multiply (a := 1) ‹x ≠ 0›]
    By h and one_multiply, x ⋅ (1 / x) ⋅ x = x, as desired
      := by rw [h, one_multiply]

end Inverses
```

The second reads like a page of a book:

```arta-lean accept --prose-strict
import ArtaReader
import ArtaReader.Almanac.Calculation
import ArtaReader.Almanac.Reals

namespace Inverses

arta_book

open Arta.Almanac.Reals

Theorem 1.1 generalized_inverse (every real number has a generalized inverse)
  Let x ∈ ℝ
  Then ∃ y : ℝ, x ⋅ y ⋅ x = x
Proof
  If x = 0, then ∃ y : ℝ, x ⋅ y ⋅ x = x
    := ⟨0, by nlinarith⟩
  Now suppose x ≠ 0
    := by inspection
    Take 1 / x
    Because x ≠ 0, x ⋅ (1 / x) = 1
      := by inspection
    Thus x ⋅ (1 / x) ⋅ x = x
      := by rw [this, one_multiply]

end Inverses
```

- The theorem has a number, by which others can cite it, and a title in words.
- The split is not announced, because one of its cases is a single sentence.
- `multiply_zero`, `divide_multiply` and `one_multiply` name results that a reader does not know. `Because x ≠ 0` states
  the fact that gives the step, and the names stay after `:=`.
- The label `h` served only the next sentence. `Thus` uses the fact just stated.
- Both `, as desired` are gone, because each of those sentences was the goal, word for word.

## The rules

1. **Reasons.** Cite a result by its number. If it has none, state the fact that gives the step, as in
   `Because n ≠ 0, 0 < n`. If the sentence before has just stated that fact, give no reason: after
   `We claim that ∀ x, f x = g x`, write `Thus f = g`, not `By funext, f = g`. Never cite a result by a Lean name.
2. **`, as desired`.** Write it where the source writes it, and where the last sentence is not the goal in the goal's own
   words. For example, a proof that v is orthogonal to U can end with `Hence ⟪u, v⟫ = 0, as desired`. If the last sentence
   is the goal, word for word, leave it out: the check does not need it. The check does ask for it where the sentence says
   the goal in other words, as `0 = x` for the goal `x = 0`.
3. **`Clearly`.** Write it only where the source does and the check accepts it. Never write it in a text of your own.
4. **Two cases, p and not p.** If one of them is a single sentence, begin with `If p, then …` and go on with
   `Now suppose ¬ p`, whose reason is `:= by inspection` and whose sentences stand below it, indented. If the check then
   says that the first sentence is not used, or if both cases take more than a sentence, announce them:
   `We consider the cases p and ¬ p`. Also announce three cases or more. The first case can be `x = 0` and the second
   `x ≠ 0`.
5. **Definitions.** A step that unfolds a definition names it, as in `By the definition of double, double 3 = 3 + 3`, or
   gives its number. `By definition` alone does not say which.
6. **Names of facts.** Restate a short fact where you use it. Give a fact a name only if it is long, is cited often or
   from far away, or has a name in the source.
7. **No Lean in a sentence.** Marks such as `‹p›`, `.symm` and `.1` belong after `:=`. Write a notion with the symbol or
   the words of its field: `φ(q)`, not `q.totient`, and `f is continuous on S`, not `ContinuousOn f S`. If the words do
   not exist yet, give them in a `Definition`.
8. **Calculations.** A chain shows its middle terms, one operation on each line.

An indexed manuscript reads fewer sentences. It has no `Because`: state the fact in a sentence of its own, and begin the
next one with `Hence`. It has no `Now suppose` for a second case: announce the cases.

## Order of work

1. Get the proof accepted first.
2. Read only its sentences, each up to its `:=`, from the first to the last. Mark each one that a book would not print.
3. Rewrite those sentences, and check again after each change. A new wording can need another justification.
4. Run `./arta-lean check FILE --prose-strict --json`. It turns five findings about the prose into errors.
5. Grade the text with [the rubric](references/rubric.md), and quote a sentence for each *no*.
6. Report the status of the last check, the grade and each *no* that is left.

## What not to do

- Never call a grade a result of the check. Beyond its five findings, the check does not judge how a text reads.
- Never change a published or accepted text for its style unless the user asks. Propose the new sentences.
- Never add `Clearly`, `obviously` or praise to a step to cover a reason that you do not have.
