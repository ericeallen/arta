# Readability rubric

Arta Lean can accept a text that does not read like mathematics. This rubric asks whether a text does. It judges the
sentences that a reader sees, headings and statements included, each up to its `:=`. The Lean after `:=` is not judged.

**How to answer.** Answer each question with *yes* or *no*. A question that does not apply is a *yes*. With a *no*, quote
the sentence and say in one line what is wrong with it. Without a sentence to quote, the answer is *yes*. A text passes
with at most one *no*.

**Who answers.** For a book file, `arta-lean check FILE --prose-strict` answers part 1. An indexed manuscript has no such
option (`arta-lean check FILE --theorem T`), so there a reader answers 1.2 to 1.5. A manuscript that states `False`, `⊥`,
`True` or `⊤` is refused, and so it meets 1.1 and 6.1 already. A reader answers parts 2 to 6 for both kinds of file.

The examples show sentences without their justifications. Each still needs one.

- [1. What the check answers](#1-what-the-check-answers)
- [2. The source](#2-the-source)
- [3. Notation](#3-notation)
- [4. Reasons](#4-reasons)
- [5. Steps and endings](#5-steps-and-endings)
- [6. The whole](#6-the-whole)

## 1. What the check answers

- **1.1** Is the text free of `False` and `⊥`? Say what is impossible, or end with `a contradiction`.
- **1.2** Does a sentence that only says that the desired result holds give its reason?
- **1.3** Are the hypotheses of every statement free of labels? A statement says `Suppose a < b`, not
  `Suppose a < b, and call this h`.
- **1.4** Is every notion that has a phrase written with its phrase?
- **1.5** Does no `By definition` hide a hypothesis? Write `Because p, q`, where p is the hypothesis.

An accepted file also meets four conditions that need no question. A fact with a name is cited by it in some sentence.
`Clearly` stands only on a step that a short inspection proves. `Hence`, `Thus`, `So` and `Therefore` use a fact stated
since the last new variable. `Similarly` repeats an earlier argument.

## 2. The source

These five questions are for a text that follows a book, a paper or an earlier proof. Without a source, all five are
*yes*.

- **2.1** Does each statement say what the source says, with the same hypotheses, the same quantifiers and the same
  conclusion? If it differs, the text says so, and does not leave the difference to be found.
- **2.2** Does the proof take the source's steps, in the source's order? You may add a step that the source leaves out.
  You may not replace a step that the source takes by a shorter one that a library offers.
- **2.3** Does each step do what the source's verb does? Where the source chooses, supposes, defines or claims, so does
  the text.
- **2.4** Is a result cited by the number or the name that the source gives it?
- **2.5** Do the objects keep the source's letters and symbols?

## 3. Notation

- **3.1** Is every notion written with the symbol or the words of its field, with no library name? Write `φ(q)`, not
  `q.totient`.
- **3.2** Is every property said in words? Write `f is continuous on S`, not `ContinuousOn f S`. No name in camel case or
  with underscores stands for a property.
- **3.3** Is the text free of inline functions and of `if … then … else`? A field that writes them, such as category
  theory or computer science, may. So may a text whose subject is a function too small to name. Otherwise speak of the
  expression, or name the function in a sentence and use the name.
- **3.4** Is every formula free of notes to the checker? The text states the condition that the check needs, as a book
  does.
- **3.5** Is the text free of type marks, coercions, named arguments and index sets that a book leaves out? Write
  `∑ k, a k`, not `∑ k : Fin n, ((a k : ℕ) : ℝ)`, and no `f (x := a)`.
- **3.6** Is the logic said in words where a book says it in words, and is `A ⊆ B` written for "every element of A is in
  B"? One `∀` or `→` in a short formula is fine. A line of nested arrows is not.
- **3.7** Is every sentence free of the machinery of proof terms, such as `‹p›`, `.1`, `.mp` and `.symm`?

## 4. Reasons

- **4.1** Is a short fact restated where it is used? Write `Because a = b, b = a`, not `By h, b = a`. A fact gets a name
  only if it is long, is cited often or from far away, or has a name in the source. The name then says what the fact is.
- **4.2** Is no result cited by a Lean name? Cite its number, or a name that the source uses. If a result has neither, its
  name stays in the justification. The sentence states the fact that gives the step, or gives no reason if the sentence
  before it is the reason.

  | Write | Not |
  | --- | --- |
  | `Because n ≠ 0, 0 < n` | `By Nat.pos_of_ne_zero, 0 < n` |
  | `Thus f = g`, after `We claim that ∀ x, f x = g x` | `By funext, f = g` |

  A manuscript has no `Because`. There, state the fact in a sentence of its own and begin the next one with `Hence`.
- **4.3** Does each step carry one reason, or the two that it really joins? A step that cites four facts is several steps,
  or it cites what a reader does not need.
- **4.4** Does a step that unfolds a definition say which one? Write `By the definition of D, D s = 0`, or the
  definition's number. `By definition` alone does not say.
- **4.5** Does `Clearly` stand only where the source writes it? A text with no source does without it. The same goes for
  `Of course`.
- **4.6** Can the reader follow a calculation? A chain shows its middle terms, one operation on each line, and no line
  needs a computation that the reader would have to do on paper.

## 5. Steps and endings

- **5.1** Is every choice, assumption, witness and induction made in a sentence? Nothing that the argument turns on
  happens only in the Lean.
- **5.2** Does every sentence say something new? None repeats the goal, the hypothesis or the sentence before it with only
  a word such as `Then` added. If a claim has a proof of one sentence in the same words, leave one of the two out.
- **5.3** Does `, as desired` stand only where the source writes it, or where the last sentence is not the goal in the
  goal's own words? It is right if the reader must unfold a definition to see that this was to be shown, and on the last
  of several parts. It says nothing in a proof of one sentence that repeats the theorem.
- **5.4** Is a split on p or not p written as a book writes it? If one of the two cases is a single sentence, write
  `If x = 0, then …` and then `Now suppose x ≠ 0`. If both take more, or there are three cases or more, announce them:
  `We consider the cases p and ¬ p`. A manuscript always announces them, because its check reads no other form.
- **5.5** Does an impossible case end in its contradiction, and can the reader see which two facts disagree? For example,
  `Hence 1 ≤ n ⋅ n, a contradiction` is clear after `Suppose n ⋅ n = 0`.
- **5.6** Can each lemma be read by itself? Its heading has a title in words or a number, and its statement makes sense to
  somebody who has not read the proof that uses it.

## 6. The whole

- **6.1** Is the text free of `True` and `⊤`? In a book file only a reader sees these.
- **6.2** Is every name given in a proof needed? A label that only the next sentence cites is not.
- **6.3** Read aloud from the first sentence to the last, would a book print every sentence? A sentence that was made
  worse to satisfy a question above is a *no* here.
