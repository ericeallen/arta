<!-- SPDX-FileCopyrightText: 2026 Eric Allen -->
<!-- SPDX-License-Identifier: CC-BY-4.0 -->

# Arta Lean v0.4.4 edition notice

The language edition is `arta-lean-4.36-layout`. Its Definition pin is `ce2dbe66d`.

This is still the edition of v0.4.2 and v0.4.3: its sentences keep their form. But the
Definition now says when a sentence that closes a goal needs no `Take` before it, and Arta Lean
refuses some texts that v0.4.3 accepted. The guide has
[a table of them](README.md#updating-a-book-from-v043), each with what to write instead.

- **The witness of a closing sentence** (§6.5). Where the statement or a claim writes the goal
  `there exists k ∈ ℕ such that n ≤ k`, and the statement or a sentence has introduced k,
  `Then n ≤ k, as desired` closes the goal without `Take k`. Every other witness needs its `Take`.
  v0.4.3 took any witness that it could find, so it also accepted `Then n ≤ n, as desired`. That is
  refused now: write `Take n` before it. Write the `Take` too where something else says that k
  exists: a definition, as it does for `T is diagonalizable`; a term that the text takes, or
  substitutes for a variable; a branch of an `if` or a `match`; or the premise of a supposition.
  Write it where only a case gives k, by its pattern, by a premise or by its rule. And write it
  where the proof binds k again: after `Without loss of generality`, in an induction `for every k`,
  in the cases of an n of which the type or the value of k speaks, and in a proof that `Similarly`
  repeats for another k. This holds for every ending that closes a goal, also for
  `, completing the proof` and `, proving that (b) implies (a)`. `lake build` and the editor refuse
  such a sentence in the same words as `arta-lean check`. For this reason 5.55 in
  [`Ch5D.lean`](Corpus/Axler/Ch5D.lean) and in
  [`Diagonalizable.lean`](Corpus/LinearAlgebraAndSequences/Diagonalizable.lean) now says
  `To prove that (a) holds, take n, v`.
- **A proof says no more than its text** (§6.12). In v0.4.3 a text could leave out a case of its
  proof. It could also claim something false, such as 3 = 4, where its proof does not use the
  claim. Arta Lean makes no such proof from a text: it takes Lean code that makes the proof in
  another way. v0.4.4 does not accept such a text. The check refuses a proof with a case that the
  text leaves out. Where a proof has any other step that the check does not know, it cannot tell
  whether the text leaves something out. So if it finds no defect elsewhere in the file, it gives
  no verdict, for the new reason `unknown-step`. We know of one kind of right text that gets none,
  and v0.4.3 refused it: a case of a number or of another value that begins with
  `Without loss of generality`.
  [The guide](README.md#what-is-refused-or-slow-though-it-is-right) says how to write it. If
  another text of yours gets no verdict for this reason, please report it.
- **What else the reason of a substitution says.** One reason can give several equations, as in
  `Substituting 0 for m and 0 for n := smallness ‹Small m n k›`. If it also says that k ≤ 5, a later
  step of v0.4.3 could use that without a word in the text. Now the text has to state it, as in
  `Then k ≤ 5 := (smallness ‹Small 0 0 k›).2.2`.
- **The rest of a list of cases** (§6.12). In the cases `n = 0 and n = 1 and n = 2`, `Case n = 1` of
  v0.4.3 could cite `n = 1 ∨ n = 2` as `h`, a name that no sentence gives. `By h` is refused there
  now. The case makes that claim from its own supposition, as in `Or.inl ‹n = 1›`.

It accepts two closing sentences that v0.4.3 refused.

- After a k with k > n, `Then k ≤ n + 2, as desired` closes the goal
  `there exists k > n such that k ≤ n + 2`: the text has said already that k > n.
- After an a, `Then there exists b ∈ ℕ such that a < b, as desired` closes the goal
  `there exist a, b ∈ ℕ such that a < b`.

A proof can be complete and still rest on an open result, one whose own proof holds `sorry`. The
certified check of v0.4.3 did not read the text of such a proof. It does now, with the statement
of the open result taken as given, so you can repair the text before that result is proved.
`arta-lean check` still refuses the file, and names the open results. A program that reads
`arta-lean dev certify --json` meets the new stage `relative` for such a proof, and the new field
`open_results` with every proof.

A page that `arta-lean render` makes now prints logic in words, as in “m > 0 and n > 0”, and a
thin blue line at its left marks the text that was checked. A comment inside a sentence stands
beside that line too, in gray italics, and is not checked. That changes how the page prints a
text, not what the text says or what is checked.

- **The page says what Arta checked,** where v0.4.3 named only Lean or a computer. “Lean source” and
  “Lean setup” are now “Arta source” and “Setup”.
- **A PDF** (`--pdf`) can be made with a TeX Live from before 2026 too. We tried Debian 13's.
- **Where the check of a chapter ends without a verdict,** `render` says so. v0.4.3 called the
  chapter refused.
- **With a notation table of your own,** a term takes parentheses beside another sign of its level,
  as in c + (x ⊔ u). For print, a row may use only commands that set mathematics.

When a process of a check ends and says nothing, as when Linux ends it because no memory is left,
the reason can now name the process and its status: “ended with status 137, possibly signal 9”. In
v0.4.3 the reason could break off where they belong.

To bring a book from v0.4.3 to v0.4.4, run `arta-lean check` on each of its files. Write each
`Take` that it asks for, and state what a later step used of a substitution's reason.

[Release record](RELEASE-RECORD-v0.4.4.md)
