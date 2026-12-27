<!-- SPDX-FileCopyrightText: 2026 Eric Allen -->
<!-- SPDX-License-Identifier: CC-BY-4.0 -->

# Arta Lean v0.4.3 edition notice

The language edition is `arta-lean-4.36-layout`. Its Definition pin is `0f7c0f972`.

This is still the edition of v0.4.2: its sentences keep their form, except a split on a claim
(§6.12). But the Definition now says more exactly what a text may not do, and Arta Lean
refuses some texts that v0.4.2 accepted. The guide has
[one table of them](README.md#updating-a-book-from-v040-v041-or-v042), each with what to write
instead. These are the rules behind it.

- **Each command of a file** (Definition §2.1 and §7.1). `arta-lean check` checks each command
  that it reads, names it in the verdict or refuses the file. It refuses a book that is empty
  or that nothing closes, a result outside the book's own namespace, a result proved in Lean
  above `arta_book`, whatever word declares it, `where`, `termination_by` or `decreasing_by`
  after an Arta proof, and a character that a page does not show, also in a comment. There is
  one exception: on a wrapped line, a longer registered wording of `Throughout` can absorb the
  next command ([known issue](README.md#write-it-so-that-it-means-what-you-mean)). So start
  each command on a line of its own.
- **The heading of an indexed manuscript.** It is the published one, with its kind, number,
  name and title, and with no convention added. Any other is refused.
- **Imports.** An import spells a module's name as the disk spells its file. So
  `import Shop.Leaf` is refused for `Shop/leaf.lean`, though a Mac's disk opens the file.
- **Fresh names** (§3.2). No sentence binds a name that is in scope. While a value aₙ is in
  scope, also written a_n, nothing binds a value n. This rule does not concern facts, so in a
  book `Let n ∈ ℕ` may follow a fact named claim_n. The check of an indexed manuscript does not
  make this exception: there `Let v ∈ V` is refused after a fact named claim_v, so give the
  fact another name. The repair is planned for v0.5.0. A binder inside a formula may take the
  name of a variable that an earlier sentence bound, with the two exceptions that the section
  gives. It cannot take the name of a definition that depends on a variable of a `Throughout`.
  A name from a `Throughout` stays in scope in every proof up to the end of its section
  (§7.2), also where the statement does not use it. So does a name that a `Definition` of the
  same file defines, while its namespace is open (Chapter 7, `[^definitions]`). For this reason
  [`F049Theorem11.lean`](Corpus/OpenAIMath/F049Theorem11.lean) now calls its residue classes x₀,
  y₀ and s₀.
- **Induction** (§6.12). Strong induction on an expression without a name, as in
  `We use strong induction on x + 0`, calls its value n. Beside a value aₙ it calls it m, so the
  first case there is `Case m = 0`.
- **Bounds** (§3.2). What a name ranges over is read before the name is bound. So
  `Let N ∈ {j : ℕ | j < N}` is refused: where the bound is read, N has no meaning yet.
- **Conclusions after a range or an `If`** (Chapter 6, `[^further-forms]`). After
  `We have 1 ≤ f x ∧ f x ≤ M for every x ∈ S`, or after `If x ∈ S, then 1 ≤ f x ∧ f x ≤ M`,
  the conclusion `so 1 ≤ M` is refused: it names no x, and S may be empty. After an `If`, a
  conclusion that ends in a contradiction is accepted without x: it refutes what the `If`
  supposes.
- **Cases** (§6.12). A split on a claim names both of its cases. So `We consider the cases of
  n = 0` is refused: write `We consider the cases n = 0 and n ≠ 0`, which needs no reason.
  The refusal prints the words for the formula at hand.
- **Numbers** (§2.2). A number does not end in a point: `1.` is refused. Write `1` or `1.0`.
- **The condition of an operation.** A theorem marked `@[junk_condition]` supplies a condition
  only in the words in which it states it, up to definitions marked `[reducible]` or
  `[instance_reducible]`, as an `abbrev` and an instance are. An ordinary definition stays folded.
  After `Define shifted x = x ^ 2 + 1`, the theorem `x ^ 2 + 1 ≠ 0` does not serve for
  `1 / shifted x`: state `shifted x ≠ 0`. A text that names the convention instead, as in `Then,
  under total real division, 1 / shifted x = 1 / shifted x`, is accepted, though v0.4.2 refused
  the convention there as one that covers nothing. The exception is a theorem for the domain
  that a book gives an application, such as “q is a polynomial” for q(T), which may need a
  definition unfolded.
- **A waiver in a formula.** `junk_ok "why" (x / 0)` covers only the place where it stands. If
  it stands in the statement, `x / 0` in a sentence of the proof is refused; v0.4.2 accepted
  that. `@[junk_ok "why"]` above the heading covers the statement and the proof.
- **One meaning for each sign** (Chapter 7, `[^definitions]`). No command and no formula
  gives a sign such as `+` a second meaning at a type where it has one, except in
  [two known cases](README.md#known-issues): one that differs only in the universe, and `+` on
  a field that is also supposed to be an algebra, where `a - b` is refused though v0.4.2
  accepted it. After a definition of
  `S(n)`, a text that writes `S(3)` has no variable S. An `instance` of a book is about a type
  or a class of the book's own, and is not `local`. These two rules exempt `SizeOf` and
  classes such as `Decidable` and `Fintype`. After `abbrev Pair := ℕ × ℕ`, Pair is a
  name of the library's type, not a type of the book's own. No text, a draft included, gives a
  cast for every type of a class, or another priority to an instance of the library.
- **The Lean setup** (Chapter 7, `[^definitions]`). A book may hold only the commands,
  attributes and options that the check lists. A draft may hold other commands and attributes
  if they leave the formulas alone, but no other option. Lean's option `diagnostics` is on the
  list. In both, a formula may not set an option, and a line may not set `maxRecDepth` or
  `synthInstance.maxHeartbeats` below Lean's default. A new option,
  `arta.comparisonHeartbeats`, bounds how long the check compares two formulas, among them two
  meanings of a sign. A file may raise it. Where two meanings are compared, a lower value has
  no effect.
- **Citations by number** (Chapter 7, `[^numbers]`). A citation is refused if two results in
  open scope have its number. Cite the one that you mean by its name.

Here are four other forms that now pass.

- **External chunks** (§7.4). A project can have chunks of its own. A book that imports one
  is accepted only with the reader's consent, and the verdict says what was not checked.
- **A condition on a `Let` in the proof of an indexed manuscript** (§6.8), as in
  `Let x ∈ ℝ be such that x > 0`. The Definition also lets a text leave out `be`, as both
  readers did already.
- **More in the range of a claim and in an `If`:** several names, each with a type, a set or
  a bound, and a condition, as in `Then a = b for all a, b ∈ ℕ such that (a, b) ∈ S` and
  `If m ∈ ℕ and n > m, then n > 0`. This is Arta Lean's own.
- **An induction that keeps a name from a `Throughout`** (§3.2). After `Throughout, let n ∈ ℕ`,
  an induction on n may have the case `Case n + 1`. v0.4.2 needed another letter there, as in
  `Case m + 1`.

One limit remains from v0.4.2: `arta-lean check` accepts no `Proof of termination`, so a
function has to be defined by a recursion that needs none.

As published through v0.4.2, the laws that Appendix C assumes of Lean contradicted one
another. They no longer do. No verdict rests on them.

To bring a book from v0.4.2 to v0.4.3, first build Arta Lean again, and then the book's own
project, [as the guide says](README.md#updating-a-book-from-v040-v041-or-v042). Then run
`arta-lean check` on each chapter, and repair what it refuses with the help of the guide's
table.

[Release record](RELEASE-RECORD-v0.4.3.md)
