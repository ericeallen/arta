# 2 Concrete syntax

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-FileCopyrightText: 2024 Sheldon Axler
SPDX-License-Identifier: CC-BY-4.0 AND CC-BY-NC-4.0
-->

*Normative. This chapter is not yet mechanized: the metatheory has no concrete syntax, and the
chapter is written by hand. Its rules for characters, tokens and the top level of a book were
checked against the engine's statement reader. Its rules for sentences and layout were checked
against Arta Lean's proof reader. Both readers are from private commit 31dd5d414
([Chapter 1, §1.4](1-introduction.md#14-sources-and-the-pinned-commits)). The footnotes record
nearly all the differences found so far.*

A book is a text, and this chapter says how a text divides into the sentences that Chapter 6
translates. Characters form tokens (Chapter 2, [§2.1](#21-characters) and [§2.2](#22-tokens)).
Tokens form sentences, and two lexical rules fix how a sentence may begin and end
([Chapter 2, §2.3](#23-where-a-sentence-begins-and-ends)). The indentation of lines groups sentences
into blocks ([Chapter 2, §2.4](#24-layout)). And [Chapter 2, §2.5](#25-the-core-sentences) gives
the grammar of the forms that translate most directly into the core sentences of Chapter 3.
Appendix A gives the full grammar, with every derived form of Chapter 6, and Chapter 7 the
structure of a book around its statements and proofs. The chapter has no judgments: a text has
the structure described here or it is refused.

## 2.1 Characters

A text is a sequence of Unicode scalar values encoded in UTF-8, and a text that is not valid UTF-8
is refused. It may begin with a byte order mark, which is not part of the text; a byte order mark
anywhere else is refused. Lines are separated by line feeds, and a carriage return may stand only
immediately before a line feed, where it belongs to the line break.

Some characters are refused wherever they occur, in comments as well, because each can make a
text display differently from the way it reads:

- the control characters other than tab, line feed and carriage return, that is, U+0000 to
  U+001F and U+007F to U+009F;
- the bidirectional controls U+061C, U+200E, U+200F, U+202A to U+202E and U+2066 to U+2069;
- the line and paragraph separators U+2028 and U+2029; and
- the default-ignorable code points of Unicode 16.0.0, such as the soft hyphen U+00AD and the
  zero-width joiner U+200D.[^characters]

Whitespace is the space, the tab and the line break. A comment counts as whitespace. `--` begins
a comment that runs to the end of its line, and `/-` begins one that runs to the matching `-/`,
possibly on a later line. Block comments nest, and a text that leaves one open is refused.

## 2.2 Tokens

Outside comments, a text is a sequence of tokens, with whitespace between two tokens wherever
they would otherwise read as one.[^spacing] A token is a word, a name, a numeral, a symbol or a
delimiter.

**Words.** The grammar spells some tokens out: the words that begin sentences, such as Let,
Suppose, Then and Hence, and the words within them, such as `such that` and `as desired`. Among
them the reserved words, including `let`, `suppose`, `then`, `the`, `such`, `that`, `for`,
`every`, `there` and `exists`, are words wherever they occur and in every capitalization, so no
name is spelled like one. Appendix A lists the reserved words.

**Names.** A name is a variable or a public name. A variable is one letter, Latin, Greek or from a
mathematical alphabet, followed by accents (x̄, x̂), at most three primes (x′) and subscript digits
and letters (x₁, xₙ), each optional, in that order. `x1` is refused, since it could mean x₁ or the
application x 1. A Greek letter is written as itself, never spelled out, so α and not alpha, and a
Greek or Cyrillic letter that looks like a Latin one is refused in favor of the Latin letter. A
public name, such as the theorem name zero_smul, joins with underscores parts of at least two
letters each, and contains a lowercase letter.[^spelling]

**Numerals and symbols.** A numeral is a run of decimal digits, such as 0 or 42, and a result is
cited by its number, such as 1.30 (Chapter 7). A numeral is never written with a bare trailing
point: 1. is refused, and is written 1. Each symbol has one spelling. The ASCII spellings <=, >=,
->, => and != are refused with the spelling to use instead, ≤, ≥, →, ↦ and ≠, and so are the middle
dot · (write ⋅) and the minus sign − (write -).[^numerals] `:=` begins a justification.

**Delimiters.** Delimiters come in pairs, among them ( ), [ ], { }, ⟨ ⟩, ⟪ ⟫, ⌊ ⌋, ⌈ ⌉ and ‹ ›,
and the bars | and ‖ stand on both sides of what they enclose. Appendix A lists every symbol and
delimiter. Which formula a sequence of tokens denotes is a question for the reader (Chapter 4).

## 2.3 Where a sentence begins and ends

Two lexical rules hold of every sentence, in a statement or in a proof.

**Every sentence begins with a word.** The first token of a sentence is a word: a lead, a reason,
the first word of a word formula such as For all, or the first word of another sentence form
([Chapter 2, §2.5](#25-the-core-sentences) and Appendix A). In particular, no sentence begins with a name.[^bare] For a real
number x, the sentence `x + 0 = x := ring` is refused, and `Then x + 0 = x := ring` is accepted. Nor
does a sentence begin with a numeral, a symbol or a delimiter. The rule lets a reader tell a
sentence from a formula by its first token. A claim that begins with a word formula, such as
`For all ε > 0, …` or `There exists x such that …`, already begins with a word, and [Chapter 6, §6.3](6-derived-forms.md#63-claims) requires
every other claim to begin with a lead or a reason. A subject that begins a sentence ([Chapter 6, §6.6](6-derived-forms.md#66-reasons)) must
therefore be a word: `This implies that φ` is a sentence, but `h implies that φ` is not, and is
written `By h, φ`. A part's label, such as (a), may stand before its first sentence on the same line
([Chapter 6, §6.13](6-derived-forms.md#613-parts-and-frames)); the label is not part of the sentence.

**No sentence ends with a period.** A statement concludes `Then T 0 = 0`, with no period after it,
and a claim in a proof ends with its justification. A sentence that ends with a period is refused,
in a statement as in a proof.[^period] Layout delimits sentences ([Chapter 2, §2.4](#24-layout)), so
none needs a terminator.

## 2.4 Layout

A *line of code* is a line that holds a token outside comments. A blank line, or one that holds
only whitespace and comments, plays no part in layout. The *column* of a line of code is the
number of characters before its first token, a tab counting as one.[^tabs]

**Sentences.** A sentence consists of its first line and the lines of code after it, up to the
first whose column is at most that of the first line, or to the end of the text. Everything
indented beneath a sentence's first line therefore belongs to the sentence: a formula's
continuation, a chain's later links, a justification, and the block the sentence opens. One form
that this edition does not define is laid out otherwise. In a structure definition of Arta Lean's
books, such as `A group is a set G together with …`, the line that begins `such that` may stand at
the column of the sentence's first line, and it still belongs to the sentence.[^suchthat-column]

**Blocks.** A block is a sequence of sentences whose first lines share one column, the block's
column. It ends before the first later line of code whose column is less than the block's, or at
the end of the text. The block that a sentence opens, such as the proof beneath `We claim that φ`,
consists of the sentence's lines after its own words, formulas and justification, and its column
is that of the first of them. A line whose column lies between the column of that block and the
column of the sentence that opened it belongs to no block, and the text is refused.

**Lines within a sentence.** A later line of a sentence that begins with `:=` begins a
justification, and in a chain a later line that begins with a relation begins the next link,
the line break that Chapter 6 writes ↵. Any other later line, before the sentence's block,
continues the formula or the words before it. A formula ends at the end of its sentence, before
`:=`, before a line that begins a link, or before a stop phrase, a fixed sequence of words such as
`as desired` or `a contradiction` (Appendix A). A period that ends a sentence is never read as part
of its formula, even after a numeral: `Suppose n = 2.` is refused, and `Suppose n = 2` is accepted.
A sentence's block comes after all its other lines.

**Top level.** In a book, a line of code at column zero begins an item, such as a theorem's heading,
`Proof` or `Proof of (ℓ)`, and the lines indented beneath it form the item's block; indented text
before the first item is refused.[^layout] Chapter 7 defines the items. The beginning of a book's proof of
Theorem 1.30 from Sheldon Axler's *Linear Algebra Done Right* (2024) shows the layout:

```text
Theorem 1.30 zero_smul (the number 0 times a vector)
  For all v ∈ V, 0 • v = 0
Proof
  Let v ∈ V
  We have 0 • v = (0 + 0) • v
                    := rw [ScalarField.additive_identity (0 : F)]
                = 0 • v + 0 • v
                    := VectorSpace.distributivity_over_scalars 0 0 v
```

The heading and `Proof` begin at column zero. The statement is one sentence at column 2, and the
proof's block begins with two sentences at that column. The second is a chain, whose lines at
deeper columns are its later link, which begins with =, and the two links' justifications.

## 2.5 The core sentences

The grammar below gives the concrete forms that translate most directly into the ten core sentence
forms of Chapter 3. Words and symbols stand for themselves, and the metavariables follow Chapter 3,
with c a citation, ℓ a label, n a result's number and π a pattern. As in Chapter 6, {p̄} is the
block beneath a sentence, and two spaces separate sentences of one block. Square brackets enclose an
optional part, except in κ[t₁, …, tₙ], where they are written.

```text
proof  ::=  Proof {p̄}
         |  Proof of (ℓ₁) {p̄₁}  …  Proof of (ℓₙ) {p̄ₙ}

s      ::=  L W φ [, and call this h] := j
         |  L We claim that φ [, and call this h] {p̄}
         |  Remark: L W φ := j
         |  L W It suffices to show that φ := j
         |  Let x₁, …, xₙ : τ
         |  Suppose φ [, and call this h]
         |  L W Choose x : τ such that φ [, and call this h] := j
         |  Take t
         |  Let x = t
         |  L W We consider the cases φ and ¬φ  Case φ {p̄₁}  Case ¬φ {p̄₂}
         |  We use induction on x [using E] [, for every y₁, …, yₘ]  Case π₁ {p̄₁}  …  Case πₘ {p̄ₘ}

c      ::=  x  |  n  |  (ℓ)  |  ‹φ›  |  this  |  the equation above  |  the induction hypothesis

j      ::=  κ  |  κ[t₁, …, tₙ]  |  f a₁ … aₙ  |  ⟨j₁, …, jₙ⟩  |  t
a      ::=  κ  |  κ[t₁, …, tₙ]  |  _  |  t
```

L is a lead and W a reason ([Chapter 6, §6.3](6-derived-forms.md#63-claims)). L is empty or a lead that asserts nothing, such as Then, Note
that or We have. W is empty, a consequence word such as Hence, a citation `By c₁, …, cₙ,`, or a
consequence word followed by a citation. In a justification κ is a closer and f a fact or a
result, and a citation c is resolved as [Chapter 6, §6.1](6-derived-forms.md#61-conventions) says.

A claim translates to a Have, or to a Show when it is the last sentence of its block ([Chapter 6, §6.3](6-derived-forms.md#63-claims)), and
`We claim that` to a Have whose obligation a block discharges. `Remark:` gives a Have in remark
mode, and `It suffices to show that` a Suffices. The two forms of Let give Let and LetDef, and
Suppose, Choose and Take give the core forms of those names, in some cases together with a
Suffices or a kept fact
([Chapter 6, §6.10](6-derived-forms.md#610-suppositions), [Chapter 6, §6.11](6-derived-forms.md#611-existentials)).
`Proof of` gives Split, and both case analyses give Cases.
Chapter 6 gives each translation with its side conditions, which also say which of these forms a
position admits: a closing claim takes no naming clause, for example.

[^characters]: Known nonconformance: Arta Lean's book reader also refuses a text that begins with a
    byte order mark, and neither of its readers gives a verdict on a text that is not valid UTF-8.
    Both read a block comment after the label in `Proof of (a)` as part of the label. The engine at
    4b03e0464 gives no verdict on a page that begins with a byte order mark.

[^spacing]: Known nonconformance: the page reader of the engine at 4b03e0464 looks for the words of
    a sentence with exact spacing. It refuses `Let u, v: V`, `Let u,v∈V`, and a second space after
    `Throughout,` or before `be`, and gives no verdict on a second space in `a vector space`. It
    divides a `Let` at each ` : `, also at one inside the type, so it refuses
    `Let e : Fin (m : ℕ) → V`.

[^spelling]: Known nonconformance: neither reader of Arta Lean enforces the lexicon's canonical
    identifier and Greek look-alike rules of this section and
    [Appendix A, §A.7](A-full-grammar.md#a7-symbols-and-delimiters). Although both readers check
    operator alternatives such as `<=`, `>=`, `->`, `=>`, `*` and `·` (the book reader under
    `arta.spelling` and the manuscript reader against the same spelling table), and their Lean
    parser refuses combining accents, the Unicode minus sign `−`, and Cyrillic look-alike letters,
    both readers accept identifier spellings that this Definition refuses, including ASCII
    apostrophe primes such as `w'`, spelled-out Greek names such as `alpha`, letter-and-digit
    names such as `x1`, Greek look-alike and variant letters such as `Α`, `ο` and `ϕ`, and
    multi-letter ordinary variable binders. The book reader also accepts names with a period, such
    as `Nat.add_comm`, and `x_def`, two kinds of name that this Definition uses and the rule above
    does not admit. Both readers also refuse names that this Definition allows: a prime written ′,
    as in x′, so that no primed name is in both languages; the accented letters x̄, x̂, x⃗, ȳ and ẋ;
    λ, Π and Σ; and the bold, italic, sans-serif and typewriter letters. The book reader accepts
    `=>` in a `match`. The engine at 4b03e0464 asks more of a public name than this section does.
    Each part must hold a lowercase letter, and may be neither a doubled letter nor the name of a
    Greek letter; and no part after the first may be `bar`, `hat`, `dot`, `vec`, `star`, `splat`,
    `prime`, `super` or `sub`. It applies the same rule to the label of a part, so it refuses
    `(ii)`, which it takes for 𝕚. Of the letters from a mathematical alphabet it knows about a
    third, and refuses 𝑣.

[^numerals]: Known nonconformance: both readers of Arta Lean also accept `0x1F`, `0b11`, `0o17` and
    `1_000`. The book reader also accepts `1.5`, `1e3`, the string `"a"`, the character `'a'`,
    `S \ T`, and the operations `!=`, `==`, `||` and `&&` on Booleans. And it accepts `n!` as the
    name of a variable, so `n! = 1` can stand on a page where n! is no factorial.

[^bare]: Known nonconformance: both readers of Arta Lean admit a statement conclusion written as a
    bare formula, without `Then`, so a statement sentence such as `x + 0 = x` may begin with a
    name; Arta Lean's book reader in fact forbids `Then` on a statement with no preamble and
    requires `Then` after a preamble. In proofs, Arta Lean's book reader also accepts a subject
    reason beginning with a name or result number, such as `h implies that n = 0`
    ([Chapter 6, §6.6](6-derived-forms.md#66-reasons)); Arta Lean's manuscript reader refuses
    subject reasons, and its proof grammar begins every sentence with a word.

[^period]: Known nonconformance: the engine requires a period at the end of each sentence of a
    statement page, and its 11 statement pages keep theirs. Its reader changes when work on the
    engine returns. Arta Lean through v0.4.1 also required a period at the end of a statement
    sentence. Arta Lean v0.4.2 refuses it, in books and in manuscripts, with the message it gives
    for a `Let`, a `Suppose` or a claim in a proof that ends with one: “Delete the final period. A
    sentence ends by layout.” Where the sentence ends with a numeral, as `Suppose n = 2.` does,
    Arta Lean v0.4.3 says instead “Delete the point, or write 2.0.” So a published theorem's heading
    has periods on the engine's page and none in Arta Lean's manuscript.
    [Updating an earlier book](../../checker/README.md#updating-a-book-from-v040-v041-or-v042)

[^suchthat-column]: Known nonconformance: Arta Lean's book reader also accepts a structure
    definition whose `such that` line stands to the left of the sentence's first line, at any column
    except zero. At column zero it refuses the definition, since a line there begins an item.

[^tabs]: Known nonconformance: both readers of Arta Lean read proofs with their host's lexer, which
    refuses a tab between tokens or in indentation. The engine at 4b03e0464 accepts a tab that
    indents a line. Where a tab stands between two words of a statement page, it gives no verdict.

[^layout]: Known nonconformance: Arta Lean's book reader wants each `:=` at the beginning of a line,
    so it refuses `Then x + 0 = x := ring` ([Chapter 2, §2.3](#23-where-a-sentence-begins-and-ends))
    on one line, which the manuscript reader accepts. Both readers refuse a line of a justification
    that does not begin to the right of its `:=`, a chain whose relations do not stand in one
    column, and a comment `/-- … -/` or `/-! … -/` inside a statement or a proof. The book reader
    also refuses a comment line of a justification that begins at the sentence's column or before
    it. Both accept a statement whose sentences stand in different columns or at column zero, an
    indented heading or `Proof`, and a proof in braces. Both read a statement that begins on its
    heading's line. The manuscript reader refuses `the induction hypothesis` with a line break
    between its words. The book reader refuses a line that continues the formula of
    `We claim that φ` and stands at the column of the block beneath it. It accepts two items on one
    line, as in `section section`. The engine at 4b03e0464 ends a sentence of a statement page at
    its period, whatever the columns of its lines. So it accepts a sentence that is deeper than the
    one before it, or that continues at its own column or to the left of it, and it accepts a
    heading that follows a comment on its line. It gives no verdict on a `Throughout` that continues
    on a second line.
