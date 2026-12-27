# 8 Checking

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. This chapter is not yet mechanized: the metatheory has no model of a check, and the
chapter is written by hand. It was checked against the public check, `arta check`, of the engine at
private commit e739a5fbb, and the footnotes record nearly all the differences found so far.*

A check decides one theorem. `arta check` reads the theorem's statement and a proof. It checks the
proof against this Definition, has the kernel replay the term the proof assembles, and reports
one record and one verdict. [Chapter 8, §8.1](#81-verdicts) gives the verdicts, [Chapter 8, §8.2](#82-the-request-and-the-stages) the
request and the stages of a check, [Chapter 8, §8.3](#83-the-record) the record, [Chapter 8, §8.4](#84-what-an-acceptance-rests-on) what an acceptance rests on,
and [Chapter 8, §8.5](#85-what-a-check-does-not-decide) what a check does not decide.

## 8.1 Verdicts

A check ends in exactly one of three verdicts, and its process status is the verdict's own.

| Verdict | Status | Meaning |
|---|---|---|
| accepted | 0 | The proof proves the theorem, and the kernel accepted its term. |
| refused | 1 | An input is defective: the request, the statement or the proof. |
| no verdict | 2 | The check could not decide. |

A refusal and no verdict differ in where the fault lies. A refusal is a judgment about the inputs:
the check observed a defect in one of them, and any conforming check that decides the same inputs
refuses them too. No verdict is a judgment about the check, and it says nothing about the inputs.
Its causes include an installed tool whose bytes differ from those recorded when it was installed,
an exhausted resource, a kernel answer that the check cannot read, an input that the implementation
does not support, and a fault in the engine itself. Three rules follow, in which the request counts
as an input. A check refuses only when it has observed a defect in an input. It accepts only when
the kernel has accepted. And a process that ends with any other status, or without its record, has
given no verdict.[^arta-lean]

An acceptance carries one of four qualifications, and its label shows which.

| Label | The acceptance holds |
|---|---|
| `accepted` | outright |
| `accepted, relative to these holes` | given the holes that the record lists |
| `accepted (statement book)` | for a theorem of a statement book |
| `accepted (modular), pending replay` | at the modular tier, until a replay decides |

A *hole* is a result that the proof depends on, directly or through other results, and that is not
yet proved: a theorem stated without a proof, or an obligation left open, in the theorem's own book
or in another. An acceptance relative to holes proves the theorem from them; it does not prove them.
A *statement book* states its results without proving them, so a theorem of one is accepted with
that qualification whatever holes it has. The *modular tier* accepts on a modular kernel check
instead of a full replay. Its label says that the replay is still to come, and when it comes, the
replay's verdict is the verdict of record.

A request may add `--require-unconditional`. A check that would then accept at the modular tier, or
with any holes, even in a statement book, refuses instead, at the stage unconditional
replay.[^qualified]

## 8.2 The request and the stages

A request names one statement and one proof:

```text
arta check STATEMENT [--theorem NAME] [--require-unconditional] (--proof FILE | --export FILE)
```

STATEMENT is a book's text, read as Chapter 7 reads a book. A proof given by `--proof` is proof
text, which this Definition checks. A proof given by `--export` is a kernel export of a proof term,
which the kernel replays and no rule of this Definition reads. The theorem checked is the one
theorem heading that the statement contains, or, given `--theorem`, the one of that name. No option
may be given twice.[^preview]

A check runs in stages, in a fixed order. Each stage takes what the stages before it produced; a
check that stops, stops in a stage, and its record names that stage.

| Stage | What it does |
|---|---|
| arguments | reads the request |
| installation | confirms that each installed tool is the one recorded when it was installed |
| statement input | reads the statement's bytes once; later stages read only this copy |
| statement shaping | reads the statement as a book, by Chapter 7 |
| target | selects the theorem |
| challenge | fixes the *challenge*: the theorem's statement, as the kernel will check it, with the declarations it rests on and its holes |
| statement display | renders the statement page from the fixed statement |
| proof input | reads the proof's bytes once |
| proof text | for proof text only: divides the text by Chapter 2, translates it by Chapter 6, derives it by Chapter 5 and exports the assembled term |
| kernel | replays the exported term against the challenge |
| statement page | publishes the statement page |
| unconditional replay | applies `--require-unconditional` |
| driver | (the check itself failed outside every stage) |

The order carries two guarantees. The challenge is fixed before the proof is read, so no proof can
change the theorem it is checked against. And each input is read once, so the bytes the stages check
are the bytes the record names.

Proof text without a derivation is refused at the stage proof text. A check may still replay the
term it assembled, so that its record reports the kernel's answer, but it refuses before the
statement page is published. The page has two editions, HTML and plain text. Each is written, read
back and compared with a fresh reading of the statement it displays, and the page becomes visible
only when both editions agree with the statement that the check fixed. A page that differs is no
verdict, since the page is the engine's own output. So a published page always shows the statement
that the kernel checked.

## 8.3 The record

A check prints one record, a JSON object on one line, on standard output, and ends with its
verdict's status. The record states:

1. the verdict, as its label (`verdict`) and status (`exitCode`), and for a check that stopped, the
   stage (`stage`), the cause (`cause`), and the place in an input at which the stage observed the
   defect, when it observed one (`occurrence`);[^occurrence]
2. the theorem (`target`), the tier requested and the tier achieved (`requestedTier`,
   `achievedTier`), whether its book is a statement book (`statementBook`), and what the acceptance
   assumes (`holes`, `conjectures`, `assumedImports`);
3. the statement and the proof, each with the digest of the bytes read (`inputs`), the digest of the
   challenge (`challengeObservedSha256`) and the export that the kernel replayed
   (`solution_export`);
4. the kernel's answer (`kernel`) and the rules' answer (`Arta rules`): pass, fail, or not checked,
   with the reason no proof text, for an export, or no completed derivation; and
5. the published editions (`pages`) and the installation that checked them (`installation`).

A fact the check had not reached when it stopped is `null`. The record and the status are the
check's interface for programs; the page is for people, and a program that reads a verdict from the
page is wrong.

## 8.4 What an acceptance rests on

An acceptance says two things: the kernel accepted a term whose type is the challenge, and, for
proof text, the text's translation by Chapter 6 has a derivation by Chapter 5. Four parts of the
check are trusted, each for something different.

1. *The kernel*, for the theorem. The check accepts only when the kernel accepts, so the truth of
   the theorem rests on the kernel, the host foundation it loads and the axioms it permits, and on
   nothing else in the check.[^kernel]
2. *The reader*, under the contract H6 of Chapter 4, for the challenge. The challenge is the
   reader's reading of the statement. H6 promises that the reading is well typed, not that it is the
   one the author meant. A misreading yields a challenge that the kernel checks faithfully and that
   is the wrong theorem.
3. *The checker of Chapter 5*, for the text. Under the hypotheses of Chapter 9, Theorem T1⁺ gives
   the assembled term its goal as its type in the verifier. The kernel checks the term independently
   and can refuse it (§9.4). The checker is trusted to establish that the text has a derivation.
   Theorem T2 then locates each typed subterm, accounts for reasons and bounds the uses of closers.
   A faulty checker could supply a term the kernel accepts for a text with no derivation.
   The check would then call a text a proof that this Definition refuses.
4. *The translation of Chapter 6*, for what each sentence says. The checker derives the core proof
   that the translation gives. A wrong translation proves, sentence by sentence, something other
   than what the text says, though its term may still prove the theorem.

The kernel is the only part on which the theorem's truth depends. The other three are trusted for
what links the text a person reads to the term the kernel checked: the reader for the statement, and
the checker and the translation for the proof.

## 8.5 What a check does not decide

A check decides that a proof proves the challenge. It does not decide the following.

1. *Statement fidelity*: whether the statement says what its source says. No rule can decide it. The
   statement page shows the statement, its reading and what it assumes, so that a person can. When a
   page's heading differs from the heading its source prints, as registered with the check, the page
   says that the heading is reworded and prints the source's form beside it.[^statement-page]
2. *The meant reading*: whether the reader's reading is the one the author meant. Chapter 4 states
   what H6 leaves open.
3. *The theorem's assumptions*: an acceptance relative to holes, or of a statement book, does not
   prove the holes or the book's other statements.
4. *Fidelity to a source's proof*: whether the proof follows the argument of the book or paper it
   transcribes. The check decides that the text is a proof, not whose proof it is.
5. *The library's definitions*: whether a host definition means what its name suggests. That is the
   host's mathematics, outside this Definition.
6. *Failure on fewer resources*: no verdict for an exhausted resource says nothing about the proof,
   and the same request with more resources may be accepted.

[^arta-lean]: Known nonconformance: Arta Lean calls the last two verdicts `defective` and
    `unsupported`, and has a fourth, `inconclusive`, with status 3, for a limit that it reaches or a
    fault of its own. It calls a book that rests on cited results plainly `accepted`, and lists
    them. It writes a record only with `--json`, and has no `--require-unconditional`. A book whose
    form it does not support, such as `Take x = t`, is `defective`. So is a statement that may hold
    only by a junk value, even a true one, such as `n - m = n - m + 0` over ℕ, where a difference
    stops at 0. Two parts of a statement that supply each other's condition are an exception
    ([known issues](../../checker/README.md#known-issues)): for x ≤ 2 it accepts
    `x - 1 = 0 ∨ x - 2 = 0`.

[^qualified]: Known nonconformance under [Chapter 8, §8.1](#81-verdicts). The engine at e739a5fbb checks only the
    theorems registered with its installation, all from Axler's book. No registered page has an
    import, a hole or a conjecture. The engine refuses a page that adds one. Chapter 7 permits all
    three, so a conforming check that cannot handle the addition gives no verdict. The engine
    completes every check by replay, and its only acceptance is `accepted`. The engine at 4b03e0464
    also refuses in some other cases that call for no verdict: a formula with ∃!, `if` or
    `there exists`; a page of more than 65,536 bytes; an export whose format is not 3.1.0; an export
    that one of its checkers declines; and an export that a full disk cut short.

[^preview]: Known nonconformance: the engine at e739a5fbb refuses `--proof` at the stage arguments,
    with the cause "proof text is not supported in this preview; use --export", and it checks only
    the theorems registered with its installation: it refuses any other theorem at the stage target,
    as unregistered. If the engine at 4b03e0464 cannot read that theorem's page, it gives no verdict
    instead. It also refuses a registered theorem under another number or title. For a registered
    theorem it takes the challenge from the registration, and it refuses a statement whose reading
    differs from the registered one. The engine at 4b03e0464 accepts an export only if the export
    holds every declaration of the registered challenge and of the kernel's foundation, used by the
    proof or not, each with the same record, and adds none under a reserved name, such as one that
    begins with `Corpus.Axler`. No export made from the published corpus passes, because the
    registration rests on an earlier version of Mathlib.

[^occurrence]: Known nonconformance: `occurrence` is always `null` in the records of the engine at
    4b03e0464. Where the reader knows the byte, `cause` gives it.

[^kernel]: At e739a5fbb the kernel is the installed `arta-kernel`. Con-agua checks every declaration
    of the export, and a verified checker, con-ron or, in the alternative profile, con-leche, checks
    the same bytes. A comparator checks the export's records against the challenge's, refuses
    `sorryAx`, `Lean.trustCompiler` and the reduction escape hatches, and, for proof text, checks
    that the assembled theorem reaches every sentence's justification. A disagreement between the
    checkers refuses. The foundation is 45 roots of the pinned Lean distribution, among them the
    three permitted axioms `propext`, `Classical.choice` and `Quot.sound`.

[^statement-page]: Known nonconformance: the page of the engine at 4b03e0464 shows no reading of the
    statement. Where the heading differs from the printed one, the page says that the kernel
    compared the two; the engine's reader compared them. The page prints the label of a part as the
    author wrote it, and nothing compares that label with the source's.
