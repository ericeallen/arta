---
name: arta-lean
description: Writes, checks and fixes proofs in Arta Lean, the Lean-embedded track of the Arta proof language (`import ArtaReader`, `arta_book`, sentences such as `Let`, `Suppose` and `Then … := …`), with `arta-lean check`. Use when writing a theorem and its proof, fixing a file that `arta-lean check` refuses, writing a new proof of an indexed theorem with `--theorem`, or reading an Arta Lean verdict or diagnostic.
---

# Writing and checking a proof in Arta Lean

Arta is a proof language in which the proof is the prose: each sentence states one step, and each
claim carries a Lean justification after `:=` on its own line. Arta Lean checks that Lean accepts
the proof and that the words are true of it: "Hence" uses a fact just established, "By 1.27" uses
1.27, ", as desired" closes the goal.

<!-- BEGIN ARTA TRACKS -->
Arta has two tracks. Arta Lean checks by running your file's Lean, so it is for authors you trust. The Arta engine
reads the text against a fixed grammar and runs none of the author's code, so it is safe for strangers' proofs.

- **Arta Lean** checks a file of theorems and proofs that you write, with `arta-lean check FILE`. It also checks a
  new proof of an indexed theorem, one whose statement has been reviewed, with `arta-lean check FILE --theorem T`.
  Arta Lean is for cooperative authors. Checking an author file runs its Lean code. Use only files you trust.
- **The Arta engine** checks an exported Lean proof of an indexed theorem against its statement page, with
  `arta check PAGE --theorem T --export FILE`. It checks no other theorems. It does not read written proofs yet.
<!-- END ARTA TRACKS -->

For the single-file examples below, run commands from the release's `checker/` directory as
`./arta-lean …`, after the build that its README describes. `./arta-lean doctor` says whether the
build is ready. A book of several files
is a Lake project of its own that requires `arta` (the README's section "A larger book" gives its
`lakefile.toml`). Build it there with `lake build`, then check each file from there with
`/path/to/arta/checker/arta-lean check MyBook/Chapter2.lean`.

## Choose the kind of file first

| You are asked to | Write | Check with |
| --- | --- | --- |
| Prove a theorem you or the user states | An author file: `import ArtaReader`, a namespace, `arta_book`, theorems with proofs | `./arta-lean check FILE --json` |
| Write a new proof of an indexed theorem, one whose statement has been reviewed (`./arta-lean theorems` lists them) | An indexed manuscript: the copied heading, `Proof`, and sentences only | `./arta-lean check FILE --theorem T --json` |
| Try an idea in a file that is not yet a book | A draft: an author file without `arta_book` | `./arta-lean check FILE --not-a-book --json`, whose scope is unchecked |

Never mix the two kinds. An indexed manuscript refuses `import`, `namespace`, tactic blocks and the
forms listed below that only author files accept. An author file's pass never says it proves an
indexed theorem.

## The loop

1. Start from a starter: `./arta-lean new FILE` for an author file, or
   `./arta-lean new FILE --theorem T` for an indexed manuscript. `new` never overwrites a file.
2. Write the statement first, then the proof one sentence per step, each claim followed by its
   justification on the next line, indented more deeply, beginning with `:=`.
3. Run the check with `--json` and read the record: `status` (`accepted`, `defective`,
   `unsupported` or `inconclusive`, exits 0 to 3), `scope`, `stages`, and each entry of `reasons`
   with its `code`, `message` and `span` (one-based lines, or `null` when the reason has no
   location). If stdout holds no record, no check finished, whatever the exit status: exit 2 is a
   command-line error, exit 3 a missing build or Lake, each explained on stderr, and exit 0 means
   that the file's own code ended the check. Fix that first; it says nothing about the proof.
4. Fix the first reason at its line, then check again. A later reason can be a consequence of an
   earlier one.
5. Stop only at `accepted`, with the scope the task needs (`book` for an author file,
   `selected theorem only` for a manuscript), a summary that says `standard axioms only` for an
   author file, and no opt-outs. `passes with opt-outs` or `scope unchecked` is not done.

`inconclusive` (exit 3) means the check could not complete. Report the reason and leave the
proof undecided. In both author files and indexed manuscripts, reaching Lean's heartbeat limit
gives scope `no verdict`, a failed `heartbeat-limit` stage and reason code `heartbeat-limit`.
The reason's `span` gives the source location when available. If a justification reaches the
limit, split the step into smaller sentences and keep the statement intact. Recursion depth
and time limits use `recursion-depth-limit` and `timeout`. An unavailable checker can give
`check-unavailable`.

## An author file

```lean
import ArtaReader

namespace FirstBook

arta_book

Theorem reflexive
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end FirstBook
```

- A book imports `ArtaReader`, its Almanac chunks (`ArtaReader.Almanac.…`) and other books. It
  never imports Mathlib directly, and each declaration may use only what its imports provide.
- A result the book cites without proving it has its citation in its heading and no proof:
  `Theorem identity (cited: Basics, Theorem 1)`. A book that transcribes a source names it:
  `arta_book source Axler2024`. Never prove a cited result, and never add an `axiom`: only Lean's
  standard axioms pass.
- A justification cites; the reasoning belongs in the text. It is one of:
  - a term that applies a result to stated facts and values (`identity n`, `(‹a = b›).symm`);
  - a tuple `⟨…⟩`;
  - a `fun` that passes a result's arguments;
  - `by` with citation steps (`rw [h]`, `simp [h]`, `exact t`, `unfold f`) and at most one
    closing tactic in Lean's syntax (`by linarith [h]`, `by omega`).

  The check requires each cited fact to occur in the justification's term.
- What a closing tactic needs:
  - `simp`, `simp_all`, `assumption` and `decide` are not procedures and need no chunk.
  - `omega`, `linarith`, `nlinarith`, `positivity`, `ring` and `norm_num` are registered
    procedures. Each needs the Almanac chunk that declares it, and the refusal names the chunk:
    `by omega` needs `import ArtaReader.Almanac.IntegerArithmetic`.
  - `gcongr` and `field_simp` are procedures too, but no shipped chunk declares them, so a book
    refuses them; only a `--not-a-book` draft accepts them. Cite the results the step uses
    instead.
- `cases`, `induction`, `by_cases`, `have`, `calc`, `intro`, `constructor` and `refine` are
  refused: write the step as a sentence.
- Author files also accept `Because p, q` and `Since p, q`, `, which implies that q`, `Take`
  with several witnesses and a justification, `We consider the cases of n` with `Case 0` and
  `Case m + 1`, `Similarly, q`, and `Without loss of generality` (which needs a Mathlib tactic, so
  the file is a draft).
- Define a notion, then use it in words. In `checker/Corpus/Axler/Ch3D.lean`, Definition 3.69 is
  the heading `Definition 3.69 Isomorphism (isomorphism)`, `Let` sentences for `V`, `W` and `T`,
  and the defining sentence `T is an isomorphism iff T is invertible`. Afterwards write
  `T is an isomorphism` in statements, in `Suppose`, `Choose … such that` and `By` sentences, and
  as the fact reference `‹T is an isomorphism›`; `T is not an isomorphism` needs no definition.
  - In a phrase `Definition`, `Let` introduces what the phrase is about, `Suppose` takes typeclass
    hypotheses only, and the defining sentence joins the phrase to its meaning with `iff` or
    `if and only if`, never a bare `if`.
  - `x is a N` also makes `N` a noun for `Let`, singular and plural: `Let a and b be bases`. A
    plural that only adds `s` needs nothing; give any other as one word,
    `v is a basis (plural bases) iff …`.
  - `attribute [local phrase "M is a commutative monoid"] CommMonoid` gives a phrase to a class or
    constant already in scope; each hole in the pattern must match the constant's parameter name
    (`M` for `CommMonoid` and `AddCommMonoid`). After it, `Let M be a commutative monoid` and
    `Suppose M is a commutative monoid` are statement sentences: `Let` introduces `M` itself,
    whereas `Suppose` needs the variable introduced first, as in
    `checker/ArtaReader/Almanac/FiniteFamilies.lean` (`variable {A B : Type*}` then
    `Throughout, suppose A is an additive commutative monoid`). Put a Lean command or a
    docstring between the attribute line and the next `Theorem` or `Definition` heading. It
    declares no plural.
  - Only author files accept `Definition`.
- `--prose-strict` makes the five prose findings errors: a visible `False`, a closing with no
  reason, a proof name in the text, a raw predicate where a phrase applies, and a
  `By definition` that hides a hypothesis. Use it before calling a file finished.

## An indexed manuscript

The file holds the heading that `new --theorem` copied, `Proof`, and the proof's sentences. The check
reads the heading against the reviewed theorem, has Lean's kernel check the proof built from the
sentences, and checks that the sentences reconstruct it. Only the theorem's reviewed interface is in
scope, never the theorem itself.

- A justification is a Lean term, a tuple `⟨…⟩`, or one of nine closers written without `by`,
  bare or with one bracketed list of terms: `rw [e₁, …]` (at least one), `simp only [e₁, …]`,
  `ring` (no facts), `linarith`, `nlinarith`, `norm_num` and `omega` (each bare or with
  `[e₁, …]`), `absurd [p, q]` (a proof of a proposition, then of its negation) and
  `trans [p₁, p₂, …]` (at least two). No `by` blocks, so an author file's `:= by omega` is
  `:= omega` here, and the reverse. Write `h.symm`, never `← h`.
- Accepted forms: single-group `Let`, `Define`, `Suppose`, `Suppose not`,
  `Suppose, for a contradiction, that φ`, `First suppose` / `Conversely, suppose`, claims and
  aligned chains, `We claim that`, `It suffices to show`, single-witness `Choose` and `Take`,
  `Adding t to both sides`, binary case splits, multipart proofs and induction.
- Refused: `Because`, `Since`, `, taking`, `, which implies`, several witnesses, several `Let`
  groups, constructor case splits, and a completion sentence after a sentence that already ends
  the proof.
- To cite a local definition in a contradiction, write `This contradicts x_def`.

## The rules behind most refusals

1. `:=` begins its own line, indented more deeply than its sentence.
2. Each symbol has one spelling: `→`, `↔`, `≤`, `≥`, `∧`, `∨`, `∀`, `∃`, `fun x ↦ …` and `⋅` for
   multiplication. `->`, `<=`, `/\`, `λ` and `*` are refused.
3. A chain's relations align under the first relation's column.
4. `Hence`, `Thus`, `Therefore` and `So` must use a fact established since the latest `Let`.
5. Every name a sentence gives a fact (`and call this h`) is cited by a later sentence, not only
   used inside a justification.
6. Never give a sentence a name that is already in scope. An indexed manuscript refuses it. An author
   file often does not, and then a later sentence can speak of the wrong object.
7. `By X, q` requires `X` to occur in the term that justifies `q`.
8. `, as desired` closes the current goal; a claim that does not state the goal cannot carry it.
9. In an indexed manuscript, formulas in sentences never mention `this`, `‹…›`, fact names,
   `True` or `False`. In an author file, `False` in the text is a prose finding.
10. `Take x = a` is for indexed manuscripts only, and needs a visible `∃ x` in the goal as written.
    In an author file, write `Take a`.
11. No sentence ends with a period, in a statement or in a proof. The check refuses one with
    “Delete the final period. A sentence ends by layout.” Statements written for v0.4.0 and v0.4.1
    ended with one. Delete only the periods that end statement sentences: keep decimal points, and
    write a decimal such as `1.` as `1.0`. One run need not report them all, so check again until
    the file is accepted. The Arta engine still requires the period on a statement page.

`./arta-lean explain FILE` summarizes the rules for an author file before checking it, and
`./arta-lean explain FILE --theorem T` those for an indexed manuscript: without `--theorem`, the
file is read as an author file. `./arta-lean vocabulary` lists every sentence form and reserved
word.

## What not to do

- Never edit the theorem's heading to make a manuscript pass, and never weaken a statement to make
  an author file pass. Report a statement you believe false.
- Never report a pass from the text output or from memory. Read the JSON record and the exit status
  of the last check of the final file.
- Never check a file whose Lean code you would not build: Arta Lean runs it.
