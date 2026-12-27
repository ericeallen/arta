<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-FileCopyrightText: 2024 Sheldon Axler
SPDX-License-Identifier: Apache-2.0 AND CC-BY-NC-4.0
-->

# The Architecture of Arta

Arta is a proof language in which the prose is the proof. An author writes a theorem and its proof as textbook
sentences, each claim carrying a Lean justification, and Arta checks both the mathematics and the argument's
structure. This document gives the system's shape in five diagrams: the layers a proof passes through, the two
tracks, the trust boundary, one run of the checker, and the plan by release.

## From sentence to kernel

A proof passes through four layers. The author writes the *surface language*, textbook sentences such as
`Let v ∈ V` and `Hence 0 = 0 • v`. Elaboration translates each sentence into the *core calculus*, a few proof
constructs (`Let`, `Have`, `Show`, `Suffices` and their kin) whose rules say what each sentence must establish and
which facts it must use. The checker assembles the core derivation into one closed Lean term, and Lean's kernel
checks that term against the theorem.

Keeping the layers apart is what lets Arta check the argument and not just the result. Each sentence becomes a known
subterm of the final proof, so the checker can confirm that a `Hence` really uses a fact of the argument before it and
that a cited result really appears. Diagram 1 follows Theorem 1.30 of Axler's *Linear Algebra Done Right*:

```text
Theorem 1.30 zero_smul (the number 0 times a vector)
  For all v ∈ V, 0 • v = 0
Proof
  Let v ∈ V
  We have 0 • v = (0 + 0) • v
                    := rw [ScalarField.additive_identity (0 : F)]
                = 0 • v + 0 • v
                    := VectorSpace.distributivity_over_scalars 0 0 v
  Adding (-(0 • v)) to both sides of the equation above gives
      0 • v + -(0 • v) = (0 • v + 0 • v) + -(0 • v)
    := this
  Hence 0 = 0 • v, as desired
    := rw [inverse_equation (F := F) (V := V), VectorSpace.associativity (F := F) (V := V),
           inverse_equation (F := F) (V := V), VectorSpace.additive_identity (F := F) (V := V), this]
```

Four sentences become nine core nodes, which assemble into one term. A sentence justified by a *closer*, a bounded
proof search such as `rw` or `ring`, is checked twice: once on its own, using only the facts it is allowed, and
again as part of the whole.

```mermaid
flowchart TD
    S["1. Surface language: 4 textbook sentences"]
    C["2. Core calculus: 9 proof nodes<br/>Let → Have (block of 3 steps) → Have → Have → Suffices → Show"]
    T["3. One closed Lean term"]
    K["4. Lean's kernel<br/>Each closer's witness, using only the facts it may use<br/>Then the whole term against ∀ v : V, 0 • v = 0"]
    S -->|"Elaboration &amp; reason extraction"| C
    C -->|"Rule checking &amp; term assembly"| T
    T -->|"Occurrence test &amp; kernel type check"| K
```

## Arta Lean and the Arta engine

Arta has two tracks, both in the public repository (Diagram 2). *Arta Lean* came first, to test the calculus on real
proofs. It runs inside Lean with Mathlib loaded. Its command, `arta-lean check`, checks two kinds of file: a book of an
author's own theorems, whose Lean it runs before checking each proof against its text, and a new proof of an indexed
theorem, which it reads as data against the theorem's reviewed heading. Because Lean code runs
while it checks, as it would under `lake build`, Arta Lean is safe only on files and books one would compile anyway.

*The Arta engine* is built for strangers' proofs: checking runs no book code at all. Its trusted part imports nothing
outside Lean's core: it reads formulas with its own fixed reader and treats every declaration and proof as inert data.
Mathlib's tactics run in a separate confined worker, and independent kernels check the final proof. The two tracks are
kept to one language: the engine reads any text Arta Lean accepts the same way, or refuses it for a stated reason, and
never reads it differently.

| | Arta Lean | The Arta engine |
| --- | --- | --- |
| Reading formulas | Inside Lean, with Mathlib loaded | A fixed reader over inert data |
| Running tactics | In-process | In a confined worker, results rechecked |
| Checking the proof | Lean's kernel, in-process | Two independent kernels |
| A book's code | Runs during checking | Never runs |
| Command | `arta-lean check FILE [--theorem T]` | `arta check PAGE --theorem T --export FILE` |

```mermaid
flowchart LR
    subgraph PUB["Public Arta repository"]
        direction TB
        P["Arta Lean (checker/)<br/>Lean + Mathlib, in-process<br/>Checks author books and<br/>new proofs of indexed theorems"]
        E["Examples (examples/)<br/>Published Axler proofs, HTML,<br/>checker records"]
        M["Metatheory (metatheory/)<br/>Soundness and outline theorems,<br/>mechanized in Lean"]
        ENG["The Arta engine (engine/)<br/>Trusted runtime with no<br/>external dependencies<br/>Checks exported proofs<br/>of the indexed theorems"]
        STAT["Status pages<br/>README, STATUS, ROADMAP"]
    end
    PRIV["Development repository<br/>engine source and tests"]
    PRIV -->|"release export"| ENG
    PRIV -->|"regression verdicts"| STAT
    P -->|"replays"| E
    M -->|"printed grammar &amp; rules"| P
    M -.->|"rule correspondence"| ENG
```

## The trust boundary

A bug in trusted code could make Arta accept a false proof; a bug in untrusted code cannot, because its output is
checked again. The engine keeps the large programs (Mathlib, its tactics, every book) outside the boundary.
Diagram 3 shows what is inside:

- **Startup** runs in a fixed environment and checks the tools and the book manifest against their pins.
- **The fixed reader** reads statements and headings. Books add notation only as declarative rows, never as macros,
  so no book can change how a formula reads.
- **The sealed core** owns every type that touches raw bytes, digests and kernel terms, charges each operation to a
  budget, and is the only path into Lean's kernel. Every build audits its source for forbidden constructs (macros,
  `unsafe`, `extern`, axioms), its imports, and the program it links.
- **The sentence rules** implement the core calculus.
- **`arta-kernel`** treats a proof as data, checks that it fills only the holes the statement leaves, and has two
  independent kernels check it.
- **Statement pages** print the checked theorem, then read the page back and require it to match what was checked.

Untrusted inputs cross the boundary only as inert bytes or a bounded message, and come back to be checked. The pinned
inputs sit beneath everything. The metatheory also assumes the *Host laws* of a verifier. Whether Lean satisfies them is
open. No verdict rests on them, because the kernels check every accepted proof.

```mermaid
flowchart TB
    subgraph UNTRUSTED["Untrusted inputs and producers (checked again inside)"]
        STMT["Submitted statement<br/>No Lean execution"]
        EXP["Submitted proof<br/>Lean export or written proof"]
        BOOK["Book notation rows<br/>Data only, no macros"]
        WORK["Confined closer worker<br/>Mathlib tactics<br/>Sandboxed, no files or network"]
    end

    subgraph TRUSTED["Trusted computing base"]
        LAUNCH["Startup<br/>Fixed environment, pins checked"]
        READER["Fixed reader<br/>Pure; no book code"]
        CORE["Sealed core &amp; rules<br/>Budgeted; only path to the kernel"]
        PAGE["Statement page<br/>Read back and matched before publishing"]
        KDRV["arta-kernel<br/>Proof as data; fills only the challenge's holes"]
        KERNELS["Independent kernels (sandboxed)<br/>con-agua + verified con-ron or con-leche"]
    end

    PINS["Pinned inputs &amp; Host laws<br/>Book manifest · Lean foundation · toolchains · Host laws (unproven for Lean)"]

    STMT -->|"inert UTF-8"| LAUNCH
    BOOK -->|"inert data"| READER
    LAUNCH --> READER
    READER --> CORE
    CORE <-->|"bounded message"| WORK
    CORE -->|"challenge"| KDRV
    EXP -->|"inert bytes"| KDRV
    PINS -.->|"trusted premises"| TRUSTED
    KDRV --> KERNELS
    KERNELS -->|"accepted"| PAGE
```

**Where the boundary is still weak.** The kernel proves that the proof proves *some* theorem; the reader decides
*which*. So the reader's faithfulness, that the theorem checked is the theorem the text states, is the gap that
matters. In v0.3.0 each published theorem is registered: its reading must match Lean's own statement of it exactly.
A theorem the user states, which the engine reads from v0.6.0, has no such anchor, so three remedies are planned:
reference statements written independently in Lean, a mechanized specification of reading, and checking each proof's
derivation against the metatheory's rules.

**Books are theories.** The engine is meant to be book-agnostic: a book defines its own notions, and Mathlib has no
special place. Today the reader still names about thirty notions from its first book, Axler's. In v0.7.0 those move
into each book's pinned data, and three books must then read with data changes only: Axler's, a Lean project's
statement of the Riemann hypothesis, and a small book with primitive notions of its own.

## One check, from invocation to verdict

`arta check` takes a statement and a proof (Diagram 4). It checks its own installation, reads the statement and
decides which theorem it names, and freezes that theorem as a challenge *before* reading a byte of the proof. Then
`arta-kernel` checks the proof against the challenge. Only after the kernel accepts does Arta publish the statement
page, read it back, and match it. Every run ends in one of three verdicts: *accepted*; *refused*, when the statement
or proof is wrong; or *no verdict*, when the installation, a resource limit or the engine fails.

v0.3.0 checks proofs exported from Lean, so the sentence rules do not yet run. v0.6.0 adds written proofs, checked
sentence by sentence with closers in the confined worker, and theorems the user states in a book's vocabulary.

```mermaid
flowchart TD
    START["arta check STATEMENT (--export FILE | --proof FILE [v0.6.0])"]
    INIT["1. Startup and pin check"]
    ROUTE{"2. Read the statement"}
    REG["Registered book theorem (v0.3.0)<br/>Must match the registered statement exactly"]
    AUTH["User-stated theorem (v0.6.0, planned)<br/>Emit the challenge, with domain obligations"]
    MODE{"3. Proof mode"}
    EXP["Lean export (v0.3.0)<br/>Sentence rules do not run"]
    WRIT["Written proof (v0.6.0, planned)<br/>Check every sentence and its reasons<br/>Run closers in the confined worker"]
    KERN["4. arta-kernel<br/>Two independent kernels check the frozen challenge"]
    PAGE["5. Publish the statement page<br/>Write, read back and match"]
    REC["6. Verdict<br/>0 accepted / 1 refused / 2 no verdict"]

    START --> INIT --> ROUTE
    ROUTE -->|"book page"| REG
    ROUTE -->|"author page (planned)"| AUTH
    REG --> MODE
    AUTH --> MODE
    MODE -->|"--export"| EXP --> KERN
    MODE -->|"--proof (planned)"| WRIT --> KERN
    KERN -->|"accepted"| PAGE --> REC
    KERN -->|"refused / no verdict"| REC
```

## The metatheory

The core calculus is mechanized in Lean over an abstract host theory, with two theorems. *Soundness*: every accepted
derivation assembles a term of the goal's type. *The outline theorem*: at every sentence, the term contains a subterm
proving that sentence's claim, every cited reason is used, and every closer stays within the facts it was allowed.
Both hold for a host and a signature that satisfy the hypotheses of the [core calculus](metatheory/README.md), which
builds an example of them. Whether Lean satisfies them [is open](metatheory/METATHEORY-LIMITS.md), so the kernel checks
each assembled term separately. Neither theorem covers the reader, the runtime or the kernels; those are what the trust
boundary covers.
[*The Definition of Arta*](docs/definition/1-introduction.md) states the language normatively, with its rules printed
from a later version of the metatheory, which is not published yet. That version distinguishes the source checker from
the verifier, where the calculus in `metatheory/` uses one host for both. Where the engine and the Definition disagree,
the Definition governs.

## Where the code is

At v0.2.0 the engine was about 55,000 lines. A third was on the path `arta check` uses in v0.3.0, and more than half of
that was the reader: parsing is the small part, and the rest is elaboration (names, notation, implicit arguments,
instances, coercions). Half served later releases, written ahead of the command that uses it; more than a fifth of the
whole was generated data, the almanac's tables of which arguments a book supplies. The last sixth was tests, controls
and tooling. The v0.3.0 snapshot is about 71,000 lines. It also publishes about 25,000 lines of controls and test cases,
and three compressed exports from Lean.
The [reading guide](engine/ArtaEngine/README.md) says what each part of the source does, and the order to read it in.

## Releases

The plan moves between the two tracks (Diagram 5). v0.3.0 brings the first of the already-written engine into use: the
spine that reads a statement and checks an exported proof. v0.4.0, the Arta Lean MVP, checks theorems you state
yourself. v0.4.1 clarifies the documentation. In v0.4.2, statement sentences in Arta Lean no longer end with a period;
the engine's statement pages keep theirs, and the release carries an engine fix. v0.4.3 adds book rendering, skills
for agents and books that bring chunks of their own. v0.4.4 prints logic in words, and refuses a text that leaves out a
case. In v0.5.0 the reader of books and its certificate agree with the Definition. In v0.5.1 the reader of manuscripts
does too, and one command checks both kinds of text. Authors can mark definitions taken from a source and print
the list of words a reader must know. Arta Lean still runs the file's Lean code, so use only files you trust.
In v0.5.2 Arta Lean itself checks what v0.4.3 asks the reader to inspect in a book's own chunks.
v0.5.3 imports the results of a compiled Lean development. Then v0.6.0 brings in most of
the rest of the engine: the sentence rules, closers, the full core and user-stated theorems. v0.7.0 makes books data.
Hardened Arta Lean follows v0.5.0 and has no release number yet; book notation and the sentence forms that v0.6.0 does
not read are also not yet scheduled. The [roadmap](ROADMAP.md) says what each release brings, and when it was tagged.

```mermaid
flowchart LR
    subgraph R3["v0.3.0 (Dec 14, 2026)<br/>The engine checks Lean proofs"]
        C3A["arta check: the indexed theorems"]
        C3B["Statement pages + readback"]
        C3C["Fixed reader (headings)"]
        C3D["Audited trusted runtime"]
        C3E["arta-kernel: 2 independent kernels"]
    end

    subgraph R4["v0.4.0<br/>The Arta Lean MVP"]
        C4A["arta-lean new + check"]
        C4B["Theorems you state yourself"]
        C4C["Skills for AI assistants"]
    end

    subgraph R43["v0.4.3<br/>Rendering your book and skills for agents"]
        C43A["arta-lean render (HTML pages)"]
        C43B["Style skill, generated references"]
    end

    subgraph R44["v0.4.4<br/>Logic in words, and no case left out"]
        C44A["Pages print logic in words"]
        C44B["A text that leaves out a case is refused"]
    end

    subgraph R5["v0.5.0<br/>The book reader and its certificate"]
        C5A["Both agree with the Definition"]
        C5B["One revision of the books"]
    end

    subgraph R51["v0.5.1<br/>Both readers and one check command"]
        C51A["The manuscript reader agrees with the Definition too"]
        C51B["Definitions marked as taken from a source"]
        C51C["A printed list of words the reader must know"]
    end

    subgraph R52["v0.5.2<br/>Arta Lean checks a book's own chunks"]
        C52A["Checks what v0.4.3 asks the reader to inspect"]
    end

    subgraph R53["v0.5.3<br/>Arta Lean imports Lean results"]
        C53A["arta-lean import"]
    end

    subgraph R6["v0.6.0<br/>The engine reads written proofs"]
        C6A["Sentence rules"]
        C6B["Closers + confined worker"]
        C6C["Full sealed core"]
        C6D["Almanac"]
        C6E["User-stated theorems"]
    end

    subgraph R7["v0.7.0<br/>Books as data"]
        C7A["Axler, the Riemann hypothesis, a book with its own notions"]
    end

    LATER["Not yet scheduled<br/>Hardened Arta Lean, book notation, remaining sentence forms"]

    R3 --> R4 --> R43 --> R44 --> R5 --> R51 --> R52 --> R53 --> R6 --> R7
    R7 -.-> LATER
```
