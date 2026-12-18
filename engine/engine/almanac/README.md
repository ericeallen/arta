# Ch6A calling conventions

The Arta reader looks up a resolved name in the Almanac to learn which arguments
the book supplies and which the reader must infer. Lean 4.36 can export the same
type node for two constants with different calling conventions. For example,
these two declarations have the same kernel type.

| Name | Proposition argument | Decision argument | Result |
| --- | --- | --- | --- |
| `Decidable.decide` | `(p : Prop)` | `[self : Decidable p]` | `Bool` |
| `toBoolUsing` | `{p : Prop}` | `(d : Decidable p)` | `Bool` |

### Reader interface

The offline admission checker uses `ArtaEngine.CallingConvention.readDeclarations` to read the checked-in
JSON Lines file and `check` with a lookup into the verified kernel signature.
The check compares every domain and result recursively and rejects the whole
table on a mismatch. For a name in scope at the source position, call
`Table.require` and use the returned `Entry.type`. Its binder names and
visibility come from that name's row, including binders inside an argument
type. A missing row or kernel target is an error. An entry records the module
that introduced its spelling. The reader still applies its ordinary import,
namespace and declaration-order rules. [Checker](../../ArtaOffline/CallingConvention.lean)

The first line identifies `arta.almanac.names`, version 1. Each further line
declares a fully qualified spelling, its module, its canonical kernel target,
its universe arity and its type. The outer binders are in application order.
Each has a name, a domain and a visibility of `explicit`, `implicit`,
`strictImplicit` or `instance`. Domains and the result index the row's own
`terms` array. A compound term refers only to earlier terms. Inner Πs and
lambdas carry their own annotations. The encoding retains de Bruijn indices,
constant universe arguments, literals, let values and projection indices.
Universe parameters are numbered in declaration order. Names whose dotted
spelling would lose information use an array of string and numeric components.
[Name declarations](ch6a.names.jsonl)

### Where the names come from

The pilot covers Ch6A and its imports. The source inventory reads the public
declarations of registered books and Almanac chunks, their exported aliases,
constructors, fields, generated equations and operator names. It includes the
predicates of exported phrases, facts available for citation from core and
procedure-free theories, and the fixed host names for pilot formulas and
notation. Aliases keep their own spelling and point to the declared target.
Changes to this inventory produce a draft for review. The reader takes its
authority from the checked-in declarations. [Fixed host names](ch6a-host-names.txt) ·
Source inventory and audit (`validation/arta-engine/calling-conventions/Table.lean`)

### Verification

On Lean 4.36.0-rc1, all 11,862 spellings (11,813 targets and 49 aliases)
matched their native declarations. They covered all 15,637 mathematical name
uses in the compiler's source indices for the 20 Axler books. The ordinary
scope check accepted 624 declarations. The chapter-only export reproduced the
62,696,630 bytes from the native port. Port evidence (`validation/arta-engine/step0b/evidence.txt`)

The export rooted at all table targets contained 50,665 constants. Con-agua
accepted it, and verified con-ron accepted 48,787 declarations. The raw
outer binder visibility differed from the declared visibility for 127 spellings.
The two export orders in the regression fixture both recovered the original
conventions. Regression controls (`validation/arta-engine/calling-conventions/Controls.lean`)

The two commands in this section need `validation/arta-engine/calling-conventions/`,
and the pointer below needs `validation/arta-engine/step0b/README.md`; the public
repository includes neither, so they cannot run there.

From the repository root, with the pinned Lean toolchain on `PATH`, run

```bash
engine/gate.py lake -K oleanOnly env bash \
  validation/arta-engine/calling-conventions/check.sh --with-export
```

The basic check builds the chapter with warnings as errors, runs the ordinary
scope judgment on its books, tests both orders of the colliding declarations,
and checks the table against the original types and the books' source indices.
With `--with-export` it also exports every table target, runs con-agua and
verified con-ron, and compares every row with that inert export. Set
`CON_AGUA` to the step 0 checker if it is outside the default location.
The native chapter-only export and its heading checks have their own
reproduction command. Native chapter checks (`validation/arta-engine/step0b/README.md`)

To review a source change, generate a separate draft and compare it with the
checked-in table.

```bash
engine/gate.py lake -K oleanOnly env lean --run \
  validation/arta-engine/calling-conventions/Table.lean draft .cache/ch6a-draft.jsonl
diff -u engine/almanac/ch6a.names.jsonl .cache/ch6a-draft.jsonl
```
