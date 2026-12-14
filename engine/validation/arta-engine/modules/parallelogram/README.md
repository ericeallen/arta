# Theorem 6.21 of Axler

`pilot.arta` is the standalone statement page for Axler's Theorem 6.21, the parallelogram equality. It contains lines 15, 17, 19, 316, 847–849 and 865 of `Corpus/Axler/Ch6A.lean`, including their line endings. The selected theorem is `Corpus.Axler.parallelogram`. The two standing noun forms are fixed data. The source shaper and the fresh page reader both take the 58 host signatures in `signatures.ndjson`. These signatures are extracted from the host before the theorem, and their wire stream omits even the selected theorem's name.

The challenge and solution come from a native export of Ch6A, whose header identifies Lean 4.36.0-rc1. They share the bytes in `golden-prefix.ndjson.xz`. Appending `challenge-tail.ndjson` to the decompressed prefix gives the challenge, and appending `solution-tail.ndjson` gives a solution that the replay kernels accept. Both streams contain 14,603 declarations.

## Staging the registered book

`arta check` reads the registered book from `.cache/public-check-book/`, one directory for each entry of `engine/runtime/book.json`. Run this from the checkout root:

```sh
python3 validation/arta-engine/modules/parallelogram/stage_book.py
```

The script copies each entry's reading signatures, interface, heading inventory, printed form and rows from `validation/arta-engine/modules/NAME/`, and checks each file against its SHA-256 in `engine/runtime/book.json`. For this entry it also writes `statement.arta`, a copy of `pilot.arta`, and `target.txt`, which names the theorem. It writes `challenge.ndjson` and `solution.ndjson` from the prefix and the tails, and checks the challenge against its pin. The staged book takes about 120 MB. With `--if-missing` the script keeps any file already staged and still checks the pinned ones. `--dest DIR` stages the book in another directory.

The other ten entries get no challenge here. The runtime reads a challenge only for the theorem a check selects, so this is the one registered theorem that a check can select from this checkout's files. With the book staged and the replay kernel built, the [runtime's check command](../../../../engine/runtime/README.md#running-it) checks `statement.arta` and `solution.ndjson`.

The other ten entries' challenges and exported proofs are not in this checkout. Each release carries the whole registered book as an asset, which the runtime README's [installation step](../../../../engine/runtime/README.md#installing-the-book) downloads, checks and unpacks. The producer that registers an entry, and its export inputs, are not published.
