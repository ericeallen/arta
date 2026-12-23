<!-- SPDX-FileCopyrightText: 2026 Eric Allen -->
<!-- SPDX-License-Identifier: CC-BY-4.0 -->

# Arta Lean v0.4.2 edition notice

The language edition is `arta-lean-4.36-layout`. Its Definition pin is `70caea691`.

- `[^period]` (Definition §2.3). A statement sentence ends by layout, as a
  proof sentence already did. Arta Lean v0.3.x, v0.4.0 and v0.4.1 required a
  period at the end of each statement sentence; v0.4.2 refuses it at the
  period with “Delete the final period. A sentence ends by layout.” Nothing
  else in a sentence changes. A point inside a name or a number, as in
  `Nat.succ` or `1.5`, is not a sentence's period.

To bring an earlier book or manuscript to this edition, delete only the
periods that end statement sentences. Keep decimal points, and write a
decimal such as `1.` as `1.0`. Run `arta-lean check` again until the file
passes: the checker names only the first period in each statement, so a file
usually takes several runs. A command that deletes them all is planned for
v0.4.3.

The engine in this release is unchanged here: it still requires the period on
a statement page, and its 11 statement pages keep theirs.

## Where a command runs

v0.4.0 and v0.4.1 ran every command in `checker/`. From v0.4.2, run
`arta-lean check` from your book's Lake project, so that its chapters find
one another. Outside any project it still uses `checker/`, and
`arta-lean replay` always does.
Inside a project that does not require `arta`, a sound file is refused
([Known issues](README.md#known-issues)).

## Corpus conversion

Every published proof, the worked proof of Axler's Theorem 6.28, every book
and both starters lost their statement periods, and nothing else. The earlier
texts are kept unchanged at the tags `v0.4.0` (7709b9b) and `v0.4.1`
(3abdbf302), with their manifests and verdicts.

[Release record](RELEASE-RECORD-v0.4.2.md)
