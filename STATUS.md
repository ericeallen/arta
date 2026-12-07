# The measured engine has no `arta check` yet.

X-2 measured engine commit `55db780156f009951e8d6adf223ec27d0931f120` on 2026-12-06.

The prototype is unchanged since v0.1.0, last replayed on 2026-12-06.

## Promised features

A feature is checked today when every witness passed at both the component and the public command.

| Feature | Status | Milestone | X-2 witnesses |
| --- | --- | --- | --- |
| Check mathematical exports for the eleven published theorems | refused until v0.3.0 | v0.3.0 | AXLER-ELEVEN-EXPORTS |
| Check the written proofs of the eleven published theorems | refused until v0.4.0 | v0.4.0 | AXLER-ELEVEN-WRITTEN |
| Read lists indexed from 1 and bounded product headers | refused until v0.4.0 | v0.4.0 | AXLER-LIST-INDICES AXLER-PRODUCT-HEADER |
| Read bracketed lists and matrices by rows | refused until v0.4.0 | v0.4.0 | AXLER-BRACKET-FORMS |
| Read textbook names with inferred field and space arguments | refused until v0.4.0 | v0.4.0 | AXLER-INFERRED-ARGUMENTS |
| Read scalar, vector and map products by juxtaposition | refused until v0.5.0 | v0.5.0 | AXLER-JUXTAPOSITION |
| Print parentheses around a function application raised to a power | refused until v0.5.0 | v0.5.0 | AXLER-APPLICATION-PAGE |
| Check reasons given by recall, restatement, inspection and definition | refused until v0.5.0 | v0.5.0 | PROSE-REASONS |
| Check inline links, aims and proof endings | refused until v0.5.0 | v0.5.0 | PROSE-LINKS |
| Read word quantifiers, set equality, absolute values and cases | refused until v0.6.0 | v0.6.0 | AXLER-TEXTBOOK-FORMULAS |
| Check grouped binders, choices and witnesses | refused until v0.6.0 | v0.6.0 | PROSE-BINDERS |
| Check cases, arithmetic and substitution | refused until v0.6.0 | v0.6.0 | PROSE-CASES |
| Check definitions by action or property, stated motives and proof replay | refused until v0.6.0 | v0.6.0 | PROSE-STRUCTURES |

## X-2 results (1725 cases)

The catalog includes 400 named cases and controls. The standalone suite has 105 submissions across 43 IDs.

| Layer | Passed | Partial | Pending | Failed |
| --- | ---: | ---: | ---: | ---: |
| Component | 73 | 96 | 1556 | 0 |
| Public command | 0 | 0 | 1725 | 0 |

## Known limits

The prototype checks the text of the eleven published proofs. Checking a mathematical export alone leaves the written sentences and their citations unchecked.

The Host laws are assumptions whose consistency is unproven. A permanent control closes each known route to False.
