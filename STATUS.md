# The engine provides `arta check`.

X-2 measured engine commit `74cbb60856955a52bb83331808254ead701765d4` on 2026-12-14.

Arta Lean is unchanged since v0.1.0, last replayed on 2026-12-14.

## Promised features

A feature is checked today when every witness passed at both the component and the public command.

| Feature | Status | Milestone | X-2 witnesses |
| --- | --- | --- | --- |
| Check mathematical exports for the eleven published theorems | checked today | v0.3.0 | AXLER-ELEVEN-EXPORTS |
| Check the written proofs of the eleven published theorems | refused until v0.6.0 | v0.6.0 | AXLER-ELEVEN-WRITTEN |

## X-2 results (1726 cases)

The catalog includes 401 named cases and controls. The standalone suite has 105 submissions across 43 IDs.

| Layer | Passed | Partial | Pending | Failed | Out of scope |
| --- | ---: | ---: | ---: | ---: | ---: |
| Component | 75 | 96 | 1555 | 0 | 0 |
| Public command | 15 | 0 | 0 | 0 | 1711 |

## Known limits

Arta Lean checks the text of the eleven published proofs. Checking a mathematical export alone leaves the written sentences and their citations unchecked.

The Host laws are assumptions whose consistency is unproven. A permanent control closes each known route to False.
