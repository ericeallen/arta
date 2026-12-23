# The engine provides `arta check`.

X-2 measured engine commit `4b03e04646d705da8bf4c44cec9570aea4ae468c` on 2026-12-23.

Arta Lean's latest release is v0.4.2. The Arta Lean sources in this checkout were last replayed on 2026-12-23.

## Promised features

A feature is checked today when every witness passed at both the component and the public command.

| Feature | Status | Milestone | X-2 witnesses |
| --- | --- | --- | --- |
| Check mathematical exports for the indexed theorems | checked today | v0.3.0 | AXLER-ELEVEN-EXPORTS |
| Check the written proofs of the indexed theorems | refused until v0.6.0 | v0.6.0 | AXLER-ELEVEN-WRITTEN |

## X-2 results (1726 cases)

The catalog includes 401 named cases and controls. The standalone suite has 105 submissions across 43 IDs.

| Layer | Passed | Partial | Pending | Failed | Out of scope |
| --- | ---: | ---: | ---: | ---: | ---: |
| Component | 75 | 96 | 1555 | 0 | 0 |
| Public command | 15 | 0 | 0 | 0 | 1711 |

## Known limits

Arta Lean checks author files and the text of every published proof, running the Lean code it checks. Checking a mathematical export alone leaves the written sentences and their citations unchecked.

The Host laws are assumptions about Lean. As published they contradict one another, and the repair is planned for v0.4.3. No verdict rests on them: a kernel checks every accepted proof.
