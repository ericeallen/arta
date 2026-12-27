import Corpus.Axler.Ch5A

/-!
# Constructs for the page's test

**What this is.** A comment with a table, a list item that wraps and `x ∈ ℕ`.

| Step | Lean lines |
|------|-----------:|
| 1 | one term |
| 2 | `20 + 13` |

* Step 1. A list item that wraps
  onto a second line in the source, with `n + 1`.
* Step 2. A short item.

The integers modulo `N` are `ℤ/Nℤ`, and a span the checker leaves as code: `1 − p⁻ˢ`.
-/

namespace PilotConstructs

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets

arta_book source Axler2024

-- Proved in the source; cited here by number.
Theorem 2.10 floorPower (A power of the integer part) (cited: Axler2024, Theorem 2.10)
  Let y ∈ ℝ and t ∈ ℕ
  Then ⌊y⌋₊ ^ t ≤ 2 ⋅ y ^ t

end PilotConstructs
