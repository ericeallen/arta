import ArtaReader
import Mathlib.Data.Int.Notation

/-!
# Lean's library of ℤ

A theory chunk: Lean's own library of ℤ, as routine
facts. It declares no procedure; its lemmas join the scope of a book that imports it, and its `simp`
and `grind` lemmas join that book's automation. Lean's mathematics is not in ArtaReader's
core (decision 1): a book that does not import this chunk cannot cite or `simp` with it.

It brings Mathlib's notation ℤ for `Int` (`Mathlib.Data.Int.Notation`): a book imports no
Mathlib module itself, and would otherwise lack it.
-/

namespace Arta.Almanac.LeanLibrary.Int

arta_chunk

arta_theory "Lean's library of ℤ"
  modules Init.Data.Int

end Arta.Almanac.LeanLibrary.Int
