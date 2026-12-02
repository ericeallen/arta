import ArtaReader
import Mathlib.Data.Nat.Notation

/-!
# Lean's library of ℕ

A theory chunk: Lean's own library of ℕ, as routine
facts. It declares no procedure; its lemmas join the scope of a book that imports it, and its `simp`
and `grind` lemmas join that book's automation. Lean's mathematics is not in ArtaReader's
core (decision 1): a book that does not import this chunk cannot cite or `simp` with it.

It brings Mathlib's notation ℕ for `Nat` (`Mathlib.Data.Nat.Notation`): a book imports no
Mathlib module itself, and would otherwise lack it.
-/

namespace Arta.Almanac.LeanLibrary.Nat

arta_chunk

arta_theory "Lean's library of ℕ"
  modules Init.Data.Nat, Init.Data.NeZero

end Arta.Almanac.LeanLibrary.Nat
