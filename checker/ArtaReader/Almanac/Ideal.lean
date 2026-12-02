import ArtaReader.Almanac.Ring
import Mathlib.RingTheory.Ideal.Defs


namespace Arta.Almanac.Ideal

arta_chunk

open Arta.Almanac.Ring

Throughout, let R be a commutative ring.

/-- Ideals are subsets of the book's ring, with its inherited operations. -/
Definition ring_ideal
  Let I ⊆ R.
  I is an ideal of R iff
    (0 : R) ∈ I ∧
    (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧
    (∀ a : R, ∀ b ∈ I, a ⋅ b ∈ I).

/-- A subset and its closure proof give a bundled Mathlib ideal. This is data, not a class,
so the conversion is explicit, just as for the ring-homomorphism adaptor. -/
def toMathlib (I : Set R) (hI : I is an ideal of R) : _root_.Ideal R :=
  { carrier := I
    zero_mem' := hI.1
    add_mem' := fun ha hb => hI.2.1 _ ha _ hb
    smul_mem' := hI.2.2 }

Theorem zero_mem
  Let I ⊆ R.
  Suppose I is an ideal of R.
  Then 0 ∈ I.
Proof
  Because I is an ideal of R, 0 ∈ I, as desired
    := (toMathlib I (‹I is an ideal of R›)).zero_mem

Theorem add_mem
  Let I ⊆ R.
  Suppose I is an ideal of R.
  Let a, b ∈ R.
  Suppose a ∈ I.
  Suppose b ∈ I.
  Then a + b ∈ I.
Proof
  Because a ∈ I ∧ b ∈ I,
      a + b ∈ I, since I is an ideal of R
    := (toMathlib I (‹I is an ideal of R›)).add_mem (‹a ∈ I ∧ b ∈ I›.1) (‹a ∈ I ∧ b ∈ I›.2)

Theorem mul_mem
  Let I ⊆ R.
  Suppose I is an ideal of R.
  Let a, b ∈ R.
  Suppose b ∈ I.
  Then a ⋅ b ∈ I.
Proof
  Because I is an ideal of R, a ⋅ b ∈ I, since b ∈ I
    := (toMathlib I (‹I is an ideal of R›)).mul_mem_left a (‹b ∈ I›)

Theorem neg_mem
  Let I ⊆ R.
  Suppose I is an ideal of R.
  Let a ∈ R.
  Suppose a ∈ I.
  Then -a ∈ I.
Proof
  Because I is an ideal of R, -a ∈ I, since a ∈ I
    := (toMathlib I (‹I is an ideal of R›)).neg_mem (‹a ∈ I›)

end Arta.Almanac.Ideal
