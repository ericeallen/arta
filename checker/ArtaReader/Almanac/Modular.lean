import ArtaReader.Almanac.Primes
import ArtaReader.Almanac.Ring
import ArtaReader.Almanac.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace Arta.Almanac.Modular

arta_chunk

-- Preserve the modulus notation and negate exactly the corresponding congruence.
notation:50 a " ≢ " b " [MOD " n "]" => ¬ (a ≡ b [MOD n])
binder_predicate x " ≢ " y:term " [MOD " n:term "]" => `($x ≢ $y [MOD $n])
notation:50 a " ≢ " b " [ZMOD " n "]" => ¬ (a ≡ b [ZMOD n])
binder_predicate x " ≢ " y:term " [ZMOD " n:term "]" => `($x ≢ $y [ZMOD $n])
-- These too are read before their variable is bound: the latest macro is tried first.
attribute [macro Lean.«termSatisfies_binder_pred%__»] Bounds.readPredicateBefore

-- ZMod's cardinal-order imports can select another route to LT (Set X).
-- Admit this datum by name, without permitting extraction of its stored proofs.
arta_plumbing "set relations under additional order imports"
  ChainCompletePartialOrder.instOfCompleteLattice

open Arta.Almanac.Primes Arta.Almanac.Ring Arta.Almanac.Field

/-- The number system is shared: modulo zero, these are the integers. -/
Definition residues
  Let n ∈ ℕ
  Define residues n = ZMod n

Definition congruent
  Let a, b, n ∈ ℕ
  a is congruent to b modulo n iff a = (b : ZMod n)

Theorem residue_ring
  Let n ∈ ℕ
  Then (ZMod n), with the addition, negation, zero, multiplication and one,
    is a commutative ring
Proof
  Then (ZMod n), with the addition, negation, zero, multiplication and one,
      is a commutative ring, as desired
    := ⟨add_assoc, add_comm, zero_add, neg_add_cancel, mul_assoc, one_mul, mul_one,
      _root_.mul_add, add_mul, mul_comm⟩

Theorem prime_residue_field
  Let p ∈ ℕ
  Suppose p is a prime
  Then (ZMod p), with the addition, multiplication, negation, inversion, zero and one, is a field
Proof
  Because p is a prime, (ZMod p), with the addition, multiplication, negation, inversion, zero and one, is a field,
      as desired
    := ⟨add_assoc, zero_add, neg_add_cancel, mul_assoc, mul_comm, one_mul,
      (@ZMod.instField p ⟨(‹p is a prime›)⟩).mul_inv_cancel, ZMod.inv_zero p, _root_.mul_add,
      (@ZMod.instField p ⟨(‹p is a prime›)⟩).exists_pair_ne⟩

Theorem modulus_eq_zero
  Let n ∈ ℕ
  Then (n : ZMod n) = 0
Proof
  Then (n : ZMod n) = 0, as desired
    := ZMod.natCast_self n

Theorem cast_zero_iff
  Let a, n ∈ ℕ
  Then (a : ZMod n) = 0 ↔ n ∣ a
Proof
  Then (a : ZMod n) = 0 ↔ n ∣ a, as desired
    := ZMod.natCast_eq_zero_iff a n

Theorem congruent_iff_remainder
  Let a, b, n ∈ ℕ
  Suppose n ≠ 0
  Then a is congruent to b modulo n ↔ a % n = b % n
Proof
  Then a is congruent to b modulo n ↔ a % n = b % n, as desired
    := ZMod.natCast_eq_natCast_iff' a b n

end Arta.Almanac.Modular
