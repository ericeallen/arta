import ArtaReader.Almanac.Naturals
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.NormNum.Prime


namespace Arta.Almanac.Primes

arta_chunk

Definition prime_number
  Let p ∈ ℕ.
  p is a prime iff Nat.Prime p.

Theorem two_is_prime
  2 is a prime.
Proof
  Then 2 is a prime, as desired
    := Nat.prime_two

Theorem prime_lower_bound
  Let p ∈ ℕ.
  Suppose p is a prime.
  Then 2 ≤ p.
Proof
  Because p is a prime, 2 ≤ p, as desired
    := (‹p is a prime›).two_le

Theorem prime_divides_product
  Let p, a, b ∈ ℕ.
  Suppose p is a prime.
  Then p ∣ a ⋅ b ↔ p ∣ a ∨ p ∣ b.
Proof
  Because p is a prime, p ∣ a ⋅ b ↔ p ∣ a ∨ p ∣ b, as desired
    := (‹p is a prime›).dvd_mul

Theorem arbitrarily_large_primes
  Let n ∈ ℕ.
  Then ∃ p : ℕ, n ≤ p ∧ p is a prime.
Proof
  Then ∃ p : ℕ, n ≤ p ∧ p is a prime, as desired
    := Nat.exists_infinite_primes n

-- Primality is decidable: `decide` evaluates
-- `Nat.Prime 97` by `Nat.decidablePrime`, and `norm_num` by its extension for primes, whose lemmas
-- this chunk vouches for. A book that does not import this chunk decides no primality.
arta_plumbing "primality is decidable" Nat.decidablePrime, Nat.decidablePrime'
arta_theory "primality of numerals"
  modules Mathlib.Tactic.NormNum.Prime

end Arta.Almanac.Primes
