import ArtaReader
import ArtaReader.Almanac.LeanLibrary.Nat

namespace Forms

arta_book source Examples transcribing Init.Data.List

Theorem identity (cited: Basics, Theorem 1)
  Let n ∈ ℕ
  Then n = n

Theorem use_identity
  Let n ∈ ℕ
  Then n = n
Proof
  By identity, n = n, as desired
    := identity n

Theorem zero_or_positive
  Let n ∈ ℕ
  Then n = 0 ∨ 0 < n
Proof
  We consider the cases of n
  Case 0
    Then 0 = 0 ∨ 0 < 0, as desired
      := Or.inl rfl
  Case m + 1
    Then m + 1 = 0 ∨ 0 < m + 1, as desired
      := Or.inr (Nat.succ_pos m)

Theorem pair
  Let a, b ∈ ℕ
  Then a = a ∧ b = b
Proof
  We claim that a = a
    Then a = a, as desired
      := rfl
  Similarly, b = b
  Thus a = a ∧ b = b, as desired
    := ⟨‹a = a›, this⟩

Theorem positive_pair
  ∃ x > (0 : ℕ), ∃ y : ℕ, x = y
Proof
  Take 1, 1
    := Nat.one_pos
  Then 1 = 1, as desired
    := rfl

Theorem exchange
  Let a, b, c ∈ ℕ
  Suppose a = b and b = c
  Then c = a
Proof
  Because a = b, b = a
    := (‹a = b›).symm
  Since b = c, c = a, as desired
    := Eq.trans (‹b = c›).symm this

Theorem consequence
  Let a, b ∈ ℕ
  Suppose a = b
  Then b + 1 = a + 1
Proof
  We have b = a
    := (‹a = b›).symm
    which implies that b + 1 = a + 1, as desired
      := congrArg Nat.succ this

Theorem larger
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n < k
Proof
  Define k = n + 1
  Then n < k, as desired
    := Nat.lt_succ_self n

end Forms
