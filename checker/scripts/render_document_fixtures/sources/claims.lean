import ArtaReader
import ArtaReader.Almanac.LeanLibrary.Nat

/-! Claims with a proof of their own: one inside another, with a comment and a calculation beside it, one in a case,
and one that has a label before it and a name after it. The proof of a direction is no claim. -/

namespace Claims

arta_book

Theorem 3.1 nested
  Let a, b, c ∈ Nat
  Suppose a ≤ b
  Suppose b ≤ c
  Then a + a ≤ c + c
Proof
  We claim that for all k ∈ Nat, a ≤ k → a + a ≤ k + k
    Let k ∈ Nat
    Suppose a ≤ k
    -- The larger summand first.
    We claim that a + k ≤ k + k
      Because a ≤ k, a + k ≤ k + k
        := Nat.add_le_add_right this k
    Then a + a ≤ a + k
                 := Nat.add_le_add_left ‹a ≤ k› a
               ≤ k + k
                 := this
  We have a ≤ c
    := Nat.le_trans ‹a ≤ b› ‹b ≤ c›
  Then a + a ≤ c + c, as desired
    := ‹∀ k, a ≤ k → a + a ≤ k + k› c this

Theorem 3.2 inACase
  Let n ∈ Nat
  Then n = 0 ∨ 1 ≤ n
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    We claim 0 = n
      Because n = 0, 0 = n
        := this.symm
    Then n = 0 ∨ 1 ≤ n, as desired
      := Or.inl this.symm
  Case n ≠ 0
    We have 1 ≤ n
      := Nat.pos_of_ne_zero ‹n ≠ 0›
    Then n = 0 ∨ 1 ≤ n, as desired
      := Or.inr this

Theorem 3.3 twoParts
  Let m, n ∈ Nat
  Suppose m ≤ n
  Then the following hold:
    (one step up) m + 1 ≤ n + 1;
    (b) m ≤ n + 1
Proof
  (one step up) We claim that for all k ∈ Nat, m + k ≤ n + k, and call this shifted
    Let k ∈ Nat
    Because m ≤ n, m + k ≤ n + k
      := Nat.add_le_add_right this k
  By shifted, m + 1 ≤ n + 1, as desired
    := shifted 1
  (b) Because m ≤ n, m ≤ n + 1, as desired
    := Nat.le_succ_of_le ‹m ≤ n›

Theorem 3.4 directions
  Let n ∈ Nat
  Then n = 0 ↔ n + n = 0
Proof
  First suppose n = 0
    Then n + n = 0, as desired
      := Nat.add_eq_zero_iff.mpr ⟨‹n = 0›, ‹n = 0›⟩
  Conversely, suppose n + n = 0
    Then n = 0, as desired
      := Nat.eq_zero_of_add_eq_zero_right ‹n + n = 0›

end Claims
