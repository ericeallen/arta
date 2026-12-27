import ArtaReader

/-! A remark between the head of a part of a proof and the first sentence of the part. -/

namespace RemarkBeforeAPart

arta_book

Theorem 5.16 parts (A remark before each part)
  Let m, n ∈ Nat
  Suppose m ≤ n
  Then the following hold:
    (a) m + 1 ≤ n + 1;
    (b) for every k ∈ Nat, if n ≤ k, then m ≤ k
Proof of (a)
  -- Here we add 1 on both sides of `m ≤ n`.
  Then m + 1 ≤ n + 1, as desired
    := Nat.succ_le_succ ‹m ≤ n›
Proof of (b)
  /- Here the order is transitive. -/
  Let k ∈ Nat
  Suppose n ≤ k
  Then m ≤ k, as desired
    := Nat.le_trans ‹m ≤ n› ‹n ≤ k›

end RemarkBeforeAPart
