import ArtaReader

/-! A remark at the end of a part of a proof, in a part that is not the last as in the last one. -/

namespace RemarkInAPart

arta_book

Theorem 2.4 parts (A remark in each part)
  Let m, n ∈ Nat
  Suppose m ≤ n
  Then the following hold:
    (a) m + 1 ≤ n + 1;
    (b) for every k ∈ Nat, if n ≤ k, then m ≤ k
Proof of (a)
  Then m + 1 ≤ n + 1, as desired -- gap: the successor keeps the order
    := Nat.succ_le_succ ‹m ≤ n›
Proof of (b)
  Let k ∈ Nat
  Suppose n ≤ k
  Then m ≤ k, as desired -- gap: the order is transitive
    := Nat.le_trans ‹m ≤ n› ‹n ≤ k›

end RemarkInAPart
