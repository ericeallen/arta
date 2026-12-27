import ArtaReader

/-! A draft without justifications, each of whose parts ends in a remark on what is still to be shown. -/

namespace RemarkInADraft

arta_book

Theorem 2.4 parts (A remark in each part)
  Let m, n ∈ Nat
  Suppose m ≤ n
  Then the following hold:
    (a) m + 1 ≤ n + 1;
    (b) for every k ∈ Nat, if n ≤ k, then m ≤ k
Proof of (a)
  Then m + 1 ≤ n + 1, as desired -- gap: the successor keeps the order
Proof of (b)
  Let k ∈ Nat
  Suppose n ≤ k
  Then m ≤ k, as desired -- gap: the order is transitive

end RemarkInADraft
