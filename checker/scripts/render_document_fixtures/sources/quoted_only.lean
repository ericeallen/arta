import ArtaReader

/-! A definition and two theorems, both quoted: nothing on this page is proved. -/

namespace QuotedOnly

arta_book

Definition Pairs (pairs of numbers)
  Define Pairs = (Nat × Nat)

Theorem recalled (The first theorem) (cited: BookX, Line 5)
  Let n ∈ Nat
  Then n = n

Theorem recalled_too (The second theorem) (cited: BookY, Line 9)
  Let n ∈ Nat
  Then n + 0 = n

end QuotedOnly
