import ArtaReader

/-! Two theorems quoted from a book and two results proved here, one of them from a quoted theorem. -/

namespace QuotedAndProved

arta_book

Theorem 2.1 recalled (cited: BookX, Theorem 4.8)
  Let n ∈ Nat
  Then n = n

Theorem 2.2 rests
  Let n ∈ Nat
  Then n = n
Proof
  By 2.1, n = n, as desired
    := recalled n

Theorem 2.3 recalled_too (a sum with nothing) (cited: BookX, Theorem 4.9)
  Let n ∈ Nat
  Then n + 0 = n

Lemma 2.4 free
  Let n ∈ Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end QuotedAndProved
