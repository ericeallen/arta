import ArtaReader

namespace ChainReason

arta_book

-- The reason's relation stands in the column of the links, right under the relation they continue.
Theorem 9.1 add_nothing
  Let m, k ∈ Nat
  Suppose k = 0
  Then m + k = m
Proof
  We have m + k = m + 0,
        since k = 0
                    := by rw [‹k = 0›]
                = m
                    := rfl

end ChainReason
