import ArtaReader

/-! A conjecture, stated without a proof, and a result that supposes it. -/

namespace Supposed

arta_book

Conjecture 4.1 Guess (all numbers are zero)
  Let n ∈ Nat
  Then n = 0

Theorem 4.2 under_the_guess
  Suppose Guess
  Then 1 = 0
Proof
  Then 1 = 0, as desired
    := ‹Guess› 1

end Supposed
