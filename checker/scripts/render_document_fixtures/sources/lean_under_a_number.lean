import ArtaReader

/-! A theorem's number is Arta's, and what stands after it can be Lean's alone. A book may hold no such theorem, so only a
draft shows one. -/

namespace LeanUnderANumber

arta_book

Theorem 5.55 plain (n : Nat) : n = n := rfl

Theorem 5.56 worded (n : Nat) : n = n
Proof
  Then n = n, as desired
    := rfl

end LeanUnderANumber
