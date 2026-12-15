import ArtaReader
import Mathlib.Tactic.WLOG

namespace Forms

Theorem zero_or_positive
  Let n ∈ Nat.
  Then n = 0 ∨ 0 < n.
Proof
  Without loss of generality, suppose n > 0
    := Or.inl (Nat.eq_zero_of_not_pos this)
  Then n = 0 ∨ 0 < n, as desired
    := Or.inr (by exact this)

end Forms
