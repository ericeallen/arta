import ArtaReader

/-! Lean's own form of a numbered theorem reads these sentences to their end too, as binders and a type. The theorem is a
heading with its sentences all the same, as it is without a number. -/

namespace NumberedHeading

arta_book

Theorem 3.8 sample (a title)
  Let n : Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl

end NumberedHeading
