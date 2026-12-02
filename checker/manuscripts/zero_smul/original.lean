Theorem 1.30 zero_smul (the number 0 times a vector)
  For all v ∈ V, 0 • v = 0.
Proof
  Let v ∈ V
  We have 0 • v = (0 + 0) • v
                    := by rw [ScalarField.additive_identity]
                = 0 • v + 0 • v
                    := VectorSpace.distributivity_over_scalars 0 0 v
  Adding (-(0 • v)) to both sides of the equation above gives
      0 • v + -(0 • v) = (0 • v + 0 • v) + -(0 • v)
    := this
  Hence 0 = 0 • v, as desired
    := by rw [inverse_equation, VectorSpace.associativity, inverse_equation, VectorSpace.additive_identity] at this; exact this
