Theorem 1.30 zero_smul (the number 0 times a vector)
  For all v ∈ V, 0 • v = 0.
Proof
  Let v ∈ V
  We have 0 • v = (0 + 0) • v
                    := rw [ScalarField.additive_identity (0 : F)]
                = 0 • v + 0 • v
                    := VectorSpace.distributivity_over_scalars 0 0 v
  Adding (-(0 • v)) to both sides of the equation above gives
      0 • v + -(0 • v) = (0 • v + 0 • v) + -(0 • v)
    := this
  Hence 0 = 0 • v, as desired
    := rw [inverse_equation (F := F) (V := V), VectorSpace.associativity (F := F) (V := V), inverse_equation (F := F) (V := V), VectorSpace.additive_identity (F := F) (V := V), this]
