Theorem 3.10 linear_map_zero (linear maps take 0 to 0)
  Let T be a linear map from V to W.
  Then T 0 = 0.
Proof
  Define z = T 0
  We have z = T (0 + 0)
    := by rw [VectorSpace.additive_identity (0 : V)]
  We have z = z + z
    := by rw [LinearMap.additivity T 0 0] at this; exact this
  We have z + -z = (z + z) + -z
    := congrArg (fun y : W ↦ y + -z) this
  Hence T 0 = 0, as desired
    := by rw [inverse_equation, VectorSpace.associativity, inverse_equation,
      VectorSpace.additive_identity] at this; exact this.symm
