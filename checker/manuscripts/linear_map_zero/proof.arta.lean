Theorem 3.10 linear_map_zero (linear maps take 0 to 0)
  Let T be a linear map from V to W.
  Then T 0 = 0.
Proof
  Define z = T 0
  We have z = T (0 + 0)
    := rw [VectorSpace.additive_identity (F := F) (0 : V)]
  We have z = z + z
    := rw [LinearMap.additivity T 0 0, this]
  We have z + -z = (z + z) + -z
    := congrArg (fun y : W ↦ y + -z) this
  Hence T 0 = 0, as desired
    := rw [inverse_equation (F := F) (V := W), VectorSpace.associativity (F := F) (V := W), inverse_equation (F := F) (V := W), VectorSpace.additive_identity (F := F) (V := W), this.symm]
