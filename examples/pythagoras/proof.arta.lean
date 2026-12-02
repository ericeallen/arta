Theorem 6.12 pythagoras (Pythagorean theorem)
  Let u, v ∈ V.
  Suppose u is orthogonal to v.
  Then ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2.
Proof
  We have ⟪u, v⟫ = 0
    := ‹IsOrthogonal u v›
  We have ⟪v, u⟫ = 0
    := rw [inner_conjugate_symmetry (F := F) (V := V), this, conjugate_zero (F := F)]
  We have ‖u + v‖ ^ 2 = ⟪u + v, u + v⟫
                        := norm_sq_eq_inner _
                      = (⟪u, u⟫ + ⟪u, v⟫) + (⟪v, u⟫ + ⟪v, v⟫)
                        := rw [inner_add_first (F := F) (V := V), (inner_basic (F := F) (V := V)).2.2.2.1, (inner_basic (F := F) (V := V)).2.2.2.1]
                      = ‖u‖ ^ 2 + ‖v‖ ^ 2
                        := simp only [‹⟪u, v⟫ = 0›, ‹⟪v, u⟫ = 0›, (norm_sq_eq_inner u).symm, (norm_sq_eq_inner v).symm, (fun a : F ↦ AddZeroClass.add_zero a), (fun a : F ↦ AddZeroClass.zero_add a)]
  Hence ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2, as desired
    := rw [(propext (real_cast_injective (F := F) (‖u + v‖ ^ 2) (‖u‖ ^ 2 + ‖v‖ ^ 2))).symm, real_cast_power (F := F) (‖u + v‖) 2, real_cast_sum (F := F) (‖u‖ ^ 2) (‖v‖ ^ 2), real_cast_power (F := F) (‖u‖) 2, real_cast_power (F := F) (‖v‖) 2, this]
