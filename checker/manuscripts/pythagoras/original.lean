Theorem 6.12 pythagoras (Pythagorean theorem)
  Let u, v ∈ V.
  Suppose u is orthogonal to v.
  Then ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2.
Proof
  We have ⟪u, v⟫ = 0
    := ‹IsOrthogonal u v›
  We have ⟪v, u⟫ = 0
    := by rw [inner_conjugate_symmetry, this, conjugate_zero]
  We have ‖u + v‖ ^ 2 = ⟪u + v, u + v⟫
                        := norm_sq_eq_inner _
                      = (⟪u, u⟫ + ⟪u, v⟫) + (⟪v, u⟫ + ⟪v, v⟫)
                        := by rw [inner_add_first, inner_basic.2.2.2.1, inner_basic.2.2.2.1]
                      = ‖u‖ ^ 2 + ‖v‖ ^ 2
                        := by rw [‹⟪u, v⟫ = 0›, ‹⟪v, u⟫ = 0›, ← norm_sq_eq_inner, ← norm_sq_eq_inner]; ring
  Hence ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2, as desired
    := (real_cast_injective (F := F) _ _).mp
      (by rw [real_cast_power, real_cast_sum, real_cast_power, real_cast_power]; exact this)
