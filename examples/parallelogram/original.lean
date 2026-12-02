Theorem 6.21 parallelogram (parallelogram equality)
  Let u, v ∈ V.
  Then ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2).
Proof
  We have ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 =
                                      ⟪u + v, u + v⟫ + ⟪u - v, u - v⟫
                                      := by rw [norm_sq_eq_inner, norm_sq_eq_inner]
                                    = (⟪u, u⟫ + ⟪u, v⟫ + (⟪v, u⟫ + ⟪v, v⟫)) +
                                        ((⟪u, u⟫ - ⟪u, v⟫) - (⟪v, u⟫ - ⟪v, v⟫))
                                      := by rw [inner_add_first, inner_basic.2.2.2.1, inner_basic.2.2.2.1,
                                        inner_sub_first, inner_sub_second, inner_sub_second]
                                    = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2)
                                      := by rw [norm_sq_eq_inner, norm_sq_eq_inner]; ring
  Hence ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2), as desired
    := (real_cast_injective (F := F) _ _).mp
      (by rw [real_cast_sum, real_cast_power, real_cast_power, real_cast_product,
        real_cast_sum, real_cast_power, real_cast_power, real_cast_two]; exact this)
