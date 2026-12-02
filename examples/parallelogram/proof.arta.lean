Theorem 6.21 parallelogram (parallelogram equality)
  Let u, v ∈ V.
  Then ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2).
Proof
  We have ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 =
                                      ⟪u + v, u + v⟫ + ⟪u - v, u - v⟫
                                      := rw [norm_sq_eq_inner (F := F) (V := V) (u + v), norm_sq_eq_inner (F := F) (V := V) (u - v)]
                                    = (⟪u, u⟫ + ⟪u, v⟫ + (⟪v, u⟫ + ⟪v, v⟫)) +
                                        ((⟪u, u⟫ - ⟪u, v⟫) - (⟪v, u⟫ - ⟪v, v⟫))
                                      := rw [inner_add_first (F := F) (V := V), (inner_basic (F := F) (V := V)).2.2.2.1, (inner_basic (F := F) (V := V)).2.2.2.1, inner_sub_first (F := F) (V := V), inner_sub_second (F := F) (V := V), inner_sub_second (F := F) (V := V)]
                                    = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2)
                                      := rw [norm_sq_eq_inner (F := F) (V := V) u, norm_sq_eq_inner (F := F) (V := V) v, sub_eq_add_neg (⟪u, u⟫ - ⟪u, v⟫) (⟪v, u⟫ - ⟪v, v⟫), add_add_add_comm (⟪u, u⟫ + ⟪u, v⟫) (⟪v, u⟫ + ⟪v, v⟫) (⟪u, u⟫ - ⟪u, v⟫) (-(⟪v, u⟫ - ⟪v, v⟫)), (sub_eq_add_neg (⟪v, u⟫ + ⟪v, v⟫) (⟪v, u⟫ - ⟪v, v⟫)).symm, add_add_sub_cancel ⟪u, u⟫ ⟪u, u⟫ ⟪u, v⟫, add_sub_sub_cancel ⟪v, u⟫ ⟪v, v⟫ ⟪v, v⟫, add_add_add_comm ⟪u, u⟫ ⟪u, u⟫ ⟪v, v⟫ ⟪v, v⟫, (two_mul (⟪u, u⟫ + ⟪v, v⟫)).symm]
  Hence ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2), as desired
    := rw [(propext (real_cast_injective (F := F) (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) (2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2)))).symm, real_cast_sum (F := F), real_cast_power (F := F), real_cast_power (F := F), real_cast_product (F := F), real_cast_sum (F := F), real_cast_power (F := F), real_cast_power (F := F), real_cast_two (F := F), this]
