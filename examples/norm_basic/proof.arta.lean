Theorem 6.9 norm_basic (basic properties of the norm)
  Let v ∈ V.
  Then the following hold:
    (a) ‖v‖ = 0 ↔ v = 0;
    (b) ∀ a : F, ‖a • v‖ = ‖a‖ ⋅ ‖v‖.
Proof of (a)
  We have 0 ≤ re ⟪v, v⟫
    := inner_self_nonnegative v
  We have ‖v‖ = 0 ↔ re ⟪v, v⟫ = 0
    := Arta.Almanac.Reals.square_root_zero this
  We have im ⟪v, v⟫ = 0
    := (InnerProductSpace.inner_product_laws.1 v).1
  Hence re ⟪v, v⟫ = ⟪v, v⟫
    := cast_real_part this
  Then ‖v‖ = 0 ↔ v = 0, as desired
    := (‹‖v‖ = 0 ↔ RCLike.re ⟪v, v⟫ = 0›).trans ((real_cast_eq_zero (F := F) (RCLike.re ⟪v, v⟫)).symm.trans (Eq.mpr (congrArg (fun z : F ↦ z = 0 ↔ v = 0) this) (inner_definite v)))
Proof of (b)
  Let a ∈ F
  We have ‖a • v‖ ^ 2 = ⟪a • v, a • v⟫
                        := norm_sq_eq_inner _
                      = a ⋅ ⟪v, a • v⟫
                        := inner_smul_first _ _ _
                      = a ⋅ star a ⋅ ⟪v, v⟫
                        := rw [(inner_basic (F := F) (V := V)).2.2.2.2, (mul_assoc a (star a) ⟪v, v⟫).symm]
                      = ‖a‖ ^ 2 ⋅ ‖v‖ ^ 2
                        := rw [multiply_conjugate (F := F), norm_sq_eq_inner (F := F) (V := V)]
  Hence ‖a • v‖ ^ 2 = ‖a‖ ^ 2 ⋅ ‖v‖ ^ 2
    := rw [(propext (real_cast_injective (F := F) (‖a • v‖ ^ 2) (‖a‖ ^ 2 ⋅ ‖v‖ ^ 2))).symm, real_cast_power (F := F), real_cast_product (F := F), real_cast_power (F := F), real_cast_power (F := F), this]
  We have 0 ≤ ‖a • v‖
    := norm_nonnegative (a • v)
  We have 0 ≤ ‖a‖ ⋅ ‖v‖
    := mul_nonneg (scalar_norm_nonnegative a) (norm_nonnegative v)
  Then ‖a • v‖ = ‖a‖ ⋅ ‖v‖, as desired
    := (Arta.Almanac.Reals.nonnegative_square_equality ‹0 ≤ ‖a • v‖› this).mp (Eq.trans ‹‖a • v‖ ^ 2 = ‖a‖ ^ 2 ⋅ ‖v‖ ^ 2› (mul_pow ‖a‖ ‖v‖ 2).symm)
