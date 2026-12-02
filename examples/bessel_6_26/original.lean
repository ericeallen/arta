Theorem 6.26 bessel (Bessel’s inequality)
  Let m ∈ ℕ and e : Fin m → V and v ∈ V.
  Suppose e is orthonormal.
  Then (∑ k, ‖⟪v, e k⟫‖ ^ 2) ≤ ‖v‖ ^ 2.
Proof
  Let u = ∑ k, ⟪v, e k⟫ • e k
  Let w = v - u
  We have v = u + w
    := (add_difference v u).symm
  We claim that ∀ k, ⟪w, e k⟫ = 0
    Let k ∈ Fin m
    Then ⟪w, e k⟫ = ⟪v, e k⟫ - ⟪u, e k⟫
                    := by simp only [w]; rw [inner_sub_first]
                  = 0, as desired
                    := by rw [inner_orthonormal_combination (fun k ↦ ⟪v, e k⟫) k ‹IsOrthonormal e›]; ring
  Hence ⟪w, u⟫ = 0
    := by simp only [u, inner_sum_second, inner_basic.2.2.2.2, this,
      ScalarField.multiplicative_commutativity _ (0 : F), Arta.Almanac.RealOrComplex.zero_mul, sum_zero]
  Hence ⟪u, w⟫ = 0
    := by rw [inner_conjugate_symmetry, this, conjugate_zero]
  By 6.12, ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2
                     := by rw [‹v = u + w›]; exact pythagoras this
                   ≥ ‖u‖ ^ 2
                     := by nlinarith
                   = ∑ k, ‖⟪v, e k⟫‖ ^ 2, as desired using 6.24
                     := norm_sq_orthonormal_combination ‹IsOrthonormal e› _
