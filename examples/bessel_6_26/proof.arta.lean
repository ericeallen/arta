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
                    := rw [inner_sub_first v u (e k)]
                  = 0, as desired
                    := simp only [u, inner_orthonormal_combination (fun k ↦ ⟪v, e k⟫) k ‹IsOrthonormal e›, sub_self (⟪v, e k⟫)]
  Hence ⟪w, u⟫ = 0
    := simp only [u, inner_sum_second Finset.univ w (fun k ↦ ⟪v, e k⟫ • e k), (inner_basic (F := F) (V := V)).2.2.2.2, this, (fun a : F ↦ ScalarField.multiplicative_commutativity a (0 : F)), Arta.Almanac.RealOrComplex.zero_mul (F := F), sum_zero (A := F) (Finset.univ : Finset (Fin m)), @sum_equal (Fin m) F _]
  Hence ⟪u, w⟫ = 0
    := rw [inner_conjugate_symmetry (F := F) (V := V), this, conjugate_zero (F := F)]
  By 6.12, ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2
                     := rw [‹v = u + w›, pythagoras this]
                   ≥ ‖u‖ ^ 2
                     := nlinarith []
                   = ∑ k, ‖⟪v, e k⟫‖ ^ 2, as desired using 6.24
                     := norm_sq_orthonormal_combination ‹IsOrthonormal e› _
