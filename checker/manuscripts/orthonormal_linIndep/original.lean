Theorem 6.25 orthonormal_linIndep (orthonormal lists are linearly independent)
  Let m ∈ ℕ and e : Fin m → V.
  Suppose e is orthonormal.
  Then e is linearly independent.
Proof
  Let a ∈ Fin m → F
  Suppose ∑ k, a k • e k = 0
  By 6.24, ∑ k, ‖a k‖ ^ 2 = 0
    := by rw [← norm_sq_orthonormal_combination ‹IsOrthonormal e› a,
      this, (norm_basic 0).1.mpr rfl]; ring
  We claim that ∀ k, 0 ≤ ‖a k‖ ^ 2
    Let k ∈ Fin m
    Then 0 ≤ ‖a k‖ ^ 2
      := by positivity
  Hence ∀ k, ‖a k‖ ^ 2 = 0
    := (sum_zero_iff_real this).mp ‹∑ k, ‖a k‖ ^ 2 = 0›
  Let k ∈ Fin m
  We have ‖a k‖ = 0
    := by nlinarith [‹∀ k, ‖a k‖ ^ 2 = 0› k]
  Then a k = 0, as desired
    := (scalar_norm_zero _).mp this
