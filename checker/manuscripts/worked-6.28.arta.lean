Theorem 6.28 orthonormal_length_dim (orthonormal lists of the right length are orthonormal bases)
  Suppose V is finite-dimensional.
  Let m ∈ ℕ and e : Fin m → V.
  Suppose e is orthonormal.
  Suppose m = dim V.
  Then IsOrthonormalBasis V e.
Proof
  Remark: We have m = m := rfl
  By 6.25, e is linearly independent
    := orthonormal_linIndep ‹IsOrthonormal e›
  By 2.38, e is a basis of V
    := isBasis_of_linIndep ‹IsFiniteDimensional V›
      ‹m = dim V› ‹LinIndep e›
  The desired result follows
    := ⟨‹IsOrthonormal e›, this⟩
