Theorem scalar_neg_smul
  Let a ∈ F and x ∈ V.
  Then (-a) • x = -(a • x).
Proof
  We have -a = (-1) ⋅ a
    := by ring
  Hence (-a) • x = ((-1) ⋅ a) • x
    := congrArg (fun b : F ↦ b • x) this
  We have ((-1) ⋅ a) • x = (-1) • (a • x)
    := VectorSpace.scalar_associativity (-1) a x
  By 1.32, (-a) • x = -(a • x), as desired
    := by rw [‹(-a) • x = ((-1 : F) ⋅ a) • x›, this, neg_one_smul]
