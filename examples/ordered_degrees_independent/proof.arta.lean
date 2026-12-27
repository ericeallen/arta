Theorem ordered_degrees_independent
  Let n ∈ ℕ and v : Fin (n + 1) → (F → F)
  Suppose ∀ i, (v i) has degree i.val
  Then v is linearly independent
Proof
  We claim that ∀ i : Fin (n + 1), ∃ a : Fin (n + 1) → F,
      a i ≠ 0 ∧ (∀ j, i.val < j.val → a j = 0) ∧
        ∀ z : F, v i z = ∑ j, a j ⋅ z ^ j.val, and call this representations
    Let i ∈ Fin (n + 1)
    Choose b : Fin (i.val + 1) → F such that
        b (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, b j ⋅ z ^ j.val
      := ‹∀ i, HasDegree (v i) i.val› i
    Define a = padFinite b (n + 1)
    By padFinite_value, a i = b (Fin.last i.val)
      := padFinite_value (a := b) (j := Fin.last i.val) rfl
    Hence a i ≠ 0
      := rw [this, ‹b (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, b j ⋅ z ^ j.val›.1]
    We claim that ∀ j : Fin (n + 1), i.val < j.val → a j = 0
      Let j ∈ Fin (n + 1)
      Suppose i.val < j.val
      By padFinite_zero, a j = 0
        := padFinite_zero (a := b) (i := j) (Nat.succ_le_of_lt this)
    We claim that ∀ z : F, v i z = ∑ j, a j ⋅ z ^ j.val
      Let z ∈ F
      By sum_padFinite, v i z = ∑ j, a j ⋅ z ^ j.val
        := rw [‹b (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, b j ⋅ z ^ j.val›.2 z, (sum_padFinite (a := b) (n := n + 1) (f := fun k ↦ z ^ k) (Nat.succ_le_of_lt i.isLt)).symm]
    Then ∃ a : Fin (n + 1) → F, a i ≠ 0 ∧
        (∀ j, i.val < j.val → a j = 0) ∧ ∀ z : F, v i z = ∑ j, a j ⋅ z ^ j.val
      := ⟨a, ‹a i ≠ 0›, ‹∀ j : Fin (n + 1), i.val < j.val → a j = 0›, this⟩
  For each i, choose A i : Fin (n + 1) → F such that
      (A i) i ≠ 0 ∧ (∀ j, i.val < j.val → (A i) j = 0) ∧
        ∀ z : F, v i z = ∑ j, (A i) j ⋅ z ^ j.val using representations
    := representations
  Let c ∈ Fin (n + 1) → F
  Suppose ∑ i, c i • v i = 0
  Define d = fun j : Fin (n + 1) ↦ ∑ i, c i ⋅ A i j
  We claim that ∀ z : F, (∑ j, d j ⋅ z ^ j.val) = 0
    Let z ∈ F
    We have (∑ i, c i • v i) z = 0
      := congrFun ‹∑ i, c i • v i = 0› z
    By sum_map, (∑ i, c i ⋅ v i z) = (∑ i, c i • v i) z
      := (sum_map Finset.univ (f := fun p : F → F ↦ p z)
        (fun i ↦ c i • v i) rfl (fun _ _ ↦ rfl)).symm
    Hence (∑ i, c i ⋅ v i z) = 0
      := this.trans ‹(∑ i, c i • v i) z = 0›
    We claim that ∀ i : Fin (n + 1), c i ⋅ v i z = c i ⋅ ∑ j, A i j ⋅ z ^ j.val
      Let i ∈ Fin (n + 1)
      Then c i ⋅ v i z = c i ⋅ ∑ j, A i j ⋅ z ^ j.val
        := rw [(‹∀ i, A i i ≠ 0 ∧ (∀ j, i.val < j.val → A i j = 0) ∧ ∀ z : F, v i z = ∑ j, A i j ⋅ z ^ j.val› i).2.2 z]
    By sum_equal, (∑ i, c i ⋅ ∑ j, A i j ⋅ z ^ j.val) = 0
      := rw [(sum_equal (S := Finset.univ) (fun i _ ↦ this i)).symm, ‹(∑ i, c i ⋅ v i z) = 0›]
    By weighted_sum_interchange,
        (∑ j, d j ⋅ z ^ j.val) = ∑ i, c i ⋅ ∑ j, A i j ⋅ z ^ j.val
      := (weighted_sum_interchange (c := c) (h := A) (v := fun j ↦ z ^ j.val)).symm
    Hence (∑ j, d j ⋅ z ^ j.val) = 0
      := this.trans ‹(∑ i, c i ⋅ ∑ j, A i j ⋅ z ^ j.val) = 0›
  By zero_polynomial_coefficients, ∀ j, d j = 0
    := zero_polynomial_coefficients (a := d) this
  We claim that ¬ ∃ i : Fin (n + 1), c i ≠ 0
    Suppose ∃ i : Fin (n + 1), c i ≠ 0
    Define nonzero = fun i : Fin (n + 1) ↦ c i ≠ 0
    Choose k ∈ Fin (n + 1) such that c k ≠ 0 ∧ ∀ i, c i ≠ 0 → i ≤ k
        using greatest_finite_index
      := greatest_finite_index (P := nonzero) ‹∃ i : Fin (n + 1), c i ≠ 0›
    We claim that ∀ i : Fin (n + 1), i ≠ k → c i ⋅ A i k = 0
      Let i ∈ Fin (n + 1)
      Suppose i ≠ k
      We consider the cases i.val < k.val and ¬ i.val < k.val
      Case i.val < k.val
        We have A i k = 0
          := (‹∀ i, A i i ≠ 0 ∧ (∀ j, i.val < j.val → A i j = 0) ∧
            ∀ z : F, v i z = ∑ j, A i j ⋅ z ^ j.val› i).2.1 k this
        Then c i ⋅ A i k = 0
          := simp only [this, MulZeroClass.mul_zero (c i)]
      Case ¬ i.val < k.val
        We claim that c i = 0
          Suppose for a contradiction that c i ≠ 0
          We have i ≤ k
            := ‹c k ≠ 0 ∧ ∀ i, c i ≠ 0 → i ≤ k›.2 i this
          We have i.val = k.val
            := omega [‹¬ i.val < k.val›, this]
          We have i = k
            := Fin.ext this
          This is a contradiction
        Then c i ⋅ A i k = 0
          := simp only [this, MulZeroClass.zero_mul (A i k)]
    By sum_at_single, d k = c k ⋅ A k k
      := sum_at_single (f := fun i ↦ c i ⋅ A i k) this
    We have c k ⋅ A k k = 0
      := rw [this.symm, ‹∀ j, d j = 0› k]
    By product_zero, c k = 0 ∨ A k k = 0
      := (product_zero (c k) (A k k)).mp this
    We consider the cases c k = 0 and A k k = 0
      := this
    Case c k = 0
      This is a contradiction
    Case A k k = 0
      But A k k ≠ 0, a contradiction
        := (‹∀ i, A i i ≠ 0 ∧ (∀ j, i.val < j.val → A i j = 0) ∧
          ∀ z : F, v i z = ∑ j, A i j ⋅ z ^ j.val› k).1
  Let i ∈ Fin (n + 1)
  Suppose for a contradiction that c i ≠ 0
  We have ∃ j : Fin (n + 1), c j ≠ 0
    := ⟨i, this⟩
  This is a contradiction
