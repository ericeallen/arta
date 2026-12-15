import Corpus.Axler.Ch8A

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field
open Arta.Almanac.Order
open Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets
open scoped BigOperators Classical

namespace Corpus.Axler.TriangularMatrices

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.

Theorem product_triangular
  Let n ∈ ℕ.
  Let A, B ∈ Fin n → Fin n → F.
  Suppose A is upper triangular.
  Suppose B is upper triangular.
  Then (matrix_product A B) is upper triangular ∧ ∀ k, matrix_product A B k k = A k k ⋅ B k k.
Proof
  We claim that (matrix_product A B) is upper triangular
    Let i, j ∈ Fin n
    Suppose j < i
    We claim that ∀ k, A i k ⋅ B k j = 0
      Let k ∈ Fin n
      If k < i, then A i k ⋅ B k j = 0
        := by rw [‹upper_triangular_matrix A› i k this]; ring
      Now suppose ¬ k < i
        := by inspection
        We have j < k
          := by omega
        Then A i k ⋅ B k j = 0, as desired
          := by rw [‹upper_triangular_matrix B› k j this]; ring
    By sum_equal, matrix_product A B i j = ∑ k : Fin n, 0
      := sum_equal (S := Finset.univ) (fun k _ ↦ this k)
    By this and sum_zero, matrix_product A B i j = 0, as desired
      := by rw [this]; exact sum_zero Finset.univ
  We claim that ∀ j, matrix_product A B j j = A j j ⋅ B j j
    Let j ∈ Fin n
    We claim that ∀ k, k ≠ j → A j k ⋅ B k j = 0
      Let k ∈ Fin n
      Suppose k ≠ j
      If k < j, then A j k ⋅ B k j = 0
        := by rw [‹upper_triangular_matrix A› j k this]; ring
      Now suppose ¬ k < j
        := by inspection
        We have j < k
          := by omega
        Then A j k ⋅ B k j = 0, as desired
          := by rw [‹upper_triangular_matrix B› k j this]; ring
    By sum_only, matrix_product A B j j = A j j ⋅ B j j, as desired
      := sum_only (f := fun k ↦ A j k ⋅ B k j) this
  Then (matrix_product A B) is upper triangular ∧ ∀ k, matrix_product A B k k = A k k ⋅ B k k
    := ⟨‹upper_triangular_matrix (matrix_product A B)›, this⟩

Throughout, let V be a vector space over F.

Theorem power_triangular
  Let T be a linear map from V to V.
  Let n ∈ ℕ.
  Let v ∈ Fin n → V.
  Suppose v is a basis of V.
  Suppose (ℳ(T, v)) is upper triangular.
  Let m ∈ ℕ.
  Then (ℳ(T ^ m, v)) is upper triangular ∧ ∀ k, ℳ(T ^ m, v) k k = ℳ(T, v) k k ^ m.
Proof
  We use induction on m
  Case zero
    Define A = fun i j : Fin n ↦ if i = j then (1 : F) else 0
    By matrixOf_identity, ℳ(T ^ 0, v) = A
      := matrixOf_identity ‹IsBasis v Set.univ›
    We claim that (ℳ(T ^ 0, v)) is upper triangular
      Let i, j ∈ Fin n
      Suppose j < i
      We have i ≠ j
        := by omega
      Then ℳ(T ^ 0, v) i j = 0, as desired
        := by simp only [‹ℳ(T ^ 0, v) = A›, A, ite_eq_right this]
    We claim that ∀ k, ℳ(T ^ 0, v) k k = ℳ(T, v) k k ^ 0
      Let k ∈ Fin n
      By scalar_power_zero, ℳ(T ^ 0, v) k k = ℳ(T, v) k k ^ 0, as desired
        := by simp only [‹ℳ(T ^ 0, v) = A›, A, ite_true, scalar_power_zero]
    Then (ℳ(T ^ 0, v)) is upper triangular ∧ ∀ k, ℳ(T ^ 0, v) k k = ℳ(T, v) k k ^ 0
      := ⟨‹upper_triangular_matrix ℳ(T ^ 0, v)›, this⟩
  Case succ m
    By opPower_successor, T ^ (m + 1) = T ⋅ (T ^ m)
      := opPower_successor T m
    By 3.43, ℳ(T ^ (m + 1), v) = matrix_product ℳ(T, v) ℳ(T ^ m, v)
      := by
        rw [this]
        exact matrixOf_comp (T ^ m) T ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› ‹IsBasis v Set.univ›
    By product_triangular and the induction hypothesis,
        (matrix_product ℳ(T, v) ℳ(T ^ m, v)) is upper triangular ∧
        ∀ k, matrix_product ℳ(T, v) ℳ(T ^ m, v) k k = ℳ(T, v) k k ⋅ ℳ(T ^ m, v) k k
      := product_triangular ‹upper_triangular_matrix ℳ(T, v)› ih.1
    We have (ℳ(T ^ (m + 1), v)) is upper triangular
      := by rw [‹ℳ(T ^ (m + 1), v) = matrix_product ℳ(T, v) ℳ(T ^ m, v)›]; exact this.1
    We claim that ∀ k, ℳ(T ^ (m + 1), v) k k = ℳ(T, v) k k ^ (m + 1)
      Let k ∈ Fin n
      By the induction hypothesis and scalar_power_successor,
          ℳ(T ^ (m + 1), v) k k = ℳ(T, v) k k ^ (m + 1), as desired
        := by
          rw [‹ℳ(T ^ (m + 1), v) = matrix_product ℳ(T, v) ℳ(T ^ m, v)›,
            (product_triangular ‹upper_triangular_matrix ℳ(T, v)› ih.1).2 k, ih.2 k,
            scalar_power_successor]
          ring
    Then (ℳ(T ^ (m + 1), v)) is upper triangular ∧
        ∀ k, ℳ(T ^ (m + 1), v) k k = ℳ(T, v) k k ^ (m + 1)
      := ⟨‹upper_triangular_matrix ℳ(T ^ (m + 1), v)›, this⟩

Theorem combination_difference
  Let n ∈ ℕ.
  Let v ∈ Fin n → V.
  Let a, b ∈ Fin n → F.
  Then (∑ k, (a k - b k) • v k) = (∑ k, a k • v k) - ∑ k, b k • v k.
Proof
  We claim that ∀ k, a k - b k = a k + -b k
    Let k ∈ Fin n
    Then a k - b k = a k + -b k, as desired
      := by ring
  We claim that ∀ k, (a k - b k) • v k = (a k + -b k) • v k
    Let k ∈ Fin n
    Then (a k - b k) • v k = (a k + -b k) • v k, as desired
      := by rw [‹∀ k, a k - b k = a k + -b k› k]
  By sum_equal, (∑ k, (a k - b k) • v k) = ∑ k, (a k + -b k) • v k
    := sum_equal (S := Finset.univ) (fun k _ ↦ this k)
  By combination_add and combination_neg,
      (∑ k, (a k - b k) • v k) = (∑ k, a k • v k) - ∑ k, b k • v k, as desired
    := by rw [this, combination_add v a (fun k ↦ -b k), combination_neg v b]; exact rfl

Theorem shift_matrix
  Let T be a linear map from V to V.
  Let n ∈ ℕ.
  Let v ∈ Fin n → V.
  Let a ∈ F.
  Suppose v is a basis of V.
  Then ∀ i j, ℳ(T - a • I, v) i j = ℳ(T, v) i j - if i = j then a else 0.
Proof
  Define A = fun i j : Fin n ↦ ℳ(T, v) i j - if i = j then a else 0
  We claim that ∀ k, (T - a • I (V := V)) (v k) = ∑ j, A j k • v j
    Let k ∈ Fin n
    Define delta = fun j : Fin n ↦ if j = k then a else 0
    We claim that ∀ j, (if j = k then a else 0) • v j = if j = k then a • v k else 0
      Let j ∈ Fin n
      We consider the cases of j = k
      Case j = k
        Then a • v j = a • v k, as desired
          := by rw [this]
      Case j ≠ k
        Then 0 • v j = 0, as desired
          := zero_smul (v j)
    By sum_equal and sum_single, (∑ j, delta j • v j) = a • v k
      := by rw [← sum_single k (a • v k)]; exact sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    By matrixOf_equation, T (v k) = ∑ j, ℳ(T, v) j k • v j
      := matrixOf_equation T ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› k
    By operator_shift_apply and combination_difference,
        (T - a • I (V := V)) (v k) = ∑ j, A j k • v j, as desired
      := by rw [operator_shift_apply, this, ← ‹(∑ j, delta j • v j) = a • v k›]; exact
        (combination_difference v (fun j ↦ ℳ(T, v) j k) delta).symm
  By matrixOf_characterization, A = ℳ(T - a • I, v)
    := matrixOf_characterization ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› this
  Then ∀ i j, ℳ(T - a • I, v) i j = ℳ(T, v) i j - if i = j then a else 0, as desired
    := fun i j ↦ (congrArg (fun M ↦ M i j) this).symm

Theorem image_sublist_independent
  Let T be a linear map from V to V.
  Let n, r ∈ ℕ.
  Let v ∈ Fin n → V.
  Let e ∈ Fin r → Fin n.
  Suppose v is a basis of V.
  Suppose (ℳ(T, v)) is upper triangular.
  Suppose e is strictly increasing.
  Suppose ∀ k, ℳ(T, v) (e k) (e k) ≠ 0.
  Then (fun k ↦ T (v (e k))) is linearly independent.
Proof
  Define w = fun k : Fin r ↦ T (v (e k))
  Suppose for a contradiction that ¬ (w is linearly independent)
  By 2.19, choose k ∈ Fin r such that w k ∈ span (before w k)
    := (linear_dependence_lemma this).1
  Choose c ∈ Fin ((List.ofFn w).take k.val).length → F such that
      w k = ∑ i, c i • before w k i
    := this
  Define q = fun i : Fin ((List.ofFn w).take k.val).length ↦ takeIndex w k i
  Define M = fun j i ↦ ℳ(T, v) j (e (q i))
  Define a = fun j : Fin n ↦ ∑ i, M j i ⋅ c i
  We claim that ∀ i, before w k i = ∑ j, ℳ(T, v) j (e (q i)) • v j
    Let i ∈ Fin ((List.ofFn w).take k.val).length
    By get_takeIndex, before w k i = w (q i)
      := get_takeIndex (v := w) i
    By matrixOf_equation, before w k i = ∑ j, ℳ(T, v) j (e (q i)) • v j, as desired
      := by rw [this]; exact matrixOf_equation T ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› (e (q i))
  We claim that ∀ i, c i • before w k i = c i • ∑ j, ℳ(T, v) j (e (q i)) • v j
    Let i ∈ Fin ((List.ofFn w).take k.val).length
    Then c i • before w k i = c i • ∑ j, ℳ(T, v) j (e (q i)) • v j, as desired
      := by rw [‹∀ i, before w k i = ∑ j, ℳ(T, v) j (e (q i)) • v j› i]
  We have T (v (e k)) = ∑ i, c i • before w k i
                        := ‹w k = ∑ i, c i • before w k i›
                      = ∑ i, c i • ∑ j, ℳ(T, v) j (e (q i)) • v j using sum_equal
                        := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
                      = ∑ j, a j • v j using combination_of_combinations
                        := combination_of_combinations v M c
  By matrixOf_equation, T (v (e k)) = ∑ j, ℳ(T, v) j (e k) • v j
    := matrixOf_equation T ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› (e k)
  Define column = fun j : Fin n ↦ ℳ(T, v) j (e k)
  By 2.28, ∃! b : Fin n → F, T (v (e k)) = ∑ j, b j • v j
    := (isBasis_iff_unique v).mp ‹IsBasis v Set.univ› (T (v (e k)))
  By this and Arta.Almanac.Logic.unique_equal, a = column
    := Arta.Almanac.Logic.unique_equal this ‹T (v (e k)) = ∑ j, a j • v j›
      ‹T (v (e k)) = ∑ j, ℳ(T, v) j (e k) • v j›
  Define index = e k
  Then a index = ℳ(T, v) index index
    := congrFun this index
  We claim that ∀ i, ℳ(T, v) (e k) (e (q i)) ⋅ c i = 0
    Let i ∈ Fin ((List.ofFn w).take k.val).length
    By takeIndex_lt, q i < k
      := takeIndex_lt (v := w) i
    Then e (q i) < e k
      := ‹StrictMono e› this
    Then ℳ(T, v) (e k) (e (q i)) = 0
      := ‹upper_triangular_matrix ℳ(T, v)› (e k) (e (q i)) this
    Then ℳ(T, v) (e k) (e (q i)) ⋅ c i = 0, as desired
      := by rw [this]; ring
  By sum_equal, a (e k) = ∑ i : Fin ((List.ofFn w).take k.val).length, 0
    := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  By this and sum_zero, a (e k) = 0
    := by rw [this]; exact sum_zero Finset.univ
  Then ℳ(T, v) (e k) (e k) = 0
    := ‹a (e k) = ℳ(T, v) (e k) (e k)›.symm.trans this
  Because ∀ k, ℳ(T, v) (e k) (e k) ≠ 0, ℳ(T, v) (e k) (e k) ≠ 0, a contradiction
    := ‹∀ k, ℳ(T, v) (e k) (e k) ≠ 0› k

Theorem nullity_bound
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let n ∈ ℕ.
  Let v ∈ Fin n → V.
  Suppose v is a basis of V.
  Suppose (ℳ(T, v)) is upper triangular.
  Then dim (null T) ≤ (Finset.univ.filter (fun k ↦ ℳ(T, v) k k = 0)).card.
Proof
  Define P = fun k : Fin n ↦ ℳ(T, v) k k ≠ 0
  Define N = Finset.univ.filter (fun k ↦ ¬ P k)
  Define Z = Finset.univ.filter (fun k ↦ ℳ(T, v) k k = 0)
  By exists_sublist_iff, choose r ∈ ℕ such that ∃ e : Fin r → Fin n,
      (e is strictly increasing) ∧ ∀ j, j ∈ Set.range e ↔ P j
    := exists_sublist_iff P
  Choose e ∈ Fin r → Fin n such that (e is strictly increasing) ∧ ∀ j, j ∈ Set.range e ↔ P j
    := this
  We claim that ∀ k, ℳ(T, v) (e k) (e k) ≠ 0
    Let k ∈ Fin r
    Then ℳ(T, v) (e k) (e k) ≠ 0, as desired
      := (‹StrictMono e ∧ ∀ j, j ∈ Set.range e ↔ P j›.2 (e k)).mp ⟨k, rfl⟩
  Define w = fun k : Fin r ↦ T (v (e k))
  By image_sublist_independent, w is linearly independent
    := image_sublist_independent ‹IsBasis v Set.univ› ‹upper_triangular_matrix ℳ(T, v)›
      ‹StrictMono e ∧ ∀ j, j ∈ Set.range e ↔ P j›.1 this
  By 3.21, (range T) is finite-dimensional ∧
      dim V = dim (null T) + dim (range T)
    := fundamental_theorem ‹IsFiniteDimensional V› T
  By finite_basis, choose s ∈ ℕ such that ∃ b : Fin s → V, b is a basis of (range T)
    := finite_basis this.1
  Choose b ∈ Fin s → V such that b is a basis of (range T)
    := this
  We claim that ∀ k, T (v (e k)) ∈ span b
    Let k ∈ Fin r
    Define u = v (e k)
    Then T u ∈ span b, as desired
      := by rw [‹IsBasis b (range T)›.2]; exact ⟨u, rfl⟩
  By independent_length_le_span, r ≤ s
    := independent_length_le_span ‹LinIndep w› this
  By dim_eq_length, r ≤ dim (range T)
    := by rw [dim_eq_length ‹IsBasis b (range T)›]; exact this
  By ordered_complement_card, r + N.card = n
    := ordered_complement_card ‹StrictMono e ∧ ∀ j, j ∈ Set.range e ↔ P j›.1
      ‹StrictMono e ∧ ∀ j, j ∈ Set.range e ↔ P j›.2
  We claim that ∀ k, ¬ P k ↔ ℳ(T, v) k k = 0
    Let k ∈ Fin n
    Then ¬ P k ↔ ℳ(T, v) k k = 0, as desired
      := by simp only [P, Classical.not_not]
  By Arta.Almanac.FiniteSets.filter_ext, N = Z
    := Arta.Almanac.FiniteSets.filter_ext (fun k _ ↦ this k)
  By dim_eq_length, n = dim (null T) + dim (range T)
    := by
      rw [← dim_eq_length ‹IsBasis v Set.univ›]
      exact ‹IsFiniteDimensional (range T) ∧ dim V = dim (null T) + dim (range T)›.2
  We have r + Z.card = n
    := by rw [← ‹N = Z›]; exact
      ‹r + N.card = n›
  Then dim (null T) ≤ Z.card, as desired
    := by omega

end Corpus.Axler.TriangularMatrices
