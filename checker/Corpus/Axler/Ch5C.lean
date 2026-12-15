import Corpus.Axler.Ch5B

open Arta.Almanac.Order

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field
open scoped BigOperators Classical Arta.Almanac.PolynomialFunctions

open Arta.Almanac.PolynomialFunctions (linear_factors_polynomial monic_divisor_linear_factors)

namespace Corpus.Axler

arta_book source Axler2024

Throughout, we apply polynomial functions to operators.

Throughout, let F be ℝ or ℂ.

@[junk_condition]
Theorem linear_factor_product_polynomial
  Let l : List F.
  Then (fun z : F ↦ (l.map (fun a ↦ z - a)).prod) is a polynomial.
Proof
  Then (fun z : F ↦ (l.map (fun a ↦ z - a)).prod) is a polynomial, as desired
      using linear_factors_polynomial
    := linear_factors_polynomial l

section OperatorMatrices

Throughout, let V be a vector space over F.

Definition 5.35 operator_matrix (matrix of an operator)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V.
  Define ℳ(T, v) = matrixOf T v v.

end OperatorMatrices

Definition 5.37 diagonal (diagonal of a matrix)
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Define diagonal A = fun k ↦ A k k.

Definition 5.38 upper_triangular_matrix (upper-triangular matrix)
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  A is upper triangular iff ∀ j k, k < j → A j k = 0.

section UpperTriangularOperators

Throughout, let V be a vector space over F.

Theorem shifted_operator_apply (subtracting a scalar multiple of the identity)
  Let T be a linear map from V to V.
  Let a ∈ F and x ∈ V.
  Then (T - a • I (V := V)) x = T x - a • x.
Proof
  By operator_difference_apply,
      (T - a • I (V := V)) x = T x - (a • I) x
    := operator_difference_apply T (a • I) x
  By map_smul, (a • I) x = a • I x
                                := map_smul_spec a I x
                         = a • x
                           := by rw [map_id_spec x]
  Hence (T - a • I (V := V)) x = T x - a • x, as desired
    := by rw [‹(T - a • I (V := V)) x = T x - (a • I) x›, this]

Definition upTo (5.39 initial part of a list)
  Let n ∈ ℕ and v : Fin n → V and k : Fin n.
  Define upTo v k = fun j : Fin n ↦ if j ≤ k then v j else 0.

Theorem initial_span_member (vectors in an initial part belong to its span)
  Let n ∈ ℕ and v : Fin n → V and j, k ∈ Fin n.
  Suppose j ≤ k.
  Then v j ∈ span (upTo v k).
Proof
  By 2.6, upTo v k j ∈ span (upTo v k)
    := (span_smallest (upTo v k)).2.1 j
  Hence v j ∈ span (upTo v k), as desired
    := by simp only [upTo, ite_eq_left ‹j ≤ k›] at this; exact this

Theorem initial_span_subset (nested initial parts have nested spans)
  Let n ∈ ℕ and v : Fin n → V and j, k ∈ Fin n.
  Suppose j ≤ k.
  Then span (upTo v j) ⊆ span (upTo v k).
Proof
  We claim that ∀ i, upTo v j i ∈ span (upTo v k)
    Let i ∈ Fin n
    We consider the cases of i ≤ j
    Case i ≤ j
      Then i ≤ k
        := by omega
      By initial_span_member, v i ∈ span (upTo v k)
        := initial_span_member v this
      Hence upTo v j i ∈ span (upTo v k), as desired
        := by simp only [upTo, ite_eq_left ‹i ≤ j›]; exact this
    Case ¬ i ≤ j
      By 2.6, (span (upTo v k)) is a subspace of V
        := (span_smallest (upTo v k)).1
      By this and 1.34, 0 ∈ span (upTo v k)
        := ((subspace_iff _).mp this).1
      Hence upTo v j i ∈ span (upTo v k), as desired
        := by simp only [upTo, ite_eq_right ‹¬ i ≤ j›]; exact this
  By 2.6, (span (upTo v k)) is a subspace of V
    := (span_smallest (upTo v k)).1
  By 2.6, span (upTo v j) ⊆ span (upTo v k), as desired
    := (span_smallest (upTo v j)).2.2 _ this ‹∀ i, upTo v j i ∈ span (upTo v k)›

Theorem span_invariant_of_images (a span is invariant when it contains the images of its generators)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose ∀ k, T (v k) ∈ span v.
  Then (span v) is invariant under T.
Proof
  We have (span v) is a subspace of V, and call this hspan
    := (span_smallest v).1
  We claim that ∀ u ∈ span v, T u ∈ span v
    Let u ∈ span v
    Choose a ∈ Fin n → F such that u = ∑ k, a k • v k
      := ‹u ∈ span v›
    We claim that ∀ k, T (a k • v k) ∈ span v
      Let k ∈ Fin n
      We have T (v k) ∈ span v
        := ‹∀ k, T (v k) ∈ span v› k
      By hspan and 1.34, ∀ b : F, ∀ x ∈ span v, b • x ∈ span v
        := ((subspace_iff _).mp hspan).2.2
      Hence a k • T (v k) ∈ span v
        := this (a k) (T (v k)) ‹T (v k) ∈ span v›
      Hence T (a k • v k) ∈ span v, as desired
        := by rw [T.homogeneity]; exact this
    By hspan and subspace_sum, (∑ k, T (a k • v k)) ∈ span v
      := subspace_sum hspan this
    By 3.10, T 0 = 0
      := linear_map_zero T
    We have T u = ∑ k, T (a k • v k)
      := by
        rw [‹u = ∑ k, a k • v k›]
        exact Arta.Almanac.FiniteSums.sum_map Finset.univ (f := fun x ↦ T x) _ ‹T 0 = 0› T.additivity
    Hence T u ∈ span v, as desired
      := by rw [this]; exact ‹(∑ k, T (a k • v k)) ∈ span v›
  By hspan, (span v) is invariant under T, as desired
    := ⟨hspan, this⟩

Theorem finite_subspace_carrier (a finite-dimensional subspace as a vector space)
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is finite-dimensional.
  Then (Set.univ : Set U) is finite-dimensional.
Proof
  Choose n ∈ ℕ such that ∃ v : Fin n → V, v spans U
    := ‹IsFiniteDimensional U›
  Choose v : Fin n → V such that v spans U
    := ‹∃ v : Fin n → V, Spans v U›
  We claim that ∀ k, v k ∈ U
    Let k ∈ Fin n
    By 2.6, v k ∈ span v
      := (span_smallest v).2.1 k
    Hence v k ∈ U, as desired
      := by rw [← ‹Spans v U›]; exact this
  Choose b : Fin n → U such that ∀ k, b k = v k
    := ⟨fun k ↦ ⟨v k, this k⟩, fun _ ↦ rfl⟩
  We claim that ∀ x, x ∈ span b
    Let x
    We have (x : V) ∈ span v
      := by rw [‹Spans v U›]; exact x.property
    Choose a : Fin n → F such that x = ∑ k, a k • v k
      := this
    We claim that ∀ k, a k • b k = a k • v k
      Let k ∈ Fin n
      Then a k • b k = a k • v k, as desired
        := by rw [‹∀ k, b k = v k› k]
    Then (∑ k, a k • (b k : V)) = ∑ k, a k • v k
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
    We have ((∑ k, a k • b k)).val = ∑ k, a k • (b k : V)
      := Arta.Almanac.FiniteSums.sum_map Finset.univ
        (f := fun y : U ↦ (y : V)) (fun k ↦ a k • b k) rfl (fun _ _ ↦ rfl)
    Then x = ∑ k, a k • b k
      := Subtype.ext (by
        simp only [‹x = ∑ k, a k • v k›,
          ‹(∑ k, a k • (b k : V)) = ∑ k, a k • v k›] at this ⊢
        exact this.symm)
    Hence x ∈ span b, as desired
      := ⟨a, this⟩
  Then span b = Set.univ
    := Arta.Almanac.Sets.eq_univ_of_forall this
  Hence (Set.univ : Set U) is finite-dimensional, as desired
    := ⟨n, b, this⟩

section CarrierBasis

Throughout, let U ⊆ V, and suppose U is a subspace of V.

Theorem carrier_basis_in_subspace (a subspace basis viewed in the ambient space)
  Let n ∈ ℕ and b : Fin n → U.
  Suppose b is a basis of U.
  Then (fun k ↦ (b k : V)) is a basis of U.
Proof
  Define v = fun k ↦ (b k : V)
  By subspace_combination_coe,
      ∀ a : Fin n → F, (∑ k, a k • b k).val = ∑ k, a k • v k, and call this hsum
    := fun a ↦ subspace_combination_coe ‹Subspace U› b a
  We claim that v is linearly independent
    Let a ∈ Fin n → F
    Suppose (∑ k, a k • v k) = 0
    By hsum, (∑ k, a k • b k).val = ∑ k, a k • v k
      := hsum a
    Then (∑ k, a k • b k) = 0
      := Subtype.ext (by
        simp only [‹(∑ k, a k • v k) = 0›] at this
        exact this)
    Because b is a basis of U, ∀ k, a k = 0, as desired
      := ‹b is a basis of U›.1 a this
  We have v is linearly independent, and call this hind
    := this
  By 2.6, span v ⊆ U
    := (span_smallest v).2.2 U ‹Subspace U› (fun k ↦ (b k).property)
  We claim that U ⊆ span v
    Let x ∈ U
    Choose y : U such that y = x
      := ⟨⟨x, ‹x ∈ U›⟩, rfl⟩
    By 2.28, ∃! a : Fin n → F, y = ∑ k, a k • b k
      := (isBasis_iff_unique b).mp ‹b is a basis of U› y
    Choose a : Fin n → F such that y = ∑ k, a k • b k
      := Arta.Almanac.Logic.unique_exists this
    By hsum, x = ∑ k, a k • v k
      := by rw [← ‹y = x›, ‹y = ∑ k, a k • b k›]; exact hsum a
    Then x ∈ span v, as desired
      := ⟨a, this⟩
  Then span v = U
    := Arta.Almanac.Sets.equal_of_membership (fun x ↦ ⟨fun hx ↦ ‹span v ⊆ U› hx, fun hx ↦ this hx⟩)
  By hind, (fun k ↦ (b k : V)) is a basis of U, as desired
    := ⟨hind, this⟩

end CarrierBasis

Theorem 5.39 upper_triangular_conditions (conditions for upper-triangular matrix)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is a basis of V.
  Then the following are equivalent:
    (a) (ℳ(T, v)) is upper triangular;
    (b) ∀ k, (span (upTo v k)) is invariant under T;
    (c) ∀ k, T (v k) ∈ span (upTo v k).
Proof
  First suppose (a) holds
    We claim that ∀ k, T (v k) ∈ span (upTo v k)
      Let k ∈ Fin n
      We claim that ∀ j, ℳ(T, v) j k • v j = ℳ(T, v) j k • upTo v k j
        Let j ∈ Fin n
        We consider the cases of j ≤ k
        Case j ≤ k
          Then ℳ(T, v) j k • v j = ℳ(T, v) j k • upTo v k j, as desired
            := by simp only [upTo, ite_eq_left this]
        Case ¬ j ≤ k
          Then k < j
            := by omega
          Then ℳ(T, v) j k = 0
            := ‹upper_triangular_matrix ℳ(T, v)› j k this
          Hence ℳ(T, v) j k • v j = ℳ(T, v) j k • upTo v k j, as desired
            := by rw [this, zero_smul, zero_smul]
      By 3.31, T (v k) = ∑ j, ℳ(T, v) j k • upTo v k j
        := by
          rw [(matrixOf_spec T v v).1
            ⟨‹IsBasis v V›, ‹IsBasis v V›⟩ k]
          exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
      Hence T (v k) ∈ span (upTo v k), as desired
        := ⟨fun j ↦ ℳ(T, v) j k, this⟩
    We claim that ∀ k, (span (upTo v k)) is invariant under T
      Let k ∈ Fin n
      We claim that ∀ j, T (upTo v k j) ∈ span (upTo v k)
        Let j ∈ Fin n
        We consider the cases of j ≤ k
        Case j ≤ k
          We have T (v j) ∈ span (upTo v j)
            := ‹∀ k, T (v k) ∈ span (upTo v k)› j
          By initial_span_subset, T (v j) ∈ span (upTo v k)
            := initial_span_subset v ‹j ≤ k› this
          Hence T (upTo v k j) ∈ span (upTo v k), as desired
            := by simp only [upTo, ite_eq_left ‹j ≤ k›]; exact this
        Case ¬ j ≤ k
          By 2.6, (span (upTo v k)) is a subspace of V
            := (span_smallest (upTo v k)).1
          By this and 1.34, 0 ∈ span (upTo v k)
            := ((subspace_iff _).mp this).1
          By 3.10, T (upTo v k j) ∈ span (upTo v k), as desired
            := by simp only [upTo, ite_eq_right ‹¬ j ≤ k›, linear_map_zero]; exact this
      By span_invariant_of_images, (span (upTo v k)) is invariant under T, as desired
        := span_invariant_of_images this
    Then (b) holds, proving that (a) implies (b)
      := this

  Now suppose (b) holds
    We claim that ∀ k, T (v k) ∈ span (upTo v k)
      Let k ∈ Fin n
      By initial_span_member, v k ∈ span (upTo v k)
        := initial_span_member v (by omega)
      Hence T (v k) ∈ span (upTo v k), as desired
        := (‹∀ k, invariant_subspace (span (upTo v k)) T› k).2 (v k) this
    Then (c) holds, proving that (b) implies (c)
      := this
  Finally, suppose (c) holds
    We claim that ∀ j k, k < j → ℳ(T, v) j k = 0
      Let j, k ∈ Fin n
      Suppose k < j
      Choose a ∈ Fin n → F such that T (v k) = ∑ i, a i • upTo v k i
        := ‹∀ k, T (v k) ∈ span (upTo v k)› k
      Define b = fun i : Fin n ↦ if i ≤ k then a i else 0
      We claim that ∀ i, a i • upTo v k i = b i • v i
        Let i ∈ Fin n
        We consider the cases of i ≤ k
        Case i ≤ k
          Then a i • upTo v k i = b i • v i, as desired
            := by simp only [upTo, b, ite_eq_left this]
        Case ¬ i ≤ k
          By 1.30 and 1.31, a i • upTo v k i = b i • v i, as desired
            := by simp only [upTo, b, ite_eq_right this, smul_zero, zero_smul]
      Then T (v k) = ∑ i, b i • v i
        := by
          rw [‹T (v k) = ∑ i, a i • upTo v k i›]
          exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
      By 2.28, ∃! c : Fin n → F, T (v k) = ∑ i, c i • v i
        := (isBasis_iff_unique v).mp ‹IsBasis v V› (T (v k))
      By 3.31, T (v k) = ∑ i, ℳ(T, v) i k • v i
        := (matrixOf_spec T v v).1
          ⟨‹IsBasis v V›, ‹IsBasis v V›⟩ k
      Then (fun i ↦ ℳ(T, v) i k) = b
        := Arta.Almanac.Logic.unique_equal ‹∃! c : Fin n → F, T (v k) = ∑ i, c i • v i› this
          ‹T (v k) = ∑ i, b i • v i›
      Then ℳ(T, v) j k = b j
        := congrFun this j
      Hence ℳ(T, v) j k = 0, as desired
        := by rw [this]; exact ite_eq_right (by omega)
    Then (a) holds, proving that (c) implies (a)
      := this


Theorem vector_add_subtract (cancelling the last summand)
  Let x, y ∈ V.
  Then (x + y) - y = x.
Proof
  Then (x + y) - y = x + (y + -y)
                     := VectorSpace.associativity x y (-y)
                   = x + 0
                     := by rw [inverse_equation y]
                   = x, as desired
                     := VectorSpace.additive_identity x

Definition operator_product (product of a list of operators)
  Let l ∈ List (LinearMap V V).
  Define operator_product l = l.foldr (fun R S ↦ R ⋅ S) I.

Theorem linear_map_subtraction (linearity preserves subtraction)
  Let P be a linear map from V to V.
  Let x, y ∈ V.
  Then P (x - y) = P x - P y.
Proof
  By 1.32, x - y = x + (-1) • y
    := by rw [neg_one_smul y]; exact rfl
  We have P (x + (-1) • y) = P x + (-1) • P y
    := by rw [P.additivity x ((-1 : F) • y), P.homogeneity (-1) y]
  By 1.32, P (x - y) = P x - P y, as desired
    := by rw [‹x - y = x + (-1 : F) • y›, this, neg_one_smul (P y)]; exact rfl

Theorem operator_product_append (adjoining the last factor to a product of operators)
  Let l ∈ List (LinearMap V V).
  Let S be a linear map from V to V.
  Then (l ++ [S]).foldr (fun R S ↦ R ⋅ S) I = l.foldr (fun R S ↦ R ⋅ S) I ⋅ S.
Proof
  We use induction on l
  Case []
    Then ([] ++ [S]).foldr (fun R S ↦ R ⋅ S) I =
        ([] : List (LinearMap V V)).foldr (fun R S ↦ R ⋅ S) I ⋅ S, as desired
      := rfl
  Case R :: rs
    By the induction hypothesis,
        (R :: rs ++ [S]).foldr (fun R S ↦ R ⋅ S) I = R ⋅ (rs.foldr (fun R S ↦ R ⋅ S) I ⋅ S)
      := congrArg (fun Q ↦ R ⋅ Q) ‹(rs ++ [S]).foldr (fun R S ↦ R ⋅ S) I = rs.foldr (fun R S ↦ R ⋅ S) I ⋅ S›
    By 3.8, (R :: rs ++ [S]).foldr (fun R S ↦ R ⋅ S) I = (R :: rs).foldr (fun R S ↦ R ⋅ S) I ⋅ S, as desired
      := by rw [this]; exact ((map_product_laws (U := V) (W := V) (X := V)).1 R
        (rs.foldr (fun R S ↦ R ⋅ S) I) S).symm

Theorem operator_zero_on_span (an operator vanishing on a list vanishes on its span)
  Let P be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose ∀ j, P (v j) = 0.
  Then ∀ u ∈ span v, P u = 0.
Proof
  Let u ∈ span v
  Choose a ∈ Fin n → F such that u = ∑ j, a j • v j
    := ‹u ∈ span v›
  We claim that ∀ j, P (a j • v j) = 0
    Let j ∈ Fin n
    Because (∀ i, P (v i) = 0), P (v j) = 0
      := ‹∀ i, P (v i) = 0› j
    By 1.31, P (a j • v j) = 0, as desired
      := by rw [P.homogeneity (a j) (v j), this, smul_zero (a j)]
  By 3.10, P 0 = 0
    := linear_map_zero P
  Hence P u = P (∑ j, a j • v j)
              := by rw [‹u = ∑ j, a j • v j›]
            = ∑ j, P (a j • v j)
              := Arta.Almanac.FiniteSums.sum_map Finset.univ (f := fun x ↦ P x) _ ‹P 0 = 0› P.additivity
            = ∑ _j : Fin n, 0
              := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ ‹∀ j, P (a j • v j) = 0› j)
            = 0, as desired
              := Arta.Almanac.FiniteSums.sum_zero Finset.univ

Theorem upper_triangular_lowers (subtracting a diagonal entry lowers its basis vector)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V and μ : Fin n → F.
  Suppose v is a basis of V.
  Suppose (ℳ(T, v)) is upper triangular.
  Suppose ∀ k, ℳ(T, v) k k = μ k.
  Then ∀ k, (T - μ k • I (V := V)) (v k) ∈ span (before v k).
Proof
  Let k ∈ Fin n
  We claim that ∀ j, k < j → ℳ(T, v) j k • v j = 0
    Let j ∈ Fin n
    Suppose k < j
    Because (ℳ(T, v)) is upper triangular, ℳ(T, v) j k = 0
      := ‹(ℳ(T, v)) is upper triangular› j k this
    By 1.30, ℳ(T, v) j k • v j = 0, as desired
      := by rw [this, zero_smul (v j)]
  By 3.31, T (v k) = (∑ i, ℳ(T, v) (Arta.Almanac.FiniteSets.takeIndex v k i) k •
      v (Arta.Almanac.FiniteSets.takeIndex v k i)) + ℳ(T, v) k k • v k
    := by
      rw [(matrixOf_spec T v v).1 ⟨‹v is a basis of V›, ‹v is a basis of V›⟩ k]
      exact Arta.Almanac.FiniteSums.sum_take_add (v := v) this
  Because (∀ i, ℳ(T, v) i i = μ i), ℳ(T, v) k k = μ k
    := ‹∀ i, ℳ(T, v) i i = μ i› k
  By vector_add_subtract, T (v k) - μ k • v k = ∑ i,
      ℳ(T, v) (Arta.Almanac.FiniteSets.takeIndex v k i) k • v (Arta.Almanac.FiniteSets.takeIndex v k i)
    := by
      rw [‹T (v k) = (∑ i, ℳ(T, v) (Arta.Almanac.FiniteSets.takeIndex v k i) k •
        v (Arta.Almanac.FiniteSets.takeIndex v k i)) + ℳ(T, v) k k • v k›, this]
      exact vector_add_subtract _ _
  By operator_difference_apply,
      (T - μ k • I (V := V)) (v k) = T (v k) - (μ k • I) (v k)
    := operator_difference_apply T (μ k • I) (v k)
  By map_smul, (μ k • I) (v k) = μ k • I (v k)
                                      := map_smul_spec (μ k) I (v k)
                               = μ k • v k
                                 := by rw [map_id_spec (v k)]
  Then (T - μ k • I (V := V)) (v k) = ∑ i,
      ℳ(T, v) (Arta.Almanac.FiniteSets.takeIndex v k i) k • v (Arta.Almanac.FiniteSets.takeIndex v k i)
    := by
      rw [‹(T - μ k • I (V := V)) (v k) = T (v k) - (μ k • I) (v k)›, this]
      exact ‹T (v k) - μ k • v k = ∑ i, ℳ(T, v) (Arta.Almanac.FiniteSets.takeIndex v k i) k • v (Arta.Almanac.FiniteSets.takeIndex v k i)›
  We claim that ∀ i, v (Arta.Almanac.FiniteSets.takeIndex v k i) = before v k i
    Let i ∈ Fin ((List.ofFn v).take k.val).length
    By Arta.Almanac.FiniteSets.get_takeIndex,
        v (Arta.Almanac.FiniteSets.takeIndex v k i) = before v k i, as desired
      := (Arta.Almanac.FiniteSets.get_takeIndex i).symm
  We claim that ∀ i, ℳ(T, v) (Arta.Almanac.FiniteSets.takeIndex v k i) k •
      v (Arta.Almanac.FiniteSets.takeIndex v k i) =
      ℳ(T, v) (Arta.Almanac.FiniteSets.takeIndex v k i) k • before v k i
    Let i ∈ Fin ((List.ofFn v).take k.val).length
    Then ℳ(T, v) (Arta.Almanac.FiniteSets.takeIndex v k i) k •
        v (Arta.Almanac.FiniteSets.takeIndex v k i) =
        ℳ(T, v) (Arta.Almanac.FiniteSets.takeIndex v k i) k • before v k i, as desired
      := by rw [‹∀ i, v (Arta.Almanac.FiniteSets.takeIndex v k i) = before v k i› i]
  Then (T - μ k • I (V := V)) (v k) = ∑ i, ℳ(T, v) (Arta.Almanac.FiniteSets.takeIndex v k i) k • before v k i
    := by
      rw [‹(T - μ k • I (V := V)) (v k) = ∑ i,
        ℳ(T, v) (Arta.Almanac.FiniteSets.takeIndex v k i) k • v (Arta.Almanac.FiniteSets.takeIndex v k i)›]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  Define c = fun i ↦ ℳ(T, v) (Arta.Almanac.FiniteSets.takeIndex v k i) k
  Hence (T - μ k • I (V := V)) (v k) ∈ span (before v k), as desired
    := ⟨c, this⟩

Theorem 5.40 upper_triangular_equation (equation satisfied by operator with upper-triangular matrix)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V and μ : Fin n → F.
  Suppose v is a basis of V.
  Suppose (ℳ(T, v)) is upper triangular.
  Suppose ∀ k, ℳ(T, v) k k = μ k.
  Then (List.ofFn (fun k ↦ T - μ k • I)).foldr (fun R S ↦ R ⋅ S) I = 0.
Proof
  We have v is a basis of V, and call this hv
    := ‹IsBasis v V›
  We have (ℳ(T, v)) is upper triangular, and call this htri
    := ‹upper_triangular_matrix ℳ(T, v)›
  Define factors = List.ofFn (fun k ↦ T - μ k • I (V := V))
  Define P = fun m : ℕ ↦ operator_product (factors.take m)
  By upper_triangular_lowers, hv and htri,
      ∀ k, (T - μ k • I (V := V)) (v k) ∈ span (before v k), and call this hlower
    := upper_triangular_lowers hv htri ‹∀ k, ℳ(T, v) k k = μ k›
  We claim that ∀ m : ℕ, m ≤ n → ∀ j : Fin n, j.val < m → P m (v j) = 0
    Let m ∈ ℕ
    We use induction on m
    Case 0
      Suppose 0 ≤ n
      Let j ∈ Fin n
      Suppose j.val < 0
      Then P 0 (v j) = 0, as desired
        := by omega
    Case m + 1
      Suppose m + 1 ≤ n
      Choose k ∈ Fin n such that k.val = m
        := ⟨⟨m, by omega⟩, rfl⟩
      By Arta.Almanac.FiniteSets.ofFn_take_succ,
          factors.take (m + 1) = factors.take m ++ [T - μ k • I (V := V)]
        := by rw [← ‹k.val = m›]; exact Arta.Almanac.FiniteSets.ofFn_take_succ _ k
      By operator_product_append,
          P (m + 1) = P m ⋅ (T - μ k • I (V := V)), and call this hstep
        := by
          simp only [P]
          rw [this]
          exact operator_product_append (factors.take m) (T - μ k • I)
      Let j ∈ Fin n
      Suppose j.val < m + 1
      We consider the cases of j.val < m
      Case j.val < m
        We claim that ∀ i, P m (upTo v j i) = 0
          Let i ∈ Fin n
          We consider the cases of i ≤ j
          Case i ≤ j
            Then i.val < m
              := by omega
            By the induction hypothesis, P m (v i) = 0
              := ‹m ≤ n → ∀ j : Fin n, j.val < m → P m (v j) = 0› (by omega) i this
            Hence P m (upTo v j i) = 0, as desired
              := by simp only [upTo, ite_eq_left ‹i ≤ j›]; exact this
          Case ¬ i ≤ j
            By 3.10, P m (upTo v j i) = 0, as desired
              := by simp only [upTo, ite_eq_right ‹¬ i ≤ j›]; exact linear_map_zero (P m)
        By operator_zero_on_span, ∀ u ∈ span (upTo v j), P m u = 0, and call this hkill
          := operator_zero_on_span this
        By 5.39, hv and htri, ∀ i, (span (upTo v i)) is invariant under T
          := (upper_triangular_conditions T hv).1.mp htri
        By 5.39 and hv, T (v j) ∈ span (upTo v j)
          := (upper_triangular_conditions T hv).2.1.mp this j
        By hkill, P m (T (v j)) = 0
          := hkill _ this
        By the induction hypothesis, P m (v j) = 0
          := ‹m ≤ n → ∀ j : Fin n, j.val < m → P m (v j) = 0› (by omega) j ‹j.val < m›
        By shifted_operator_apply and linear_map_subtraction,
            P m ((T - μ k • I (V := V)) (v j)) = 0
          := by
            rw [shifted_operator_apply, linear_map_subtraction, (P m).homogeneity, this, smul_zero,
              ‹P m (T (v j)) = 0›]
            exact (sub_eq_zero 0 0).mpr rfl
        By hstep, P (m + 1) (v j) = 0, as desired
          := by rw [hstep, operator_composition_apply (P m) (T - μ k • I) (v j)]; exact this
      Case ¬ j.val < m
        Then j = k
          := Fin.ext (by omega)
        By hlower, (T - μ k • I (V := V)) (v j) ∈ span (before v k)
          := by rw [this]; exact hlower k
        We claim that ∀ i, P m (before v k i) = 0
          Let i ∈ Fin ((List.ofFn v).take k.val).length
          By before_index, choose q ∈ Fin n such that q < k ∧ before v k i = v q
            := before_index i
          Then q.val < m
            := by omega
          By the induction hypothesis, P m (v q) = 0
            := ‹m ≤ n → ∀ j : Fin n, j.val < m → P m (v j) = 0› (by omega) q this
          Hence P m (before v k i) = 0, as desired
            := by rw [‹q < k ∧ before v k i = v q›.2]; exact this
        By operator_zero_on_span, P m ((T - μ k • I (V := V)) (v j)) = 0
          := operator_zero_on_span this _
            ‹(T - μ k • I (V := V)) (v j) ∈ span (before v k)›
        By hstep, P (m + 1) (v j) = 0, as desired
          := by rw [hstep, operator_composition_apply (P m) (T - μ k • I) (v j)]; exact this
  We claim that ∀ j, P n (v j) = 0
    Let j ∈ Fin n
    Then P n (v j) = 0, as desired
      := ‹∀ m : ℕ, m ≤ n → ∀ j : Fin n, j.val < m → P m (v j) = 0› n (by omega) j j.isLt
  We claim that ∀ j, (0 : LinearMap V V) (v j) = 0
    Let j ∈ Fin n
    By map_zero, (0 : LinearMap V V) (v j) = 0, as desired
      := map_zero_spec (v j)
  By 3.4 and hv, ∃! S : LinearMap V V, ∀ j, S (v j) = 0
    := linear_map_lemma (w := fun _ ↦ (0 : V)) hv
  Then P n = 0
    := Arta.Almanac.Logic.unique_equal this ‹∀ j, P n (v j) = 0›
      ‹∀ j, (0 : LinearMap V V) (v j) = 0›
  By Arta.Almanac.FiniteSets.ofFn_take_all,
      (List.ofFn (fun k ↦ T - μ k • I)).foldr (fun R S ↦ R ⋅ S) I = 0, as desired
    := by
      simp only [P, operator_product, factors] at this
      rw [Arta.Almanac.FiniteSets.ofFn_take_all] at this
      exact this

Theorem polyApply_linear_factors (a product of linear factors applied to an operator)
  Let l ∈ List F.
  Let T be a linear map from V to V.
  Then (fun z : F ↦ (l.map (fun a ↦ z - a)).prod)(T) =
    (l.map (fun a ↦ T - a • I)).foldr (fun R S ↦ R ⋅ S) I.
Proof
  We use induction on l
  Case []
    By polyApply_constant,
        (fun z : F ↦ (([] : List F).map (fun a ↦ z - a)).prod)(T) = 1 • I
                                                                             := polyApply_constant T 1
                                                                  = I, as desired
                                                                    := VectorSpace.multiplicative_identity I
  Case a :: l
    By linear_factor_polynomial, (fun z : F ↦ z - a) is a polynomial
      := linear_factor_polynomial a
    By linear_factors_polynomial, (fun z : F ↦ (l.map (fun b ↦ z - b)).prod) is a polynomial
      := linear_factors_polynomial l
    By 5.17, (fun z : F ↦ ((a :: l).map (fun b ↦ z - b)).prod)(T) =
          ((fun z : F ↦ z - a)(T)) ⋅ ((fun z : F ↦ (l.map (fun b ↦ z - b)).prod)(T))
      := (polyApply_mul T ‹PolynomialFunction (fun z : F ↦ z - a)› this).1
    By polyApply_linear_factor and the induction hypothesis,
        (fun z : F ↦ ((a :: l).map (fun b ↦ z - b)).prod)(T) =
          ((a :: l).map (fun b ↦ T - b • I)).foldr (fun R S ↦ R ⋅ S) I, as desired
      := by rw [this, polyApply_linear_factor, ih]; exact rfl

Theorem carrier_dimension (the dimension of a subspace as a vector space)
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is finite-dimensional.
  Then dim (Set.univ : Set U) = dim U.
Proof
  By finite_subspace_carrier, (Set.univ : Set U) is finite-dimensional
    := finite_subspace_carrier ‹Subspace U› ‹IsFiniteDimensional U›
  By 2.31, choose n ∈ ℕ such that ∃ b : Fin n → U,
      b is a basis of U
    := exists_basis this
  Choose b : Fin n → U such that b is a basis of U
    := ‹∃ b : Fin n → U, IsBasis b U›
  By carrier_basis_in_subspace, (fun k ↦ (b k : V)) is a basis of U
    := carrier_basis_in_subspace U ‹Subspace U› ‹IsBasis b U›
  By dim_eq_length, dim U = n
    := dim_eq_length this
  By dim_eq_length, dim (Set.univ : Set U) = dim U, as desired
    := by rw [dim_eq_length ‹IsBasis b U›, this]

Theorem independent_ordered_sublist (an ordered sublist of an independent list is independent)
  Let n, m ∈ ℕ and v : Fin n → V and e : Fin m → Fin n.
  Suppose v is linearly independent.
  Suppose e is strictly increasing.
  Then (v ∘ e) is linearly independent.
Proof
  Suppose for a contradiction that ¬ ((v ∘ e) is linearly independent)
  By 2.19, choose k ∈ Fin m such that (v ∘ e) k ∈ span (before (v ∘ e) k)
    := (linear_dependence_lemma this).1
  We claim that ∀ i, before (v ∘ e) k i ∈ span (before v (e k))
    Let i ∈ Fin ((List.ofFn (v ∘ e)).take k.val).length
    By before_index, choose q ∈ Fin m such that q < k ∧ before (v ∘ e) k i = v (e q)
      := before_index (v := v ∘ e) i
    Because e is strictly increasing, e q < e k
      := ‹StrictMono e› ‹q < k ∧ before (v ∘ e) k i = v (e q)›.1
    By before_position, choose j ∈ Fin ((List.ofFn v).take (e k).val).length such that
        before v (e k) j = v (e q)
      := before_position (v := v) this
    By 2.6, before v (e k) j ∈ span (before v (e k))
      := (span_smallest (before v (e k))).2.1 j
    Then before (v ∘ e) k i ∈ span (before v (e k)), as desired
      := by rw [‹q < k ∧ before (v ∘ e) k i = v (e q)›.2, ← ‹before v (e k) j = v (e q)›]; exact this
  By 2.6, (span (before v (e k))) is a subspace of V
    := (span_smallest (before v (e k))).1
  By 2.6, span (before (v ∘ e) k) ⊆ span (before v (e k))
    := (span_smallest (before (v ∘ e) k)).2.2 _ this ‹∀ i, before (v ∘ e) k i ∈ span (before v (e k))›
  Hence v (e k) ∈ span (before v (e k))
    := this ‹(v ∘ e) k ∈ span (before (v ∘ e) k)›
  Because v is linearly independent, v (e k) ∉ span (before v (e k)), a contradiction
    := independent_not_mem_before (k := e k) ‹v is linearly independent›

Theorem independent_before (the vectors before a position in an independent list are independent)
  Let n ∈ ℕ and v : Fin n → V and k ∈ Fin n.
  Suppose v is linearly independent.
  Then (before v k) is linearly independent.
Proof
  Define e = Arta.Almanac.FiniteSets.takeIndex v k
  We claim that e is strictly increasing
    Let i, j
    Suppose i < j
    Then e i < e j, as desired
      := this
  By independent_ordered_sublist, (v ∘ e) is linearly independent
    := independent_ordered_sublist ‹v is linearly independent› this
  We have before v k = v ∘ e
    := funext (fun i ↦ Arta.Almanac.FiniteSets.get_takeIndex i)
  Hence (before v k) is linearly independent, as desired
    := by rw [this]; exact ‹LinIndep (v ∘ e)›

Theorem map_span_into (a linear map carries a span into a subspace containing the images)
  Let T be a linear map from V to V.
  Let U ⊆ V.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose U is a subspace of V.
  Suppose ∀ k, T (v k) ∈ U.
  Then ∀ x ∈ span v, T x ∈ U.
Proof
  Let x ∈ span v
  Choose a : Fin n → F such that x = ∑ k, a k • v k
    := ‹x ∈ span v›
  We claim that ∀ k, T (a k • v k) ∈ U
    Let k ∈ Fin n
    Because (∀ j, T (v j) ∈ U), T (v k) ∈ U
      := ‹∀ k, T (v k) ∈ U› k
    Because U is a subspace of V, a k • T (v k) ∈ U
      := ‹U is a subspace of V›.2.1 (a k) _ this
    Hence T (a k • v k) ∈ U, as desired
      := by rw [T.homogeneity (a k) (v k)]; exact this
  By subspace_sum, (∑ k, T (a k • v k)) ∈ U
    := subspace_sum ‹U is a subspace of V› this
  By 3.10, T 0 = 0
    := linear_map_zero T
  We have T x = ∑ k, T (a k • v k)
    := by
      rw [‹x = ∑ k, a k • v k›]
      exact Arta.Almanac.FiniteSums.sum_map Finset.univ (f := fun x ↦ T x) _ ‹T 0 = 0› T.additivity
  Hence T x ∈ U, as desired
    := by rw [this]; exact ‹(∑ k, T (a k • v k)) ∈ U›

Theorem initial_span_before (an earlier initial span is contained in the span before a later position)
  Let n ∈ ℕ and v : Fin n → V and j, k ∈ Fin n.
  Suppose j < k.
  Then span (upTo v j) ⊆ span (before v k).
Proof
  We claim that ∀ i, upTo v j i ∈ span (before v k)
    Let i ∈ Fin n
    We consider the cases of i ≤ j
    Case i ≤ j
      Because j < k, i < k
        := by omega
      By before_position, choose q ∈ Fin ((List.ofFn v).take k.val).length such that before v k q = v i
        := before_position (v := v) this
      By 2.6, before v k q ∈ span (before v k)
        := (span_smallest (before v k)).2.1 q
      Then upTo v j i ∈ span (before v k), as desired
        := by rw [upTo, ite_eq_left ‹i ≤ j›, ← ‹before v k q = v i›]; exact this
    Case ¬ i ≤ j
      By 2.6, 0 ∈ span (before v k)
        := (span_smallest (before v k)).1.2.2.1
      Then upTo v j i ∈ span (before v k), as desired
        := by rw [upTo, ite_eq_right ‹¬ i ≤ j›]; exact this
  By 2.6, (span (before v k)) is a subspace of V
    := (span_smallest (before v k)).1
  By 2.6, span (upTo v j) ⊆ span (before v k), as desired
    := (span_smallest (upTo v j)).2.2 _ this ‹∀ i, upTo v j i ∈ span (before v k)›

Theorem upper_triangular_diagonal_eigenvalue (each diagonal entry of an upper-triangular matrix is an eigenvalue)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V and k ∈ Fin n.
  Suppose v is a basis of V.
  Suppose (ℳ(T, v)) is upper triangular.
  Then (ℳ(T, v) k k) is an eigenvalue of T.
Proof
  Define b = before v k
  Define c = Fin.snoc (α := fun _ ↦ V) b (v k)
  Define U = span c
  Define W = span b
  Define D = (T - ℳ(T, v) k k • I (V := V))
  Define P = fun x : V ↦ D x ∈ W
  We have (U is a subspace of V), and call this hU using 2.6
    := (span_smallest c).1
  We have (W is a subspace of V), and call this hW using 2.6
    := (span_smallest b).1
  By independent_before, b is linearly independent
    := independent_before (k := k) ‹v is a basis of V›.1
  By independent_not_mem_before, v k ∉ W
    := independent_not_mem_before (k := k) ‹v is a basis of V›.1
  By independent_snoc, c is linearly independent
    := independent_snoc ‹LinIndep b› this
  By dim_eq_length, dim U = ((List.ofFn v).take k.val).length + 1
    := dim_eq_length ⟨this, rfl⟩
  By dim_eq_length, dim W = ((List.ofFn v).take k.val).length
    := dim_eq_length ⟨‹LinIndep b›, rfl⟩
  By Arta.Almanac.FiniteSets.ofFn_take_length,
      dim U = k.val + 1 ∧ dim W = k.val, and call this hdims
    := by rw [← Arta.Almanac.FiniteSets.ofFn_take_length v k]; exact
      ⟨‹dim U = ((List.ofFn v).take k.val).length + 1›, this⟩
  We claim that ∀ i, D (b i) ∈ W
    Let i ∈ Fin ((List.ofFn v).take k.val).length
    By before_index, choose j ∈ Fin n such that j < k ∧ b i = v j
      := before_index i
    By 5.39, ∀ i, (span (upTo v i)) is invariant under T
      := (upper_triangular_conditions T ‹v is a basis of V›).1.mp ‹(ℳ(T, v)) is upper triangular›
    By 5.39, T (v j) ∈ span (upTo v j)
      := (upper_triangular_conditions T ‹v is a basis of V›).2.1.mp this j
    By initial_span_before, T (v j) ∈ W
      := initial_span_before v ‹j < k ∧ b i = v j›.1 this
    By 2.6, b i ∈ W
      := (span_smallest b).2.1 i
    By hW, ℳ(T, v) k k • b i ∈ W
      := hW.2.1 _ _ this
    By subspace_sub and hW, T (v j) - ℳ(T, v) k k • b i ∈ W
      := subspace_sub hW ‹T (v j) ∈ W› this
    By shifted_operator_apply, D (b i) ∈ W, as desired
      := by
        simp only [D]
        rw [shifted_operator_apply, ‹j < k ∧ b i = v j›.2]
        rw [‹j < k ∧ b i = v j›.2] at this
        exact this
  By upper_triangular_lowers, D (v k) ∈ W
    := upper_triangular_lowers ‹v is a basis of V› ‹(ℳ(T, v)) is upper triangular› (fun _ ↦ rfl) k
  By Arta.Almanac.FiniteSets.snoc_forall, ∀ i, D (c i) ∈ W
    := Arta.Almanac.FiniteSets.snoc_forall (P := P)
      (u := b) (x := v k) ‹∀ i, D (b i) ∈ W› this
  By map_span_into and hW, ∀ x ∈ U, D x ∈ W
    := map_span_into hW this
  Define f = fun x : U ↦
    (⟨D x, ‹∀ x ∈ U, D x ∈ W› _ x.property⟩ : W)
  We claim that ∀ x y, f (x + y) = f x + f y
    Let x, y : U
    We have D (x + y) = D x + D y
      := D.additivity x.val y.val
    By Subtype.ext, f (x + y) = f x + f y, as desired
      := Subtype.ext this
  We claim that ∀ a : F, ∀ x, f (a • x) = a • f x
    Let a ∈ F
    Let x : U
    We have D (a • x) = a • D x
      := D.homogeneity a x.val
    By Subtype.ext, f (a • x) = a • f x, as desired
      := Subtype.ext this
  Choose R : LinearMap U W such that
      ∀ x, R x = D x
    := ⟨⟨f, ‹∀ x y, f (x + y) = f x + f y›, this⟩, fun _ ↦ rfl⟩
  We have ∀ x, R x = D x, and call this hR
    := ‹∀ x, R x = D x›
  We have U is finite-dimensional
    := ⟨_, c, rfl⟩
  We have W is finite-dimensional
    := ⟨_, b, rfl⟩
  By restricted_space_finite_dimension and hU,
      (Set.univ : Set U) is finite-dimensional ∧
      dim (Set.univ : Set U) = dim U, and call this carrierU
    := restricted_space_finite_dimension hU ‹IsFiniteDimensional U›
  By restricted_space_finite_dimension and hW,
      (Set.univ : Set W) is finite-dimensional ∧
      dim (Set.univ : Set W) = dim W, and call this carrierW
    := restricted_space_finite_dimension hW ‹IsFiniteDimensional W›
  By hdims, dim W < dim U
    := by rw [hdims.1, hdims.2]; omega
  By carrierU and carrierW, dim (Set.univ : Set W) < dim (Set.univ : Set U)
    := by rw [carrierW.2, carrierU.2]; exact this
  By 3.22, carrierU and carrierW, ¬ (R is injective)
    := not_injective_of_lt carrierU.1 carrierW.1 this R
  Choose x : U such that ¬ (∀ y, R x = R y → x = y)
    := Classical.not_forall.mp this
  Choose y : U such that ¬ (R x = R y → x = y)
    := Classical.not_forall.mp ‹¬ (∀ y, R x = R y → x = y)›
  Then R x = R y ∧ x ≠ y
    := Classical.not_imp.mp ‹¬ (R x = R y → x = y)›
  We claim that (x : V) ≠ (y : V)
    Suppose (x : V) = (y : V)
    Then x = y
      := Subtype.ext this
    This is a contradiction
  We claim that x - (y : V) ≠ 0
    Suppose x - (y : V) = 0
    By sub_eq_zero, (x : V) = (y : V)
      := (sub_eq_zero _ _).mp this
    This is a contradiction
  By hR, D x = D y
    := by rw [← hR x, ← hR y, ‹R x = R y ∧ x ≠ y›.1]
  By linear_map_subtraction and sub_eq_zero, D (x - y) = 0
    := by rw [linear_map_subtraction D x.val y.val]; exact (sub_eq_zero _ _).mpr this
  By shifted_operator_apply,
      T (x - y) - ℳ(T, v) k k • (x - y) = 0
    := by rw [← shifted_operator_apply T _ _]; exact this
  By sub_eq_zero, T (x - y) = ℳ(T, v) k k • (x - y)
    := (sub_eq_zero _ _).mp this
  Hence (ℳ(T, v) k k) is an eigenvalue of T, as desired
    := ⟨(x : V) - (y : V), ‹(x : V) - (y : V) ≠ 0›, this⟩

Theorem 5.41 eigenvalues_upper_triangular (determination of eigenvalues from upper-triangular matrix)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is a basis of V.
  Suppose (ℳ(T, v)) is upper triangular.
  Then ∀ μ : F, μ is an eigenvalue of T ↔ ∃ k, ℳ(T, v) k k = μ.
Proof
  We have v is a basis of V, and call this hv
    := ‹IsBasis v V›
  We have (ℳ(T, v)) is upper triangular, and call this htri
    := ‹upper_triangular_matrix ℳ(T, v)›
  We have V is finite-dimensional, and call this hfinite
    := ⟨n, v, hv.2⟩
  Let μ ∈ F
  First suppose μ is an eigenvalue of T
    Define a = (fun k ↦ ℳ(T, v) k k)
    Define q = (fun z : F ↦ ∏ k, (z - a k))
    By scalar_product_ofFn, q = (fun z : F ↦ ((List.ofFn a).map (fun b ↦ z - b)).prod), and call this heval
      := funext (fun z ↦ (scalar_product_ofFn a z).symm)
    We have (q is a polynomial), and call this hq using linear_factors_polynomial and heval
      := by rw [heval]; exact linear_factors_polynomial (List.ofFn a)
    By linear_factors_polynomial,
        (fun z : F ↦ ((List.ofFn a).map (fun b ↦ z - b)).prod) is a polynomial
      := linear_factors_polynomial (List.ofFn a)
    We have q(T) = (fun z : F ↦ ((List.ofFn a).map (fun b ↦ z - b)).prod)(T)
        using polynomialEvaluation_congr, hq and heval
      := polynomialEvaluation_congr T hq this heval
    By polyApply_linear_factors and Arta.Almanac.FiniteSets.map_ofFn,
        q(T) = (List.ofFn (fun k ↦ T - a k • I)).foldr (fun R S ↦ R ⋅ S) I
      := by rw [this,
        polyApply_linear_factors, Arta.Almanac.FiniteSets.map_ofFn]
    By 5.40, hv and htri, q(T) = 0
      := by rw [this]; exact upper_triangular_equation hv htri (fun _ ↦ rfl)
    By 5.29, hfinite and hq, choose s : F → F such that
        s is a polynomial ∧ ∀ z, q z = minimalPolynomial T z ⋅ s z
      := (polyApply_eq_zero_iff hfinite T hq).mp this
    By 5.27 and hfinite, minimalPolynomial T μ = 0
      := (zeros_minimalPolynomial hfinite T μ).mpr ‹eigenvalue μ T›
    Then q μ = 0
      := by rw [‹PolynomialFunction s ∧ ∀ z, q z = minimalPolynomial T z ⋅ s z›.2 μ, this]; ring
    By scalar_product_zero, ∃ k, ℳ(T, v) k k = μ, as desired
      := (scalar_product_zero a μ).mp this
  Conversely, suppose ∃ k, ℳ(T, v) k k = μ
    Choose k ∈ Fin n such that ℳ(T, v) k k = μ
      := this
    By upper_triangular_diagonal_eigenvalue, hv and htri, (ℳ(T, v) k k) is an eigenvalue of T
      := upper_triangular_diagonal_eigenvalue (k := k) hv htri
    Hence μ is an eigenvalue of T, as desired
      := by rw [← ‹ℳ(T, v) k k = μ›]; exact this

Theorem operators_equal (operators agreeing on every vector are equal)
  Let S and T be linear maps from V to V.
  Suppose ∀ x : V, S x = T x.
  Then S = T.
Proof
  Because (∀ x : V, S x = T x), S.toFun = T.toFun
    := funext ‹∀ x : V, S x = T x›
  Hence S = T, as desired
    := (LinearMap.mk.injEq S.toFun S.additivity S.homogeneity T.toFun T.additivity T.homogeneity).mpr
      this

Theorem carrier_initial_span (an initial span in a subspace is an initial span in the ambient space)
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Let n ∈ ℕ.
  Let b : Fin n → U.
  Let k ∈ Fin n.
  Then ∀ x, x ∈ span (upTo b k) → (x : V) ∈ span (upTo (fun j ↦ (b j : V)) k).
Proof
  Let x
  Suppose x ∈ span (upTo b k)
  Define v = fun i ↦ (b i : V)
  Choose a : Fin n → F such that x = ∑ j, a j • upTo b k j
    := ‹x ∈ span (upTo b k)›
  By Arta.Almanac.FiniteSums.sum_map, x = ∑ j, a j • ((upTo b k j : U) : V)
    := by
      rw [this]
      exact Arta.Almanac.FiniteSums.sum_map Finset.univ (f := fun y : U ↦ (y : V))
        (fun j ↦ a j • upTo b k j) rfl (fun _ _ ↦ rfl)
  We claim that ∀ j, upTo b k j = upTo v k j
    Let j ∈ Fin n
    We consider the cases of j ≤ k
    Case j ≤ k
      Then upTo b k j = upTo v k j, as desired
        := by simp only [upTo, ite_eq_left this]; exact rfl
    Case ¬ j ≤ k
      Then upTo b k j = upTo v k j, as desired
        := by simp only [upTo, ite_eq_right this]; exact rfl
  We claim that ∀ j, a j • upTo b k j = a j • upTo v k j
    Let j ∈ Fin n
    Then a j • upTo b k j = a j • upTo v k j, as desired
      := by rw [‹∀ j, ((upTo b k j : U) : V) = upTo v k j› j]
  We have x = ∑ j, a j • upTo v k j
    := by
      rw [‹(x : V) = ∑ j, a j • ((upTo b k j : U) : V)›]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
  Then (x : V) ∈ span (upTo v k), as desired
    := ⟨a, this⟩

Lemma vector_sub_add (adding back a subtracted vector)
  Let x, y ∈ V.
  Then (x - y) + y = x.
Proof
  We have -y + y = 0
    := by rw [VectorSpace.commutativity (-y) y]; exact inverse_equation y
  Then (x - y) + y = x + (-y + y)
                     := VectorSpace.associativity x (-y) y
                   = x + 0
                     := by rw [this]
                   = x, as desired
                     := VectorSpace.additive_identity x

Lemma shifted_range_invariant (the range of T minus a scalar is invariant)
  Let T be a linear map from V to V.
  Let a ∈ F.
  Then (range (T - a • I)) is invariant under T.
Proof
  By linear_factor_polynomial, (fun z : F ↦ z - a) is a polynomial
    := linear_factor_polynomial a
  By 5.18 and this, (range ((fun z : F ↦ z - a)(T))) is invariant under T
    := (null_range_invariant T this).2
  By polyApply_linear_factor, (range (T - a • I)) is invariant under T, as desired
    := by rw [polyApply_linear_factor] at this; exact this

Lemma product_zero_on_shifted_range (removing one factor annihilates the range of that factor)
  Let T be a linear map from V to V.
  Let a ∈ F and l ∈ List F.
  Suppose (fun z : F ↦ ((a :: l).map (fun b ↦ z - b)).prod)(T) = 0.
  Then ∀ u ∈ range (T - a • I (V := V)), (fun z : F ↦ (l.map (fun b ↦ z - b)).prod)(T) u = 0.
Proof
  Define p = fun z : F ↦ z - a
  Define q = fun z : F ↦ (l.map (fun b ↦ z - b)).prod
  By linear_factor_polynomial, p is a polynomial
    := linear_factor_polynomial a
  By linear_factors_polynomial, q is a polynomial
    := linear_factors_polynomial l
  By 5.17, (p ⋅ q)(T) = (p(T)) ⋅ (q(T)) ∧
        (p(T)) ⋅ (q(T)) = (q(T)) ⋅ (p(T))
    := polyApply_mul T ‹PolynomialFunction p› this
  We have (q(T)) ⋅ (p(T)) = 0
    := by
      rw [← this.2, ← this.1]
      exact ‹(fun z : F ↦ ((a :: l).map (fun b ↦ z - b)).prod)(T) = 0›
  By polyApply_linear_factor, (q(T)) ⋅ (T - a • I (V := V)) = 0
    := by rw [← polyApply_linear_factor T a]; exact this
  Let u ∈ V
  Suppose u ∈ range (T - a • I (V := V))
  Choose v ∈ V such that (T - a • I (V := V)) v = u
    := this
  We have ((q(T)) ⋅ (T - a • I (V := V))) v = 0 using map_zero
    := by
      rw [‹(q(T)) ⋅ (T - a • I) = 0›]
      exact map_zero_spec v
  Then q(T) u = 0, as desired
    := by rw [← ‹(T - a • I (V := V)) v = u›]; exact this

Lemma polynomial_zero_restriction (an annihilating polynomial on a subspace annihilates the restriction)
  Let T be a linear map from V to V.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is invariant under T.
  Let p : F → F.
  Suppose p is a polynomial.
  Suppose ∀ u ∈ U, p(T) u = 0.
  Then p(T|_U) = 0.
Proof
  We claim that ∀ u : U, p(T|_U) u =
      (0 : LinearMap U U) u
    Let u : U
    By polyApply_restrict_apply, p(T|_U) u = p(T) u
      := polyApply_restrict_apply ‹Subspace U› ‹invariant_subspace U T› ‹PolynomialFunction p› u
    We have (p(T|_U) u : V) = 0
      := by rw [this]; exact ‹∀ u ∈ U, p(T) u = 0› u u.property
    By Subtype.ext, p(T|_U) u = 0
      := Subtype.ext this
    By map_zero, p(T|_U) u =
        (0 : LinearMap U U) u
      := by rw [this]; exact (map_zero_spec u).symm
  By operators_equal, p(T|_U) = 0, as desired
    := operators_equal this

Lemma initial_span_append_first (initial spans in the first part of an appended list)
  Let n, m ∈ ℕ and u : Fin n → V and v : Fin m → V and k ∈ Fin n.
  Then span (upTo u k) ⊆ span (upTo (Fin.append u v) (Fin.castAdd m k)).
Proof
  Define W = span (upTo (Fin.append u v) (Fin.castAdd m k))
  By 2.6, W is a subspace of V
    := (span_smallest _).1
  We claim that ∀ j, upTo u k j ∈ W
    Let j ∈ Fin n
    We consider the cases of j ≤ k
    Case j ≤ k
      We have Fin.castAdd m j ≤ Fin.castAdd m k
        := this
      By initial_span_member, (Fin.append u v) (Fin.castAdd m j) ∈ W
        := initial_span_member (Fin.append u v) this
      By Arta.Almanac.FiniteSets.append_left, u j ∈ W
        := by rw [Arta.Almanac.FiniteSets.append_left] at this; exact this
      Then upTo u k j ∈ W
        := by rw [upTo, ite_eq_left ‹j ≤ k›]; exact this
    Case ¬ j ≤ k
      We have 0 ∈ W
        := ‹Subspace W›.2.2.1
      Then upTo u k j ∈ W
        := by rw [upTo, ite_eq_right ‹¬ j ≤ k›]; exact this
  By 2.6, span (upTo u k) ⊆ span (upTo (Fin.append u v) (Fin.castAdd m k)), as desired
    := (span_smallest (upTo u k)).2.2 W ‹Subspace W› this

Lemma span_before_append_second (the first part lies in every initial span of the second part)
  Let n, m ∈ ℕ and u : Fin n → V and v : Fin m → V and k ∈ Fin m.
  Then span u ⊆ span (upTo (Fin.append u v) (Fin.natAdd n k)).
Proof
  Define W = span (upTo (Fin.append u v) (Fin.natAdd n k))
  By 2.6, W is a subspace of V
    := (span_smallest _).1
  We claim that ∀ j, u j ∈ W
    Let j ∈ Fin n
    We have Fin.castAdd m j ≤ Fin.natAdd n k
      := (show j.val ≤ n + k.val from by omega)
    By initial_span_member, (Fin.append u v) (Fin.castAdd m j) ∈ W
      := initial_span_member (Fin.append u v) this
    By Arta.Almanac.FiniteSets.append_left, u j ∈ W
      := by rw [Arta.Almanac.FiniteSets.append_left] at this; exact this
  By 2.6, span u ⊆ span (upTo (Fin.append u v) (Fin.natAdd n k)), as desired
    := (span_smallest u).2.2 W ‹Subspace W› this

Lemma triangular_basis_extension (extending a triangular basis of the shifted range)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let a ∈ F and U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is invariant under T.
  Suppose U = range (T - a • I (V := V)).
  Let m ∈ ℕ and u : Fin m → U.
  Suppose u is a basis of U.
  Suppose (ℳ((T|_U), u)) is upper triangular.
  Then ∃ n : ℕ, ∃ v : Fin n → V,
    v is a basis of V ∧ (ℳ(T, v)) is upper triangular.
Proof
  Define b = fun j ↦ (u j : V)
  By carrier_basis_in_subspace, b is a basis of U
    := carrier_basis_in_subspace U ‹Subspace U› ‹u is a basis of U›
  By 2.32, choose r ∈ ℕ such that ∃ w : Fin r → V,
      (the list b 0, …, b (m - 1), w 0, …, w (r - 1)) is a basis of V
    := extend_to_basis ‹IsFiniteDimensional V› ‹IsBasis b U›.1
  Choose w : Fin r → V such that (the list b 0, …, b (m - 1), w 0, …, w (r - 1)) is a basis of V
    := this
  Define v = the list b 0, …, b (m - 1), w 0, …, w (r - 1)
  We have v is a basis of V, and call this hv
    := ‹IsBasis (Fin.append b w) V›
  We claim that ∀ j : Fin m, T (v (Fin.castAdd r j)) ∈ span (upTo v (Fin.castAdd r j))
    Let j ∈ Fin m
    By 5.39, ∀ i, (span (upTo u i)) is invariant under (T|_U)
      := (upper_triangular_conditions (T|_U) ‹u is a basis of U›).1.mp ‹(ℳ((T|_U), u)) is upper triangular›
    By 5.39, (T|_U) (u j) ∈ span (upTo u j)
      := (upper_triangular_conditions (T|_U) ‹u is a basis of U›).2.1.mp this j
    By carrier_initial_span, ((T|_U) (u j) : V) ∈ span (upTo b j)
      := carrier_initial_span (b := u) (k := j) ‹Subspace U› _ this
    By restrictOp, (T|_U) (u j) = T (b j)
      := restrictOp_spec (T := T) (U := U) ‹Subspace U› ‹invariant_subspace U T› (u j)
    Hence T (b j) ∈ span (upTo b j)
      := by rw [← this]; exact ‹((T|_U) (u j) : V) ∈ span (upTo b j)›
    By initial_span_append_first, T (b j) ∈ span (upTo v (Fin.castAdd r j))
      := initial_span_append_first b w j this
    By Arta.Almanac.FiniteSets.append_left, T (v (Fin.castAdd r j)) ∈ span (upTo v (Fin.castAdd r j))
      := by simp only [v, Arta.Almanac.FiniteSets.append_left]; exact this
  We claim that ∀ j : Fin r, T (v (Fin.natAdd m j)) ∈ span (upTo v (Fin.natAdd m j))
    Let j ∈ Fin r
    Define W = span (upTo v (Fin.natAdd m j))
    By 2.6, W is a subspace of V
      := (span_smallest _).1
    We have (T - a • I (V := V)) (w j) ∈ U
      := by rw [‹U = range (T - a • I)›]; exact ⟨w j, rfl⟩
    We have (T - a • I (V := V)) (w j) ∈ span b
      := by rw [‹IsBasis b U›.2]; exact this
    By span_before_append_second, (T - a • I (V := V)) (w j) ∈ W
      := span_before_append_second b w j this
    By initial_span_member, v (Fin.natAdd m j) ∈ W
      := initial_span_member v (by omega)
    By Arta.Almanac.FiniteSets.append_right, w j ∈ W
      := by simp only [v, Arta.Almanac.FiniteSets.append_right] at this; exact this
    We have a • w j ∈ W
      := ‹Subspace W›.2.1 a (w j) this
    We have (T - a • I (V := V)) (w j) + a • w j ∈ W
      := ‹Subspace W›.1 _ ‹(T - a • I (V := V)) (w j) ∈ W› _ this
    By shifted_operator_apply and vector_sub_add, T (w j) ∈ W
      := by rw [shifted_operator_apply, vector_sub_add] at this; exact this
    By Arta.Almanac.FiniteSets.append_right, T (v (Fin.natAdd m j)) ∈ span (upTo v (Fin.natAdd m j))
      := by simp only [v, Arta.Almanac.FiniteSets.append_right]; exact this
  By Arta.Almanac.FiniteSets.forall_append_indices, ∀ k, T (v k) ∈ span (upTo v k)
    := Arta.Almanac.FiniteSets.forall_append_indices
      ‹∀ j : Fin m, T (v (Fin.castAdd r j)) ∈ span (upTo v (Fin.castAdd r j))› this
  By 5.39 and hv, ∀ k, (span (upTo v k)) is invariant under T
    := (upper_triangular_conditions T hv).2.1.mpr this
  By 5.39 and hv, (ℳ(T, v)) is upper triangular
    := (upper_triangular_conditions T hv).1.mpr this
  By hv, ∃ n : ℕ, ∃ v : Fin n → V,
      v is a basis of V ∧ (ℳ(T, v)) is upper triangular, as desired
    := ⟨m + r, v, hv, this⟩

Lemma one_annihilator_zero_space (the constant one annihilates only the zero space)
  Let T be a linear map from V to V.
  Suppose (fun _ : F ↦ 1)(T) = 0.
  Then ∀ x : V, x = 0.
Proof
  By polyApply_constant, (fun _ : F ↦ 1)(T) = 1 • I
    := polyApply_constant T 1
  We have I (V := V) = 1 • I
                            := (VectorSpace.multiplicative_identity I).symm
                     = (fun _ : F ↦ 1)(T)
                       := this.symm
                     = 0
                       := ‹(fun _ : F ↦ 1)(T) = 0›
  Let x ∈ V
  By I and map_zero, x = 0, as desired
    := by rw [← map_id_spec x, ‹I = 0›]; exact map_zero_spec x

Lemma triangular_of_linear_factors (an annihilating product gives a triangular basis)
  Let l ∈ List F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Suppose (fun z : F ↦ (l.map (fun a ↦ z - a)).prod)(T) = 0.
  Then ∃ n : ℕ, ∃ v : Fin n → V,
    v is a basis of V ∧ (ℳ(T, v)) is upper triangular.
Proof
  We use induction on l, for every V
  Case nil
    By one_annihilator_zero_space, ∀ x : V, x = 0
      := one_annihilator_zero_space ‹(fun _ : F ↦ (1 : F))(T) = 0›
    By Arta.Almanac.Sets.eq_univ_of_forall, ({0} : Set V) = Set.univ
      := Arta.Almanac.Sets.eq_univ_of_forall this
    By zero_space_basis, (fun _ : Fin 0 ↦ 0) is a basis of V
      := by rw [← this]; exact zero_space_basis
    We claim that (ℳ(T, fun _ : Fin 0 ↦ 0)) is upper triangular
      Let j, k ∈ Fin 0
      Suppose k < j
      Then ℳ(T, fun _ : Fin 0 ↦ 0) j k = 0
        := Fin.elim0 j
    Then ∃ n : ℕ, ∃ v : Fin n → V,
        v is a basis of V ∧ (ℳ(T, v)) is upper triangular, as desired
      := ⟨0, fun _ ↦ 0, ‹IsBasis (fun _ : Fin 0 ↦ 0) V›, this⟩
  Case cons a l
    Define U = range (T - a • I)
    By 3.18, U is a subspace of V
      := range_subspace (T - a • I)
    By shifted_range_invariant, U is invariant under T
      := shifted_range_invariant T a
    By 2.25, U is finite-dimensional
      := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
    By finite_subspace_carrier, (Set.univ : Set U) is finite-dimensional
      := finite_subspace_carrier ‹Subspace U› ‹IsFiniteDimensional U›
    By product_zero_on_shifted_range, ∀ u ∈ U, (fun z : F ↦ (l.map (fun b ↦ z - b)).prod)(T) u = 0
      := product_zero_on_shifted_range
        ‹(fun z : F ↦ ((a :: l).map (fun b ↦ z - b)).prod)(T) = 0›
    By linear_factors_polynomial, (fun z : F ↦ (l.map (fun b ↦ z - b)).prod) is a polynomial
      := linear_factors_polynomial l
    By polynomial_zero_restriction,
        (fun z : F ↦ (l.map (fun b ↦ z - b)).prod)(T|_U) = 0
      := polynomial_zero_restriction ‹Subspace U› ‹invariant_subspace U T› this
        ‹∀ u ∈ U, (fun z : F ↦ (l.map (fun b ↦ z - b)).prod)(T) u = 0›
    By the induction hypothesis, choose m ∈ ℕ such that ∃ u : Fin m → U,
        u is a basis of U ∧ (ℳ((T|_U), u)) is upper triangular
      := ih (V := U) (T := (T|_U))
        ‹IsFiniteDimensional (Set.univ : Set U)› this
    Choose u : Fin m → U such that
        u is a basis of U ∧ (ℳ((T|_U), u)) is upper triangular
      := this
    By triangular_basis_extension, ∃ n : ℕ, ∃ v : Fin n → V,
        v is a basis of V ∧ (ℳ(T, v)) is upper triangular, as desired
      := triangular_basis_extension ‹IsFiniteDimensional V›
        ‹Subspace U› ‹invariant_subspace U T› rfl this.1 this.2

Theorem 5.44 upper_triangular_iff (necessary and sufficient condition to have an upper-triangular matrix)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then (∃ n : ℕ, ∃ v : Fin n → V,
    v is a basis of V ∧ (ℳ(T, v)) is upper triangular) ↔
      ∃ m : ℕ, ∃ μ : Fin m → F, ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k).
Proof
  First suppose ∃ n : ℕ, ∃ v : Fin n → V,
      v is a basis of V ∧ (ℳ(T, v)) is upper triangular
    Choose n ∈ ℕ such that ∃ v : Fin n → V,
        v is a basis of V ∧ (ℳ(T, v)) is upper triangular
      := this
    Choose v : Fin n → V such that v is a basis of V ∧ (ℳ(T, v)) is upper triangular
      := this
    Define α = diagonal ℳ(T, v)
    Define l = List.ofFn α
    Define q = fun z : F ↦ (l.map (fun a ↦ z - a)).prod
    By 5.40, (List.ofFn (fun k ↦ T - α k • I)).foldr (fun R S ↦ R ⋅ S) I = 0
      := upper_triangular_equation ‹IsBasis v V ∧ upper_triangular_matrix ℳ(T, v)›.1
        ‹IsBasis v V ∧ upper_triangular_matrix ℳ(T, v)›.2 (fun _ ↦ rfl)
    By polyApply_linear_factors and Arta.Almanac.FiniteSets.map_ofFn, q(T) = 0
      := by rw [polyApply_linear_factors, Arta.Almanac.FiniteSets.map_ofFn]; exact this
    By linear_factors_polynomial, q is a polynomial
      := linear_factors_polynomial l
    By 5.29, choose r : F → F such that
        r is a polynomial ∧ ∀ z : F, q z = minimalPolynomial T z ⋅ r z
      := (polyApply_eq_zero_iff ‹IsFiniteDimensional V› T this).mp ‹q(T) = 0›
    By 5.24, (minimalPolynomial T) is monic
      := ((minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›).1
    Choose s ∈ List F such that s.Sublist l ∧ ∀ z : F, minimalPolynomial T z = (s.map (fun a ↦ z - a)).prod
        using monic_divisor_linear_factors
      := monic_divisor_linear_factors l (minimalPolynomial T) r ‹monic (minimalPolynomial T)›
        ‹PolynomialFunction r ∧ ∀ z : F, q z = minimalPolynomial T z ⋅ r z›.1
        ‹PolynomialFunction r ∧ ∀ z : F, q z = minimalPolynomial T z ⋅ r z›.2
    We claim that ∀ z : F, minimalPolynomial T z = ∏ k, (z - s.get k)
      Let z ∈ F
      By scalar_product_ofFn and Arta.Almanac.FiniteSets.list_enumeration,
          (s.map (fun a ↦ z - a)).prod = ∏ k, (z - s.get k)
        := by rw [← scalar_product_ofFn s.get z, Arta.Almanac.FiniteSets.list_enumeration]
      Then minimalPolynomial T z = ∏ k, (z - s.get k)
        := by rw [‹s.Sublist l ∧ ∀ z : F, minimalPolynomial T z = (s.map (fun a ↦ z - a)).prod›.2 z]; exact this
    Then ∃ m : ℕ, ∃ μ : Fin m → F, ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k), as desired
      := ⟨s.length, s.get, this⟩
  Conversely, suppose ∃ m : ℕ, ∃ μ : Fin m → F, ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)
    Choose m ∈ ℕ such that ∃ μ : Fin m → F, ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)
      := this
    Choose μ : Fin m → F such that ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)
      := this
    We claim that ∀ z : F, minimalPolynomial T z = ((List.ofFn μ).map (fun a ↦ z - a)).prod
      Let z ∈ F
      By scalar_product_ofFn, minimalPolynomial T z = ((List.ofFn μ).map (fun a ↦ z - a)).prod
        := by rw [‹∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)› z, scalar_product_ofFn μ z]
    By 5.24, (minimalPolynomial T)(T) = 0
      := ((minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›).2.1
    We have minimalPolynomial T = (fun z : F ↦ ((List.ofFn μ).map (fun a ↦ z - a)).prod)
      := funext ‹∀ z : F, minimalPolynomial T z = ((List.ofFn μ).map (fun a ↦ z - a)).prod›
    By minimalPolynomial_polynomial, (minimalPolynomial T) is a polynomial
      := minimalPolynomial_polynomial ‹IsFiniteDimensional V› T
    By linear_factors_polynomial,
        (fun z : F ↦ ((List.ofFn μ).map (fun a ↦ z - a)).prod) is a polynomial
      := linear_factors_polynomial (List.ofFn μ)
    We have (minimalPolynomial T)(T) = (fun z : F ↦ ((List.ofFn μ).map (fun a ↦ z - a)).prod)(T)
        using polynomialEvaluation_congr
      := polynomialEvaluation_congr T ‹PolynomialFunction (minimalPolynomial T)› this
        ‹minimalPolynomial T = (fun z : F ↦ ((List.ofFn μ).map (fun a ↦ z - a)).prod)›
    Hence (fun z : F ↦ ((List.ofFn μ).map (fun a ↦ z - a)).prod)(T) = 0
      := by rw [← this]; exact ‹(minimalPolynomial T)(T) = 0›
    By triangular_of_linear_factors, ∃ n : ℕ, ∃ v : Fin n → V,
        v is a basis of V ∧ (ℳ(T, v)) is upper triangular, as desired
      := triangular_of_linear_factors (l := List.ofFn μ) ‹IsFiniteDimensional V› this

end UpperTriangularOperators

Theorem 5.47 complex_upper_triangular (if F = ℂ, then every operator on V has an upper-triangular matrix)
  Let W be a vector space over ℂ.
  Suppose W is finite-dimensional.
  Let T be a linear map from W to W.
  Then ∃ n : ℕ, ∃ v : Fin n → W,
    v is a basis of W ∧ (ℳ(T, v)) is upper triangular.
Proof
  By minimalPolynomial_factors, choose m ∈ ℕ such that ∃ μ : Fin m → ℂ,
      (∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)) ∧
        ∀ a : ℂ, a is an eigenvalue of T ↔ ∃ k, μ k = a
    := minimalPolynomial_factors ‹IsFiniteDimensional W› T
  Choose μ ∈ Fin m → ℂ such that
      (∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)) ∧
        ∀ a : ℂ, a is an eigenvalue of T ↔ ∃ k, μ k = a
    := ‹∃ μ : Fin m → ℂ, (∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)) ∧
      ∀ a : ℂ, eigenvalue a T ↔ ∃ k, μ k = a›
  By 5.44, ∃ n : ℕ, ∃ v : Fin n → W,
      v is a basis of W ∧ (ℳ(T, v)) is upper triangular, as desired
    := (upper_triangular_iff ‹IsFiniteDimensional W› T).mpr ⟨m, μ, this.1⟩

end Corpus.Axler
