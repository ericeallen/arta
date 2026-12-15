import Corpus.Axler.Ch7C

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field
open scoped BigOperators Classical

open Arta.Almanac.Identifications

open RCLike (re im)

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.
-- LADR 1.1, lines 626–627: "we think of 𝐑 as a subset of 𝐂";
-- with 1.6, line 731: "Throughout this book, 𝐅 stands for either 𝐑 or 𝐂."
Throughout, we think of ℝ as a subfield of F.
Throughout, let V be an inner product space over F.
Throughout, let W be an inner product space over F.

Definition 7.44 IsIsometry (isometry)
  Let S be a linear map from V to W.
  S is an isometry iff ∀ v : V, ‖S v‖ = ‖v‖.

Theorem matrix_entry_inner
  Let S be a linear map from V to W.
  Let n, m ∈ ℕ and e : Fin n → V and f : Fin m → W.
  Suppose e is a basis of V.
  Suppose IsOrthonormalBasis Set.univ f.
  Then ∀ j k, matrixOf S e f j k = ⟪S (e k), f j⟫.
Proof
  Let j ∈ Fin m
  Let k ∈ Fin n
  We have S (e k) = ∑ i, matrixOf S e f i k • f i using 3.31
    := (matrixOf_spec S e f).1 ⟨‹IsBasis e Set.univ›, ‹IsOrthonormalBasis Set.univ f›.2⟩ k
  We have S (e k) = ∑ i, ⟪S (e k), f i⟫ • f i using 6.30
    := (orthonormal_expansion (S (e k)) (S (e k)) ‹IsOrthonormalBasis Set.univ f›).1
  We have ∃! a : Fin m → F, S (e k) = ∑ i, a i • f i using 2.28
    := (isBasis_iff_unique f).mp ‹IsOrthonormalBasis Set.univ f›.2 (S (e k))
  We have (fun i ↦ matrixOf S e f i k) = (fun i ↦ ⟪S (e k), f i⟫)
      using Arta.Almanac.Logic.unique_equal
    := Arta.Almanac.Logic.unique_equal this
      ‹S (e k) = ∑ i, matrixOf S e f i k • f i› ‹S (e k) = ∑ i, ⟪S (e k), f i⟫ • f i›
  Then matrixOf S e f j k = ⟪S (e k), f j⟫
    := congrFun this j

Theorem inner_matrix_columns
  Let S be a linear map from V to W.
  Let n, m ∈ ℕ and e : Fin n → V and f : Fin m → W.
  Suppose e is a basis of V.
  Suppose IsOrthonormalBasis Set.univ f.
  Then ∀ j k, ⟪S (e j), S (e k)⟫ = InnerProductSpace.inner_product (self := euclideanInnerSpace m) (col (matrixOf S e f) j) (col (matrixOf S e f) k).
Proof
  Let j, k ∈ Fin n
  We have ⟪S (e j), S (e k)⟫ = ∑ i, ⟪S (e j), f i⟫ ⋅ star ⟪S (e k), f i⟫ using 6.30
    := (orthonormal_expansion (S (e j)) (S (e k)) ‹IsOrthonormalBasis Set.univ f›).2.2
  We claim that ∀ i, ⟪S (e j), f i⟫ ⋅ star ⟪S (e k), f i⟫ =
      matrixOf S e f i j ⋅ star (matrixOf S e f i k)
    Let i ∈ Fin m
    Then ⟪S (e j), f i⟫ ⋅ star ⟪S (e k), f i⟫ =
        matrixOf S e f i j ⋅ star (matrixOf S e f i k) using matrix_entry_inner
      := by rw [matrix_entry_inner S ‹IsBasis e Set.univ› ‹IsOrthonormalBasis Set.univ f› i j,
        matrix_entry_inner S ‹IsBasis e Set.univ› ‹IsOrthonormalBasis Set.univ f› i k]
  Then ⟪S (e j), S (e k)⟫ = InnerProductSpace.inner_product (self := euclideanInnerSpace m) (col (matrixOf S e f) j) (col (matrixOf S e f) k)
      using Arta.Almanac.FiniteSums.sum_equal
    := by
      rw [‹⟪S (e j), S (e k)⟫ = ∑ i, ⟪S (e j), f i⟫ ⋅ star ⟪S (e k), f i⟫›]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)

Theorem isometry_of_orthonormal_images
  Let S be a linear map from V to W.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis Set.univ e.
  Suppose (fun k ↦ S (e k)) is orthonormal.
  Then S is an isometry.
Proof
  Let v ∈ V
  Define a = fun k ↦ ⟪v, e k⟫
  Define f = fun k ↦ S (e k)
  We have v = ∑ k, ⟪v, e k⟫ • e k using 6.30
    := (orthonormal_expansion v v ‹IsOrthonormalBasis Set.univ e›).1
  We have S v = S (∑ k, ⟪v, e k⟫ • e k)
                := congrArg S this
              = ∑ k, ⟪v, e k⟫ • S (e k) using linear_map_combination
                := linear_map_combination S e a
  We have ‖S v‖ ^ 2 = ∑ k, ‖⟪v, e k⟫‖ ^ 2 using 6.24
    := by
      rw [‹S v = ∑ k, ⟪v, e k⟫ • S (e k)›]
      exact norm_sq_orthonormal_combination ‹IsOrthonormal f› a
  We have ‖v‖ ^ 2 = ∑ k, ‖⟪v, e k⟫‖ ^ 2 using 6.30
    := (orthonormal_expansion v v ‹IsOrthonormalBasis Set.univ e›).2.1
  We have 0 ≤ re ⟪S v, S v⟫
    := inner_self_nonnegative (S v)
  We have 0 ≤ ‖S v‖ using Arta.Almanac.Reals.sqrt_nonnegative
    := Arta.Almanac.Reals.sqrt_nonnegative this
  We have 0 ≤ re ⟪v, v⟫
    := inner_self_nonnegative v
  We have 0 ≤ ‖v‖ using Arta.Almanac.Reals.sqrt_nonnegative
    := Arta.Almanac.Reals.sqrt_nonnegative this
  Hence ‖S v‖ = ‖v‖, as desired
    := by nlinarith

Theorem adjoint_twice
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let S be a linear map from V to W.
  Then adjoint (adjoint S) = S.
Proof
  By 7.5, adjoint (adjoint S) = S
    := (adjoint_properties (U := V) ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹IsFiniteDimensional V› S).2.2.1

Theorem adjoint_gram_selfAdjoint
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let S be a linear map from V to W.
  Then (adjoint S ⋅ S) is self-adjoint.
Proof
  We have adjoint (adjoint S ⋅ S) = adjoint S ⋅ adjoint (adjoint S) using 7.5
    := (adjoint_properties (U := V) ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹IsFiniteDimensional V› S).2.2.2.1 (adjoint S)
  We have adjoint (adjoint S) = S using adjoint_twice
    := adjoint_twice ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› S
  Then (adjoint S ⋅ S) is self-adjoint
    := by rw [IsSelfAdjoint,
      ‹adjoint (adjoint S ⋅ S) = adjoint S ⋅ adjoint (adjoint S)›, this]

Theorem selfAdjoint_identity_difference
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is self-adjoint.
  Then (I + (-1 : F) • T) is self-adjoint.
Proof
  We have adjoint (I + (-1 : F) • T) = adjoint I + adjoint ((-1 : F) • T) using 7.5
    := (adjoint_properties (U := V) ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V› ((-1 : F) • T)).1 I
  We have adjoint ((-1 : F) • T) = star (-1 : F) • adjoint T using 7.5
    := (adjoint_properties (U := V) ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V› T).2.1 (-1)
  We have adjoint (I (V := V)) = I using 7.5
    := (adjoint_properties (U := V) ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V› T).2.2.2.2.1
  Then (I + (-1 : F) • T) is self-adjoint using conjugate_neg_one
    := by rw [IsSelfAdjoint,
      ‹adjoint (I + (-1) • T) = adjoint I + adjoint ((-1) • T)›,
      ‹adjoint ((-1) • T) = star (-1) • adjoint T›, this,
      conjugate_neg_one, ← ‹IsSelfAdjoint T›]

Theorem 7.49 isometry_characterizations (characterizations of isometries)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let S be a linear map from V to W.
  Let n, m ∈ ℕ and e : Fin n → V and f : Fin m → W.
  Suppose IsOrthonormalBasis V e.
  Suppose IsOrthonormalBasis W f.
  Then the following are equivalent:
    (a) S is an isometry;
    (b) adjoint S ⋅ S = I;
    (c) ∀ u v : V, ⟪S u, S v⟫ = ⟪u, v⟫;
    (d) (fun k ↦ S (e k)) is orthonormal;
    (e) (col (matrixOf S e f)) is orthonormal.
Proof
  Define images = fun k ↦ S (e k)
  First suppose (a) holds
    Define Q = I + (-1 : F) • (adjoint S ⋅ S)
    We have (adjoint S ⋅ S) is self-adjoint using adjoint_gram_selfAdjoint
      := adjoint_gram_selfAdjoint ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional W› ‹W ≠ {0}› S
    We have Q is self-adjoint using selfAdjoint_identity_difference
      := selfAdjoint_identity_difference ‹IsFiniteDimensional V›
        ‹V ≠ {0}› this
    We have adjoint (adjoint S) = S using adjoint_twice
      := adjoint_twice ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional W› ‹W ≠ {0}› S
    We claim that ∀ v : V, ⟪Q v, v⟫ = 0
      Let v ∈ V
      We have ‖S v‖ = ‖v‖
        := ‹IsIsometry S› v
      We have re ⟪S v, S v⟫ = re ⟪v, v⟫ using norm_square_inner
        := by rw [← norm_square_inner, ← norm_square_inner, this]
      We have im ⟪S v, S v⟫ = im ⟪v, v⟫
        := by rw [(InnerProductSpace.inner_product_laws.1 (S v)).1,
          (InnerProductSpace.inner_product_laws.1 v).1]
      We have ⟪S v, S v⟫ = ⟪v, v⟫ using scalar_equal_of_parts
        := scalar_equal_of_parts ‹RCLike.re ⟪S v, S v⟫ = RCLike.re ⟪v, v⟫› this
      We have ⟪adjoint S (S v), v⟫ = ⟪S v, S v⟫ using 7.1
        := by rw [(adjoint_spec (adjoint S)).1 ‹IsFiniteDimensional W› (S v) v,
          ‹adjoint (adjoint S) = S›]
      Then ⟪Q v, v⟫ = 0 using inner_add_left and inner_scale_left
        := by rw [map_add_apply, map_smul_apply, map_comp_spec, map_id_spec,
          inner_add_left, inner_scale_left,
          this, ‹⟪S v, S v⟫ = ⟪v, v⟫›]; ring
    By 7.16, Q = 0
      := (selfAdjoint_inner_self_eq_zero ‹IsFiniteDimensional V›
        ‹V ≠ {0}› ‹IsSelfAdjoint Q›).mp this
    We claim that ∀ v : V, (adjoint S ⋅ S) v = I v
      Let v ∈ V
      We have Q v = 0
        := by rw [‹Q = 0›, map_zero_apply]
      We have Q v = v + (-1) • (adjoint S ⋅ S) v
        := by rw [map_add_apply, map_id_spec, map_smul_apply]
      We have v + (-1) • (adjoint S ⋅ S) v = 0
        := this.symm.trans ‹Q v = 0›
      We have v - (adjoint S ⋅ S) v = 0 using 1.32
        := by rw [neg_one_smul] at this; exact this
      Then (adjoint S ⋅ S) v = I v using sub_eq_zero
        := by rw [map_id_spec]; exact ((sub_eq_zero v ((adjoint S ⋅ S) v)).mp this).symm
    Then adjoint S ⋅ S = I, proving that (a) implies (b) using linear_map_ext
      := linear_map_ext this
  Now suppose (b) holds
    We claim that ∀ u v : V, ⟪S u, S v⟫ = ⟪u, v⟫
      Let u, v ∈ V
      We have ⟪S u, S v⟫ = ⟪u, adjoint S (S v)⟫ using 7.1
        := (adjoint_spec S).1 ‹IsFiniteDimensional V› u (S v)
      Then ⟪S u, S v⟫ = ⟪u, v⟫
        := by rw [this, ← map_comp_spec, ‹adjoint S ⋅ S = I›, map_id_spec]
    Then ∀ u v : V, ⟪S u, S v⟫ = ⟪u, v⟫, proving that (b) implies (c)
      := this
  Now suppose (c) holds
    We claim that ∀ j k : Fin n, ⟪S (e j), S (e k)⟫ = if j = k then 1 else 0
      Let j, k ∈ Fin n
      Then ⟪S (e j), S (e k)⟫ = if j = k then 1 else 0
        := by
          rw [‹∀ u v : V, ⟪S u, S v⟫ = ⟪u, v⟫›]
          exact ‹IsOrthonormalBasis Set.univ e›.1 j k
    Then (fun k ↦ S (e k)) is orthonormal, proving that (c) implies (d)
      := this
  Now suppose (d) holds
    We claim that (∀ j k : Fin n,
        InnerProductSpace.inner_product (self := euclideanInnerSpace m) (col (matrixOf S e f) j) (col (matrixOf S e f) k) = if j = k then 1 else 0)
      Let j, k ∈ Fin n
      Then InnerProductSpace.inner_product (self := euclideanInnerSpace m) (col (matrixOf S e f) j) (col (matrixOf S e f) k) = if j = k then 1 else 0
          using inner_matrix_columns
        := by
          rw [← inner_matrix_columns S ‹IsOrthonormalBasis Set.univ e›.2
            ‹IsOrthonormalBasis Set.univ f› j k]
          exact ‹IsOrthonormal images› j k
    Then (col (matrixOf S e f)) is orthonormal, proving that (d) implies (e)
      := this
  Now suppose (e) holds
    We claim that ∀ j k : Fin n, ⟪S (e j), S (e k)⟫ = if j = k then 1 else 0
      Let j, k ∈ Fin n
      Then ⟪S (e j), S (e k)⟫ = if j = k then 1 else 0 using inner_matrix_columns
        := by
          rw [inner_matrix_columns S ‹IsOrthonormalBasis Set.univ e›.2
            ‹IsOrthonormalBasis Set.univ f› j k]
          exact ‹IsOrthonormal (col (matrixOf S e f))› j k
    Then S is an isometry, proving that (e) implies (a) using isometry_of_orthonormal_images
      := isometry_of_orthonormal_images ‹IsOrthonormalBasis Set.univ e› this

Definition 7.51 IsUnitary (unitary operator)
  Let S be a linear map from V to V.
  S is unitary iff S is invertible ∧ S is an isometry.

Theorem isometry_invertible
  Suppose V is finite-dimensional.
  Let S be a linear map from V to V.
  Suppose S is an isometry.
  Then S is invertible.
Proof
  We claim that ∀ v : V, v ≠ 0 → S v ≠ 0
    Let v ∈ V
    Suppose v ≠ 0
    Suppose for a contradiction that S v = 0
    We have ‖S v‖ = 0 using 6.9
      := (norm_basic (S v)).1.mpr this
    We have ‖v‖ = 0
      := by rw [← ‹IsIsometry S› v]; exact this
    We have v = 0 using 6.9
      := (norm_basic v).1.mp this
    This is a contradiction
  Then S is invertible using invertible_of_nonzero
    := invertible_of_nonzero ‹IsFiniteDimensional V› this

Theorem coordinate_basis_orthonormal
  Let n ∈ ℕ.
  Then IsOrthonormalBasis (Set.univ : Set (Fin n → F)) (col (identity_matrix n)).
Proof
  Define e = col (identity_matrix (F := F) n)
  We claim that e is a basis of (Set.univ : Set (Fin n → F))
    By 2.28, it suffices to show that ∀ v : Fin n → F,
        ∃! a : Fin n → F, v = ∑ k, a k • e k
      := (isBasis_iff_unique e).mpr
    Let v ∈ Fin n → F
    Take v
    Then v = ∑ k, v k • e k using Arta.Almanac.FiniteSums.coordinate_sum
      := (Arta.Almanac.FiniteSums.coordinate_sum v).symm
    Let a ∈ Fin n → F
      Suppose v = ∑ k, a k • e k
      We have (∑ k, a k • e k) = a using Arta.Almanac.FiniteSums.coordinate_sum
        := Arta.Almanac.FiniteSums.coordinate_sum a
      Then a = v
        := this.symm.trans ‹v = ∑ k, a k • e k›.symm
  We claim that e is orthonormal
    Let j, k ∈ Fin n
    We claim that ∀ i : Fin n, e j i ⋅ star (e k i) =
        if i = j then star (e k j) else 0
      Let i ∈ Fin n
      We consider the cases of i = j
      Case i = j
        By the definitions of e, col and identity_matrix, e j i ⋅ star (e k i) = star (e k j)
          := by simp only [e_def, col, identity_matrix, ‹i = j›, ite_true]; ring
      Case i ≠ j
        By the definitions of e, col and identity_matrix, e j i ⋅ star (e k i) = 0
          := by simp only [e_def, col, identity_matrix, ite_eq_right ‹i ≠ j›]; ring
    We have InnerProductSpace.inner_product (self := euclideanInnerSpace n) (e j) (e k) = star (e k j)
        using Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_single
      := by
        rw [← Arta.Almanac.FiniteSums.sum_single j (star (e k j))]
        exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    We consider the cases of j = k
    Case j = k
      Then InnerProductSpace.inner_product (self := euclideanInnerSpace n) (e j) (e k) = 1 using conjugate_one
        := by
          rw [‹InnerProductSpace.inner_product (self := euclideanInnerSpace n) (e j) (e k) = star (e k j)›]
          simp only [e, col, identity_matrix, ite_eq_left this, conjugate_one]
    Case j ≠ k
      Then InnerProductSpace.inner_product (self := euclideanInnerSpace n) (e j) (e k) = 0 using conjugate_zero
        := by
          rw [‹InnerProductSpace.inner_product (self := euclideanInnerSpace n) (e j) (e k) = star (e k j)›]
          simp only [e, col, identity_matrix, ite_eq_right this, conjugate_zero]
  Then IsOrthonormalBasis (Set.univ : Set (Fin n → F)) e
    := ⟨this, ‹IsBasis e Set.univ›⟩

Theorem coordinate_space_dimension
  Let n ∈ ℕ.
  Then (Set.univ : Set (Fin n → F)) is finite-dimensional ∧ dim (Set.univ : Set (Fin n → F)) = n.
Proof
  Define e = col (identity_matrix (F := F) n)
  We have (col (identity_matrix n)) is a basis of (Set.univ : Set (Fin n → F))
      using coordinate_basis_orthonormal
    := (coordinate_basis_orthonormal n).2
  We have (Set.univ : Set (Fin n → F)) is finite-dimensional
    := ⟨n, e, this.2⟩
  We have dim (Set.univ : Set (Fin n → F)) = n using dim_eq_length
    := dim_eq_length ‹IsBasis (col (identity_matrix n)) Set.univ›
  Then (Set.univ : Set (Fin n → F)) is finite-dimensional ∧ dim (Set.univ : Set (Fin n → F)) = n
    := ⟨‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›, this⟩

Theorem orthonormal_conjugate_coordinates
  Let m, n ∈ ℕ and e : Fin m → Fin n → F.
  Suppose e is orthonormal.
  Then (fun j i ↦ star (e j i)) is orthonormal.
Proof
  Define d = fun j i ↦ star (e j i)
  Let j, k ∈ Fin m
  We claim that ∀ i : Fin n, star (e j i) ⋅ star (star (e k i)) =
      star (e j i ⋅ star (e k i))
    Let i ∈ Fin n
    Then star (e j i) ⋅ star (star (e k i)) = star (e j i ⋅ star (e k i)) using conjugate_mul
      := (conjugate_mul (e j i) (star (e k i))).symm
  We have InnerProductSpace.inner_product (self := euclideanInnerSpace n) (d j) (d k) = ∑ i, star (e j i ⋅ star (e k i))
      using Arta.Almanac.FiniteSums.sum_equal
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  We have InnerProductSpace.inner_product (self := euclideanInnerSpace n) (d j) (d k) = star (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (e j) (e k))
      using conjugate_sum
    := by rw [this]; exact (conjugate_sum (fun i ↦ e j i ⋅ star (e k i))).symm
  We consider the cases of j = k
  Case j = k
    Then InnerProductSpace.inner_product (self := euclideanInnerSpace n) (d j) (d k) = 1
        using conjugate_one
      := by rw [‹InnerProductSpace.inner_product (self := euclideanInnerSpace n) (d j) (d k) = star (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (e j) (e k))›,
        ‹IsOrthonormal e› j k, ite_eq_left this, conjugate_one]
  Case j ≠ k
    Then InnerProductSpace.inner_product (self := euclideanInnerSpace n) (d j) (d k) = 0
        using conjugate_zero
      := by rw [‹InnerProductSpace.inner_product (self := euclideanInnerSpace n) (d j) (d k) = star (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (e j) (e k))›,
        ‹IsOrthonormal e› j k, ite_eq_right this, conjugate_zero]

Theorem square_orthonormal_basis
  Let n ∈ ℕ and e : Fin n → Fin n → F.
  Suppose e is orthonormal.
  Then IsOrthonormalBasis Set.univ e.
Proof
  We have (Set.univ : Set (Fin n → F)) is finite-dimensional ∧ dim (Set.univ : Set (Fin n → F)) = n
      using coordinate_space_dimension
    := coordinate_space_dimension n
  By 6.28, IsOrthonormalBasis Set.univ e
    := orthonormal_length_dim this.1 ‹IsOrthonormal e› this.2.symm

Theorem left_inverse_equals_inverse
  Let S and A be linear maps from V to V.
  Suppose S is invertible.
  Suppose A ⋅ S = I.
  Then A = inverse S.
Proof
  We have S ⋅ inverse S = I using 3.61
    := ((inverse_spec S).1 ‹IsInvertible S›).2
  We claim that ∀ v : V, A v = inverse S v
    Let v ∈ V
    Define w = inverse S v
    We have S (inverse S v) = v
      := by rw [← operator_composition_apply S (inverse S) v, ‹S ⋅ inverse S = I›, map_id_spec]
    We have A (S (inverse S v)) = inverse S v
      := by rw [← operator_composition_apply A S w, ‹A ⋅ S = I›, map_id_spec]
    Then A v = inverse S v
      := by rw [‹S (inverse S v) = v›] at this; exact this
  Then A = inverse S using linear_map_ext
    := linear_map_ext this

Theorem unitary_adjoint_products
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let S be a linear map from V to V.
  Suppose S is unitary.
  Then adjoint S ⋅ S = I ∧ S ⋅ adjoint S = I.
Proof
  Choose n ∈ ℕ such that ∃ e : Fin n → V, IsOrthonormalBasis Set.univ e using 6.35
    := exists_orthonormalBasis ‹IsFiniteDimensional V›
  Choose e ∈ Fin n → V such that IsOrthonormalBasis Set.univ e
    := this
  We have S is an isometry ↔ adjoint S ⋅ S = I using 7.49
    := (isometry_characterizations ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V›
      ‹V ≠ {0}› S this this).iff
        (i := 0) (j := 1) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
  We have adjoint S ⋅ S = I
    := this.mp ‹IsUnitary S›.2
  We have adjoint S = inverse S using left_inverse_equals_inverse
    := left_inverse_equals_inverse ‹IsUnitary S›.1 this
  We have S ⋅ adjoint S = I using 3.61
    := by rw [this]; exact ((inverse_spec S).1 ‹IsUnitary S›.1).2
  Then adjoint S ⋅ S = I ∧ S ⋅ adjoint S = I
    := ⟨‹adjoint S ⋅ S = I›, this⟩

Theorem unitary_adjoint
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let S be a linear map from V to V.
  Suppose S is unitary.
  Then (adjoint S) is unitary.
Proof
  Choose n ∈ ℕ such that ∃ e : Fin n → V, IsOrthonormalBasis Set.univ e using 6.35
    := exists_orthonormalBasis ‹IsFiniteDimensional V›
  Choose e ∈ Fin n → V such that IsOrthonormalBasis Set.univ e
    := this
  We have adjoint (adjoint S) = S using adjoint_twice
    := adjoint_twice ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› S
  We have S ⋅ adjoint S = I using unitary_adjoint_products
    := (unitary_adjoint_products ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsUnitary S›).2
  We have adjoint (adjoint S) ⋅ adjoint S = I
    := by rw [‹adjoint (adjoint S) = S›]; exact this
  We have (adjoint S) is an isometry ↔ adjoint (adjoint S) ⋅ adjoint S = I using 7.49
    := (isometry_characterizations ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V›
      ‹V ≠ {0}› (adjoint S) ‹IsOrthonormalBasis Set.univ e›
        ‹IsOrthonormalBasis Set.univ e›).iff
          (i := 0) (j := 1) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
  We have (adjoint S) is an isometry
    := this.mpr ‹adjoint (adjoint S) ⋅ adjoint S = I›
  We have (adjoint S) is invertible using isometry_invertible
    := isometry_invertible ‹IsFiniteDimensional V› this
  Then (adjoint S) is unitary
    := ⟨this, ‹IsIsometry (adjoint S)›⟩

Theorem rows_orthonormal_iff_adjoint_columns
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let S be a linear map from V to V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis Set.univ e.
  Then (row (ℳ(S, e))) is orthonormal ↔ (col (ℳ(adjoint S, e))) is orthonormal.
Proof
  Define d = fun j i ↦ star (col (ℳ(adjoint S, e)) j i)
  We have ℳ(adjoint S, e) = conjTranspose (ℳ(S, e)) using 7.9
    := matrix_adjoint ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› S
      ‹IsOrthonormalBasis Set.univ e› ‹IsOrthonormalBasis Set.univ e›
  First suppose (row (ℳ(S, e))) is orthonormal
    We have (fun j i ↦ star (row (ℳ(S, e)) j i)) is orthonormal
        using orthonormal_conjugate_coordinates
      := orthonormal_conjugate_coordinates this
    Then (col (ℳ(adjoint S, e))) is orthonormal
      := by rw [‹ℳ(adjoint S, e) = conjTranspose (ℳ(S, e))›]; exact this
  Conversely, suppose (col (ℳ(adjoint S, e))) is orthonormal
    We have (fun j i ↦ star (col (ℳ(adjoint S, e)) j i)) is orthonormal
        using orthonormal_conjugate_coordinates
      := orthonormal_conjugate_coordinates this
    We claim that ∀ j i : Fin n, star (col (ℳ(adjoint S, e)) j i) = row (ℳ(S, e)) j i
      Let j, i ∈ Fin n
      Then star (col (ℳ(adjoint S, e)) j i) = row (ℳ(S, e)) j i using conjugate_involution
        := by
          rw [‹ℳ(adjoint S, e) = conjTranspose (ℳ(S, e))›]
          exact conjugate_involution (ℳ(S, e) j i)
    We have (fun j i ↦ star (col (ℳ(adjoint S, e)) j i)) = row (ℳ(S, e))
        using Arta.Almanac.Functions.equal_two_variables
      := Arta.Almanac.Functions.equal_two_variables this
    Then (row (ℳ(S, e))) is orthonormal
      := by rw [← this]; exact ‹IsOrthonormal d›

Theorem 7.53 unitary_characterizations (characterizations of unitary operators)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let S be a linear map from V to V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis V e.
  Then the following are equivalent:
    (a) S is unitary;
    (b) adjoint S ⋅ S = I ∧ S ⋅ adjoint S = I;
    (c) S is invertible ∧ inverse S = adjoint S;
    (d) IsOrthonormalBasis V (fun k ↦ S (e k));
    (e) IsOrthonormalBasis (Set.univ : Set (Fin n → F)) (row (ℳ(S, e)));
    (f) (adjoint S) is unitary.
Proof
  Define images = fun k ↦ S (e k)
  First suppose (a) holds
    Then adjoint S ⋅ S = I ∧ S ⋅ adjoint S = I,
        proving that (a) implies (b) using unitary_adjoint_products
      := unitary_adjoint_products ‹IsFiniteDimensional V›
        ‹V ≠ {0}› this
  Now suppose (b) holds
    We have S is invertible
      := ⟨adjoint S, this⟩
    We have adjoint S = inverse S using left_inverse_equals_inverse
      := left_inverse_equals_inverse this
        ‹adjoint S ⋅ S = I ∧ S ⋅ adjoint S = I›.1
    Then S is invertible ∧ inverse S = adjoint S, proving that (b) implies (c)
      := ⟨‹IsInvertible S›, this.symm⟩
  Now suppose (c) holds
    We have adjoint S ⋅ S = I using 3.61
      := by
        rw [← ‹IsInvertible S ∧ inverse S = adjoint S›.2]
        exact ((inverse_spec S).1 ‹IsInvertible S ∧ inverse S = adjoint S›.1).1
    We have adjoint S ⋅ S = I ↔ (fun k ↦ S (e k)) is orthonormal using 7.49
      := (isometry_characterizations ‹IsFiniteDimensional V›
        ‹V ≠ {0}› ‹IsFiniteDimensional V›
        ‹V ≠ {0}› S ‹IsOrthonormalBasis Set.univ e›
          ‹IsOrthonormalBasis Set.univ e›).iff
            (i := 1) (j := 3) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
    We have (fun k ↦ S (e k)) is orthonormal
      := this.mp ‹adjoint S ⋅ S = I›
    We have n = dim V using dim_eq_length
      := (dim_eq_length ‹IsOrthonormalBasis Set.univ e›.2).symm
    Then IsOrthonormalBasis Set.univ (fun k ↦ S (e k)),
        proving that (c) implies (d) using 6.28
      := orthonormal_length_dim ‹IsFiniteDimensional V›
        ‹IsOrthonormal images› this
  Now suppose (d) holds
    We have S is an isometry ↔ (fun k ↦ S (e k)) is orthonormal using 7.49
      := (isometry_characterizations ‹IsFiniteDimensional V›
        ‹V ≠ {0}› ‹IsFiniteDimensional V›
        ‹V ≠ {0}› S ‹IsOrthonormalBasis Set.univ e›
          ‹IsOrthonormalBasis Set.univ e›).iff
            (i := 0) (j := 3) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
    We have S is an isometry
      := this.mpr ‹IsOrthonormalBasis Set.univ images›.1
    We have S is invertible using isometry_invertible
      := isometry_invertible ‹IsFiniteDimensional V› this
    We have S is unitary
      := ⟨this, ‹IsIsometry S›⟩
    We have (adjoint S) is unitary using unitary_adjoint
      := unitary_adjoint ‹IsFiniteDimensional V› ‹V ≠ {0}› this
    We have (adjoint S) is an isometry ↔ (col (ℳ(adjoint S, e))) is orthonormal using 7.49
      := (isometry_characterizations ‹IsFiniteDimensional V›
        ‹V ≠ {0}› ‹IsFiniteDimensional V›
        ‹V ≠ {0}› (adjoint S) ‹IsOrthonormalBasis Set.univ e›
          ‹IsOrthonormalBasis Set.univ e›).iff
            (i := 0) (j := 4) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
    We have (col (ℳ(adjoint S, e))) is orthonormal
      := this.mp ‹IsUnitary (adjoint S)›.2
    We have (row (ℳ(S, e))) is orthonormal using rows_orthonormal_iff_adjoint_columns
      := (rows_orthonormal_iff_adjoint_columns ‹IsFiniteDimensional V›
        ‹V ≠ {0}› S ‹IsOrthonormalBasis Set.univ e›).mpr this
    Then IsOrthonormalBasis (Set.univ : Set (Fin n → F)) (row (ℳ(S, e))),
        proving that (d) implies (e) using square_orthonormal_basis
      := square_orthonormal_basis this
  Now suppose (e) holds
    We have (col (ℳ(adjoint S, e))) is orthonormal using rows_orthonormal_iff_adjoint_columns
      := (rows_orthonormal_iff_adjoint_columns ‹IsFiniteDimensional V›
        ‹V ≠ {0}› S ‹IsOrthonormalBasis Set.univ e›).mp
          ‹IsOrthonormalBasis (Set.univ : Set (Fin n → F)) (row (ℳ(S, e)))›.1
    We have (adjoint S) is an isometry ↔ (col (ℳ(adjoint S, e))) is orthonormal using 7.49
      := (isometry_characterizations ‹IsFiniteDimensional V›
        ‹V ≠ {0}› ‹IsFiniteDimensional V›
        ‹V ≠ {0}› (adjoint S) ‹IsOrthonormalBasis Set.univ e›
          ‹IsOrthonormalBasis Set.univ e›).iff
            (i := 0) (j := 4) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
    We have (adjoint S) is an isometry
      := this.mpr ‹IsOrthonormal (col (ℳ(adjoint S, e)))›
    We have (adjoint S) is invertible using isometry_invertible
      := isometry_invertible ‹IsFiniteDimensional V› this
    Then (adjoint S) is unitary, proving that (e) implies (f)
      := ⟨this, ‹IsIsometry (adjoint S)›⟩
  Now suppose (f) holds
    We have (adjoint (adjoint S)) is unitary using unitary_adjoint
      := unitary_adjoint ‹IsFiniteDimensional V› ‹V ≠ {0}› this
    We have adjoint (adjoint S) = S using adjoint_twice
      := adjoint_twice ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional V› ‹V ≠ {0}› S
    Then S is unitary, proving that (f) implies (a)
      := by rw [← this]; exact ‹IsUnitary (adjoint (adjoint S))›

Theorem 7.54 unitary_eigenvalue_abs (eigenvalues of unitary operators have absolute value one)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let S be a linear map from V to V.
  Suppose S is unitary.
  Let a ∈ F.
  Suppose a is an eigenvalue of S.
  Then ‖a‖ = 1.
Proof
  Choose v ∈ V such that v ≠ 0 ∧ S v = a • v
    := ‹eigenvalue a S›
  We have ‖a‖ ⋅ ‖v‖ = ‖a • v‖ using 6.9
    := ((norm_basic v).2 a).symm
  We have ‖a • v‖ = ‖S v‖
    := congrArg norm ‹v ≠ 0 ∧ S v = a • v›.2.symm
  We have ‖S v‖ = ‖v‖
    := ‹IsUnitary S›.2 v
  We have 0 < ‖v‖ using norm_positive
    := norm_positive ‹v ≠ 0 ∧ S v = a • v›.1
  Hence ‖a‖ = 1, as desired
    := by nlinarith

Theorem orthonormal_scaled_unit
  Let n ∈ ℕ and e : Fin n → V and a : Fin n → F.
  Suppose e is orthonormal.
  Suppose ∀ k, ‖a k‖ = 1.
  Then (fun k ↦ a k • e k) is orthonormal.
Proof
  Let j, k ∈ Fin n
  We have ⟪a j • e j, a k • e k⟫ = a j ⋅ star (a k) ⋅ ⟪e j, e k⟫
      using inner_scale_left and inner_scale_right
    := by rw [inner_scale_left, inner_scale_right]; ring
  We consider the cases of j = k
  Case j = k
    We have ‖a k‖ = 1
      := ‹∀ k, ‖a k‖ = 1› k
    We have a k ⋅ star (a k) = 1 using unit_norm_product_conjugate
      := unit_norm_product_conjugate this
    Then ⟪a j • e j, a k • e k⟫ = 1
      := by rw [‹⟪a j • e j, a k • e k⟫ = a j ⋅ star (a k) ⋅ ⟪e j, e k⟫›,
        ‹IsOrthonormal e› j k, ite_eq_left ‹j = k›, ‹j = k›, this]; ring
  Case j ≠ k
    Then ⟪a j • e j, a k • e k⟫ = 0
      := by rw [‹⟪a j • e j, a k • e k⟫ = a j ⋅ star (a k) ⋅ ⟪e j, e k⟫›,
        ‹IsOrthonormal e› j k, ite_eq_right this]; ring

Theorem 7.55 unitary_complex (unitary operators on complex inner product spaces)
  Let U be an inner product space over ℂ.
  Suppose U is finite-dimensional.
  Suppose U ≠ {0}.
  Let S be a linear map from U to U.
  Then S is unitary ↔ ∃ n : ℕ, ∃ e : Fin n → U, ∃ a : Fin n → ℂ,
    IsOrthonormalBasis (F := ℂ) U e ∧
      ∀ k, (e k) is an eigenvector of S with eigenvalue (a k) ∧ ‖a k‖ = 1.
Proof
  First suppose S is unitary
    Choose m ∈ ℕ such that ∃ f : Fin m → U, IsOrthonormalBasis (F := ℂ) Set.univ f using 6.35
      := exists_orthonormalBasis ‹IsFiniteDimensional U›
    Choose f ∈ Fin m → U such that IsOrthonormalBasis (F := ℂ) Set.univ f
      := this
    We have S is unitary ↔ adjoint S ⋅ S = I ∧ S ⋅ adjoint S = I using 7.53
      := (unitary_characterizations ‹IsFiniteDimensional U›
        ‹U ≠ {0}› S this).iff (i := 0) (j := 1) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
    We have adjoint S ⋅ S = I ∧ S ⋅ adjoint S = I
      := this.mp ‹IsUnitary S›
    We have S is normal
      := this.2.trans this.1.symm
    We have S is normal ↔ ∃ n : ℕ, ∃ e : Fin n → U,
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ ∀ k, (e k) is an eigenvector of S using 7.31
      := (complex_spectral ‹IsFiniteDimensional U›
        ‹U ≠ {0}› S).iff (i := 0) (j := 2) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
    Choose n ∈ ℕ such that ∃ e : Fin n → U,
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ ∀ k, (e k) is an eigenvector of S
      := this.mp ‹IsNormal S›
    Choose e ∈ Fin n → U such that
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ ∀ k, (e k) is an eigenvector of S
      := this
    Choose a ∈ Fin n → ℂ such that ∀ k, (e k) is an eigenvector of S with eigenvalue (a k)
      := ⟨fun k ↦ (this.2 k).choose, fun k ↦ (this.2 k).choose_spec⟩
    We claim that ∀ k, (e k) is an eigenvector of S with eigenvalue (a k) ∧ ‖a k‖ = 1
      Let k ∈ Fin n
      We have (a k) is an eigenvalue of S
        := ⟨e k, ‹∀ k, eigenvector (e k) S (a k)› k⟩
      By 7.54, ‖a k‖ = 1
        := unitary_eigenvalue_abs ‹IsFiniteDimensional U›
          ‹U ≠ {0}› ‹IsUnitary S› this
      Then (e k) is an eigenvector of S with eigenvalue (a k) ∧ ‖a k‖ = 1
        := ⟨‹∀ k, eigenvector (e k) S (a k)› k, this⟩
    Then ∃ n : ℕ, ∃ e : Fin n → U, ∃ a : Fin n → ℂ,
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧
          ∀ k, (e k) is an eigenvector of S with eigenvalue (a k) ∧ ‖a k‖ = 1, as desired
      := ⟨n, e, a, ‹IsOrthonormalBasis (F := ℂ) Set.univ e ∧ ∀ k, Eigenvector (e k) S›.1, this⟩
  Conversely, suppose ∃ n : ℕ, ∃ e : Fin n → U, ∃ a : Fin n → ℂ,
      IsOrthonormalBasis (F := ℂ) Set.univ e ∧
        ∀ k, (e k) is an eigenvector of S with eigenvalue (a k) ∧ ‖a k‖ = 1
    Choose n ∈ ℕ such that ∃ e : Fin n → U, ∃ a : Fin n → ℂ,
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧
          ∀ k, (e k) is an eigenvector of S with eigenvalue (a k) ∧ ‖a k‖ = 1
      := this
    Choose e ∈ Fin n → U such that ∃ a : Fin n → ℂ,
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧
          ∀ k, (e k) is an eigenvector of S with eigenvalue (a k) ∧ ‖a k‖ = 1
      := this
    Choose a ∈ Fin n → ℂ such that IsOrthonormalBasis (F := ℂ) Set.univ e ∧
        ∀ k, (e k) is an eigenvector of S with eigenvalue (a k) ∧ ‖a k‖ = 1
      := this
    We have IsOrthonormalBasis (F := ℂ) Set.univ e
      := this.1
    We have ∀ k, S (e k) = a k • e k
      := fun k ↦ (‹IsOrthonormalBasis (F := ℂ) Set.univ e ∧
        ∀ k, eigenvector (e k) S (a k) ∧ ‖a k‖ = 1›.2 k).1.2
    We have ∀ k, ‖a k‖ = 1
      := fun k ↦ (‹IsOrthonormalBasis (F := ℂ) Set.univ e ∧
        ∀ k, eigenvector (e k) S (a k) ∧ ‖a k‖ = 1›.2 k).2
    We have (fun k ↦ a k • e k) is orthonormal using orthonormal_scaled_unit
      := orthonormal_scaled_unit ‹IsOrthonormalBasis (F := ℂ) Set.univ e›.1 this
    We have (fun k ↦ S (e k)) is orthonormal
      := by rw [funext ‹∀ k, S (e k) = a k • e k›]; exact this
    We have S is an isometry ↔ (fun k ↦ S (e k)) is orthonormal using 7.49
      := (isometry_characterizations ‹IsFiniteDimensional U›
        ‹U ≠ {0}› ‹IsFiniteDimensional U›
        ‹U ≠ {0}› S ‹IsOrthonormalBasis (F := ℂ) Set.univ e›
          ‹IsOrthonormalBasis (F := ℂ) Set.univ e›).iff
            (i := 0) (j := 3) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
    We have S is an isometry
      := this.mpr ‹IsOrthonormal (F := ℂ) (fun k ↦ S (e k))›
    We have S is invertible using isometry_invertible
      := isometry_invertible ‹IsFiniteDimensional U› this
    Then S is unitary, as desired
      := ⟨this, ‹IsIsometry S›⟩

Definition 7.56 IsUnitaryMatrix (unitary matrix)
  Let n ∈ ℕ and Q : Fin n → Fin n → F.
  Q is a unitary matrix iff (col Q) is orthonormal.

Theorem matrix_vec_combination
  Let m, n ∈ ℕ and A : Fin m → Fin n → F and v : Fin n → F.
  Then matrix_vec A v = ∑ k, v k • col A k.
Proof
  It suffices to show that ∀ j : Fin m, matrix_vec A v j = (∑ k, v k • col A k) j
    := funext
  Let j ∈ Fin m
  We have (∑ k, v k • col A k) j = ∑ k, v k ⋅ A j k using Arta.Almanac.FiniteSums.sum_function_apply
    := Arta.Almanac.FiniteSums.sum_function_apply Finset.univ (fun k ↦ v k • col A k) j
  We claim that ∀ k : Fin n, A j k ⋅ v k = v k ⋅ A j k
    Let k ∈ Fin n
    Then A j k ⋅ v k = v k ⋅ A j k
      := by ring
  Then matrix_vec A v j = (∑ k, v k • col A k) j using Arta.Almanac.FiniteSums.sum_equal
    := by
      rw [‹(∑ k, v k • col A k) j = ∑ k, v k ⋅ A j k›]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)

Theorem matrix_linear_action
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  Then ∃ S : LinearMap (Fin n → F) (Fin m → F),
    (∀ v, S v = matrix_vec A v) ∧
      matrixOf S (col (identity_matrix n)) (col (identity_matrix m)) = A.
Proof
  Define e = col (identity_matrix (F := F) n)
  Define f = col (identity_matrix (F := F) m)
  We have e is a basis of (Set.univ : Set (Fin n → F)) using coordinate_basis_orthonormal
    := (coordinate_basis_orthonormal n).2
  We have f is a basis of (Set.univ : Set (Fin m → F)) using coordinate_basis_orthonormal
    := (coordinate_basis_orthonormal m).2
  We have ∃! S : LinearMap (Fin n → F) (Fin m → F), ∀ k, S (e k) = col A k using 3.4
    := linear_map_lemma (col A) ‹IsBasis e Set.univ›
  Choose S ∈ LinearMap (Fin n → F) (Fin m → F) such that ∀ k, S (e k) = col A k
      using Arta.Almanac.Logic.unique_exists
    := Arta.Almanac.Logic.unique_exists this
  We claim that ∀ v : Fin n → F, S v = matrix_vec A v
    Let v ∈ Fin n → F
    We have v = ∑ k, v k • e k using Arta.Almanac.FiniteSums.coordinate_sum
      := (Arta.Almanac.FiniteSums.coordinate_sum v).symm
    We have S v = S (∑ k, v k • e k)
                  := congrArg S this
                = ∑ k, v k • S (e k) using linear_map_combination
                  := linear_map_combination S e v
    We claim that ∀ k, v k • S (e k) = v k • col A k
      Let k ∈ Fin n
      Then v k • S (e k) = v k • col A k
        := by rw [‹∀ k, S (e k) = col A k› k]
    We have S v = ∑ k, v k • col A k using Arta.Almanac.FiniteSums.sum_equal
      := by
        rw [‹S v = ∑ k, v k • S (e k)›]
        exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
    Then S v = matrix_vec A v using matrix_vec_combination
      := by rw [matrix_vec_combination A v]; exact this
  We claim that ∀ k, S (e k) = ∑ j, A j k • f j
    Let k ∈ Fin n
    Then S (e k) = ∑ j, A j k • f j using Arta.Almanac.FiniteSums.coordinate_sum
      := by
        rw [‹∀ k, S (e k) = col A k› k]
        exact (Arta.Almanac.FiniteSums.coordinate_sum (col A k)).symm
  We have matrixOf S e f = A using matrixOf_characterization
    := (matrixOf_characterization ‹IsBasis e Set.univ› ‹IsBasis f Set.univ› this).symm
  Then ∃ S : LinearMap (Fin n → F) (Fin m → F),
      (∀ v, S v = matrix_vec A v) ∧ matrixOf S e f = A
    := ⟨S, ‹∀ v : Fin n → F, S v = matrix_vec A v›, this⟩

Theorem matrix_identity_in_basis
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Then ℳ((I (V := V)), e) = identity_matrix n.
Proof
  We claim that ∀ k : Fin n, I (e k) = ∑ j, identity_matrix n j k • e j
    Let k ∈ Fin n
    We have (∑ j, identity_matrix n j k • e j) = 1 • e k using scalar_combination_single
      := scalar_combination_single e 1 k
    We have (∑ j, identity_matrix n j k • e j) = e k
      := by rw [this]; exact VectorSpace.multiplicative_identity (e k)
    Then I (e k) = ∑ j, identity_matrix n j k • e j
      := by rw [map_id_spec, this]
  Then ℳ((I (V := V)), e) = identity_matrix n using matrixOf_characterization
    := (matrixOf_characterization ‹IsBasis e Set.univ› ‹IsBasis e Set.univ› this).symm

Theorem coordinate_space_nonzero
  Let n ∈ ℕ.
  Suppose 0 < n.
  Then (Set.univ : Set (Fin n → F)) ≠ {0}.
Proof
  Suppose for a contradiction that (Set.univ : Set (Fin n → F)) = {0}
  We have (fun _ : Fin n ↦ 1) ∈ (Set.univ : Set (Fin n → F))
    := True.intro
  We have (fun _ : Fin n ↦ (1 : F)) = 0
    := by rw [‹(Set.univ : Set (Fin n → F)) = {0}›] at this; exact this
  We have (1 : F) = 0
    := congrFun this ⟨0, ‹0 < n›⟩
  But (1 : F) ≠ 0, a contradiction
    := by norm_num

Theorem unitary_matrix_products
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let S be a linear map from V to V.
  Suppose S is unitary.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis Set.univ e.
  Then matrix_product (conjTranspose (ℳ(S, e))) (ℳ(S, e)) = identity_matrix n ∧
    matrix_product (ℳ(S, e)) (conjTranspose (ℳ(S, e))) = identity_matrix n.
Proof
  We have adjoint S ⋅ S = I ∧ S ⋅ adjoint S = I using unitary_adjoint_products
    := unitary_adjoint_products ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsUnitary S›
  We have ℳ(adjoint S, e) = conjTranspose (ℳ(S, e)) using 7.9
    := matrix_adjoint ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› S
      ‹IsOrthonormalBasis Set.univ e› ‹IsOrthonormalBasis Set.univ e›
  We have ℳ(adjoint S ⋅ S, e) = identity_matrix n using matrix_identity_in_basis
    := by
      rw [‹adjoint S ⋅ S = I ∧ S ⋅ adjoint S = I›.1]
      exact matrix_identity_in_basis ‹IsOrthonormalBasis Set.univ e›.2
  We have ℳ(adjoint S ⋅ S, e) = matrix_product (ℳ(adjoint S, e)) (ℳ(S, e)) using 3.43
    := matrixOf_comp S (adjoint S) ‹IsOrthonormalBasis Set.univ e›.2
      ‹IsOrthonormalBasis Set.univ e›.2 ‹IsOrthonormalBasis Set.univ e›.2
  We have matrix_product (conjTranspose (ℳ(S, e))) (ℳ(S, e)) = identity_matrix n
    := by
      rw [← ‹ℳ(adjoint S, e) = conjTranspose (ℳ(S, e))›, ← this]
      exact ‹ℳ(adjoint S ⋅ S, e) = identity_matrix n›
  We have ℳ(S ⋅ adjoint S, e) = identity_matrix n using matrix_identity_in_basis
    := by
      rw [‹adjoint S ⋅ S = I ∧ S ⋅ adjoint S = I›.2]
      exact matrix_identity_in_basis ‹IsOrthonormalBasis Set.univ e›.2
  We have ℳ(S ⋅ adjoint S, e) = matrix_product (ℳ(S, e)) (ℳ(adjoint S, e)) using 3.43
    := matrixOf_comp (adjoint S) S ‹IsOrthonormalBasis Set.univ e›.2
      ‹IsOrthonormalBasis Set.univ e›.2 ‹IsOrthonormalBasis Set.univ e›.2
  We have matrix_product (ℳ(S, e)) (conjTranspose (ℳ(S, e))) = identity_matrix n
    := by
      rw [← ‹ℳ(adjoint S, e) = conjTranspose (ℳ(S, e))›, ← this]
      exact ‹ℳ(S ⋅ adjoint S, e) = identity_matrix n›
  Then matrix_product (conjTranspose (ℳ(S, e))) (ℳ(S, e)) = identity_matrix n ∧
      matrix_product (ℳ(S, e)) (conjTranspose (ℳ(S, e))) = identity_matrix n
    := ⟨‹matrix_product (conjTranspose (ℳ(S, e))) (ℳ(S, e)) = identity_matrix n›, this⟩

Theorem isometry_of_matrix_gram
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let S be a linear map from V to V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis Set.univ e.
  Suppose matrix_product (conjTranspose (ℳ(S, e))) (ℳ(S, e)) = identity_matrix n.
  Then S is an isometry.
Proof
  We have ℳ(adjoint S, e) = conjTranspose (ℳ(S, e)) using 7.9
    := matrix_adjoint ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› S
      ‹IsOrthonormalBasis Set.univ e› ‹IsOrthonormalBasis Set.univ e›
  We have ℳ(adjoint S ⋅ S, e) = matrix_product (ℳ(adjoint S, e)) (ℳ(S, e)) using 3.43
    := matrixOf_comp S (adjoint S) ‹IsOrthonormalBasis Set.univ e›.2
      ‹IsOrthonormalBasis Set.univ e›.2 ‹IsOrthonormalBasis Set.univ e›.2
  We have ℳ(adjoint S ⋅ S, e) = identity_matrix n
    := by
      rw [this, ‹ℳ(adjoint S, e) = conjTranspose (ℳ(S, e))›]
      exact ‹matrix_product (conjTranspose (ℳ(S, e))) (ℳ(S, e)) = identity_matrix n›
  We have ℳ(adjoint S ⋅ S, e) = ℳ((I (V := V)), e) using matrix_identity_in_basis
    := by rw [matrix_identity_in_basis ‹IsOrthonormalBasis Set.univ e›.2]; exact this
  We have adjoint S ⋅ S = I using operators_equal_of_matrix
    := operators_equal_of_matrix ‹IsOrthonormalBasis Set.univ e›.2 this
  We have S is an isometry ↔ adjoint S ⋅ S = I using 7.49
    := (isometry_characterizations ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V›
      ‹V ≠ {0}› S ‹IsOrthonormalBasis Set.univ e›
        ‹IsOrthonormalBasis Set.univ e›).iff
          (i := 0) (j := 1) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
  Then S is an isometry
    := this.mpr ‹adjoint S ⋅ S = I›

Theorem 7.57 unitaryMatrix_characterizations (characterizations of unitary matrices)
  Let n ∈ ℕ and Q : Fin n → Fin n → F.
  Then the following are equivalent:
    (a) Q is a unitary matrix;
    (b) (row Q) is orthonormal;
    (c) ∀ v : Fin n → F, ‖matrix_vec Q v‖ = ‖v‖;
    (d) matrix_product (conjTranspose Q) Q = identity_matrix n ∧
      matrix_product Q (conjTranspose Q) = identity_matrix n.
Proof
  We consider the cases n = 0 and 0 < n
    := by omega
  Case n = 0
    We claim that Q is a unitary matrix
      Let j, k ∈ Fin n
      We have j.val < n
        := j.isLt
      Then InnerProductSpace.inner_product (self := euclideanInnerSpace n) (col Q j) (col Q k) = if j = k then 1 else 0
        := by omega
    We claim that (row Q) is orthonormal
      Let j, k ∈ Fin n
      We have j.val < n
        := j.isLt
      Then InnerProductSpace.inner_product (self := euclideanInnerSpace n) (row Q j) (row Q k) = if j = k then 1 else 0
        := by omega
    We claim that ∀ v : Fin n → F, ‖matrix_vec Q v‖ = ‖v‖
      Let v ∈ Fin n → F
      We claim that matrix_vec Q v = v
        It suffices to show that ∀ j : Fin n, matrix_vec Q v j = v j
          := funext
        Let j ∈ Fin n
        We have j.val < n
          := j.isLt
        Then matrix_vec Q v j = v j
          := by omega
      Then ‖matrix_vec Q v‖ = ‖v‖
        := congrArg norm this
    We claim that ∀ A B : Fin n → Fin n → F, A = B
      Let A, B ∈ Fin n → Fin n → F
      It suffices to show that ∀ j k : Fin n, A j k = B j k using Arta.Almanac.Functions.equal_two_variables
        := Arta.Almanac.Functions.equal_two_variables
      Let j, k ∈ Fin n
      We have j.val < n
        := j.isLt
      Then A j k = B j k
        := by omega
    We have matrix_product (conjTranspose Q) Q = identity_matrix n ∧
        matrix_product Q (conjTranspose Q) = identity_matrix n
      := ⟨this _ _, this _ _⟩
    Then (a), (b), (c), and (d) are equivalent, as desired
      := ⟨⟨fun _ ↦ ‹IsOrthonormal (row Q)›, fun _ ↦ ‹IsUnitaryMatrix Q›⟩,
        ⟨fun _ ↦ ‹∀ v : Fin n → F, ‖matrix_vec Q v‖ = ‖v‖›,
          fun _ ↦ ‹IsOrthonormal (row Q)›⟩,
        ⟨fun _ ↦ this, fun _ ↦ ‹∀ v : Fin n → F, ‖matrix_vec Q v‖ = ‖v‖›⟩, True.intro⟩
  Case 0 < n
    Define e = col (identity_matrix (F := F) n)
    We have IsOrthonormalBasis (Set.univ : Set (Fin n → F)) e using coordinate_basis_orthonormal
      := coordinate_basis_orthonormal n
    We have (Set.univ : Set (Fin n → F)) is finite-dimensional using coordinate_space_dimension
      := (coordinate_space_dimension n).1
    We have (Set.univ : Set (Fin n → F)) ≠ {0} using coordinate_space_nonzero
      := coordinate_space_nonzero ‹0 < n›
    Choose S ∈ LinearMap (Fin n → F) (Fin n → F) such that
        (∀ v, S v = matrix_vec Q v) ∧ ℳ(S, e) = Q using matrix_linear_action
      := matrix_linear_action Q
    We have ∀ v, S v = matrix_vec Q v
      := this.1
    We have ℳ(S, e) = Q
      := ‹(∀ v, S v = matrix_vec Q v) ∧ ℳ(S, e) = Q›.2
    First suppose (a) holds
      We have (col (ℳ(S, e))) is orthonormal
        := by rw [‹ℳ(S, e) = Q›]; exact ‹IsUnitaryMatrix Q›
      We have S is an isometry ↔ (col (ℳ(S, e))) is orthonormal using 7.49
        := (isometry_characterizations ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          ‹(Set.univ : Set (Fin n → F)) ≠ {0}› ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          ‹(Set.univ : Set (Fin n → F)) ≠ {0}› S ‹IsOrthonormalBasis Set.univ e›
            ‹IsOrthonormalBasis Set.univ e›).iff
              (i := 0) (j := 4) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
      We have S is an isometry
        := this.mpr ‹IsOrthonormal (col (ℳ(S, e)))›
      We have S is invertible using isometry_invertible
        := isometry_invertible ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))› this
      We have S is unitary
        := ⟨this, ‹IsIsometry S›⟩
      We have S is unitary ↔ IsOrthonormalBasis (Set.univ : Set (Fin n → F)) (row (ℳ(S, e)))
          using 7.53
        := (unitary_characterizations ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          ‹(Set.univ : Set (Fin n → F)) ≠ {0}› S ‹IsOrthonormalBasis Set.univ e›).iff
            (i := 0) (j := 4) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
      We have IsOrthonormalBasis (Set.univ : Set (Fin n → F)) (row (ℳ(S, e)))
        := this.mp ‹IsUnitary S›
      Then (row Q) is orthonormal, proving that (a) implies (b)
        := by rw [← ‹ℳ(S, e) = Q›]; exact this.1
    Now suppose (b) holds
      We have IsOrthonormalBasis (Set.univ : Set (Fin n → F)) (row Q) using square_orthonormal_basis
        := square_orthonormal_basis this
      We have IsOrthonormalBasis (Set.univ : Set (Fin n → F)) (row (ℳ(S, e)))
        := by rw [‹ℳ(S, e) = Q›]; exact this
      We have S is unitary ↔ IsOrthonormalBasis (Set.univ : Set (Fin n → F)) (row (ℳ(S, e)))
          using 7.53
        := (unitary_characterizations ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          ‹(Set.univ : Set (Fin n → F)) ≠ {0}› S ‹IsOrthonormalBasis Set.univ e›).iff
            (i := 0) (j := 4) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
      We have S is unitary
        := this.mpr ‹IsOrthonormalBasis (Set.univ : Set (Fin n → F)) (row (ℳ(S, e)))›
      We claim that ∀ v : Fin n → F, ‖matrix_vec Q v‖ = ‖v‖
        Let v ∈ Fin n → F
        Then ‖matrix_vec Q v‖ = ‖v‖
          := by rw [← ‹∀ v, S v = matrix_vec Q v› v]; exact ‹IsUnitary S›.2 v
      Then ∀ v : Fin n → F, ‖matrix_vec Q v‖ = ‖v‖, proving that (b) implies (c)
        := this
    Now suppose (c) holds
      We claim that S is an isometry
        Let v ∈ Fin n → F
        Then ‖S v‖ = ‖v‖
          := by rw [‹∀ v, S v = matrix_vec Q v› v]; exact ‹∀ v : Fin n → F, ‖matrix_vec Q v‖ = ‖v‖› v
      We have S is invertible using isometry_invertible
        := isometry_invertible ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))› this
      We have S is unitary
        := ⟨this, ‹IsIsometry S›⟩
      We have matrix_product (conjTranspose (ℳ(S, e))) (ℳ(S, e)) = identity_matrix n ∧
          matrix_product (ℳ(S, e)) (conjTranspose (ℳ(S, e))) = identity_matrix n using unitary_matrix_products
        := unitary_matrix_products ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          ‹(Set.univ : Set (Fin n → F)) ≠ {0}› this ‹IsOrthonormalBasis Set.univ e›
      Then matrix_product (conjTranspose Q) Q = identity_matrix n ∧
          matrix_product Q (conjTranspose Q) = identity_matrix n,
          proving that (c) implies (d)
        := by rw [‹ℳ(S, e) = Q›] at this; exact this
    Now suppose (d) holds
      We have matrix_product (conjTranspose (ℳ(S, e))) (ℳ(S, e)) = identity_matrix n
        := by
          rw [‹ℳ(S, e) = Q›]
          exact ‹matrix_product (conjTranspose Q) Q = identity_matrix n ∧
            matrix_product Q (conjTranspose Q) = identity_matrix n›.1
      We have S is an isometry using isometry_of_matrix_gram
        := isometry_of_matrix_gram ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          ‹(Set.univ : Set (Fin n → F)) ≠ {0}› ‹IsOrthonormalBasis Set.univ e› this
      We have S is an isometry ↔ (col (ℳ(S, e))) is orthonormal using 7.49
        := (isometry_characterizations ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          ‹(Set.univ : Set (Fin n → F)) ≠ {0}› ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          ‹(Set.univ : Set (Fin n → F)) ≠ {0}› S ‹IsOrthonormalBasis Set.univ e›
            ‹IsOrthonormalBasis Set.univ e›).iff
              (i := 0) (j := 4) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)
      We have (col (ℳ(S, e))) is orthonormal
        := this.mp ‹IsIsometry S›
      Then Q is a unitary matrix, proving that (d) implies (a)
        := by rw [← ‹ℳ(S, e) = Q›]; exact this

Theorem inner_finset_sum_left
  Let n ∈ ℕ and S : Finset (Fin n) and u : Fin n → V and v ∈ V.
  Then ⟪∑ k ∈ S, u k, v⟫ = ∑ k ∈ S, ⟪u k, v⟫.
Proof
  We have ⟪0, v⟫ = 0 using 6.6
    := inner_basic.2.1 v
  Then ⟪∑ k ∈ S, u k, v⟫ = ∑ k ∈ S, ⟪u k, v⟫ using Arta.Almanac.FiniteSums.sum_map
    := Arta.Almanac.FiniteSums.sum_map S (f := fun w ↦ ⟪w, v⟫) u
      this (fun x y ↦ inner_add_left x y v)

Theorem inner_combination_left
  Let n ∈ ℕ and u : Fin n → V and a : Fin n → F and v ∈ V.
  Then ⟪∑ k, a k • u k, v⟫ = ∑ k, a k ⋅ ⟪u k, v⟫.
Proof
  We have ⟪∑ k, a k • u k, v⟫ = ∑ k, ⟪a k • u k, v⟫ using inner_finset_sum_left
    := inner_finset_sum_left Finset.univ (fun k ↦ a k • u k) v
  We claim that ∀ k, ⟪a k • u k, v⟫ = a k ⋅ ⟪u k, v⟫
    Let k ∈ Fin n
    Then ⟪a k • u k, v⟫ = a k ⋅ ⟪u k, v⟫ using inner_scale_left
      := inner_scale_left (a k) (u k) v
  Then ⟪∑ k, a k • u k, v⟫ = ∑ k, a k ⋅ ⟪u k, v⟫ using Arta.Almanac.FiniteSums.sum_equal
    := by
      rw [‹⟪∑ k, a k • u k, v⟫ = ∑ k, ⟪a k • u k, v⟫›]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)

Theorem orthonormal_combination_coefficient
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is orthonormal.
  Let a : Fin n → F and j ∈ Fin n.
  Then ⟪∑ k, a k • e k, e j⟫ = a j.
Proof
  We claim that ∀ k, a k ⋅ ⟪e k, e j⟫ = if k = j then a j else 0
    Let k ∈ Fin n
    We consider the cases of k = j
    Case k = j
      Then a k ⋅ ⟪e k, e j⟫ = a j
        := by rw [this, ‹IsOrthonormal e› j j, ite_eq_left rfl]; ring
    Case k ≠ j
      Then a k ⋅ ⟪e k, e j⟫ = 0
        := by rw [‹IsOrthonormal e› k j, ite_eq_right this]; ring
  We have (∑ k, a k ⋅ ⟪e k, e j⟫) = a j
      using Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_single
    := by
      rw [Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)]
      exact Arta.Almanac.FiniteSums.sum_single j (a j)
  Then ⟪∑ k, a k • e k, e j⟫ = a j using inner_combination_left
    := by rw [inner_combination_left e a (e j)]; exact this

Theorem orthonormal_prefix_orthogonal
  Let n ∈ ℕ and e : Fin n → V and k, j ∈ Fin n.
  Suppose e is orthonormal.
  Suppose k < j.
  Let v ∈ span (upTo e k).
  Then ⟪v, e j⟫ = 0.
Proof
  Choose a ∈ Fin n → F such that v = ∑ i, a i • upTo e k i
    := ‹v ∈ span (upTo e k)›
  We claim that ∀ i, a i ⋅ ⟪upTo e k i, e j⟫ = 0
    Let i ∈ Fin n
    We consider the cases of i ≤ k
    Case i ≤ k
      We have i ≠ j
        := by omega
      Then a i ⋅ ⟪upTo e k i, e j⟫ = 0
        := by rw [upTo, ite_eq_left ‹i ≤ k›, ‹IsOrthonormal e› i j, ite_eq_right this]; ring
    Case ¬ i ≤ k
      Then a i ⋅ ⟪upTo e k i, e j⟫ = 0 using 6.6
        := by rw [upTo, ite_eq_right this, inner_basic.2.1]; ring
  We have (∑ i, a i ⋅ ⟪upTo e k i, e j⟫) = 0
      using Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_zero
    := by
      rw [Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)]
      exact Arta.Almanac.FiniteSums.sum_zero Finset.univ
  Then ⟪v, e j⟫ = 0 using inner_combination_left
    := by rw [‹v = ∑ i, a i • upTo e k i›, inner_combination_left]; exact this

Theorem vector_subtract_add
  Let u, v ∈ V.
  Then (u - v) + v = u.
Proof
  We have u - v = u + -v
    := rfl
  Then (u - v) + v = u
    := by rw [this, VectorSpace.associativity,
      VectorSpace.commutativity (-v) v, inverse_equation, VectorSpace.additive_identity]

Theorem inner_subtract_left
  Let u, v, w ∈ V.
  Then ⟪u - v, w⟫ = ⟪u, w⟫ - ⟪v, w⟫.
Proof
  We have ⟪u - v, w⟫ + ⟪v, w⟫ = ⟪u, w⟫ using inner_add_left and vector_subtract_add
    := by rw [← inner_add_left, vector_subtract_add]
  Then ⟪u - v, w⟫ = ⟪u, w⟫ - ⟪v, w⟫
    := by rw [← this]; ring

Theorem normalized_vector_recovered
  Let v ∈ V.
  Suppose v ≠ 0.
  Then (‖v‖ : F) • (((‖v‖ : F)⁻¹) • v) = v.
Proof
  We have 0 < ‖v‖ using norm_positive
    := norm_positive ‹v ≠ 0›
  We have (‖v‖ : F) ≠ 0 using real_cast_ne_zero
    := real_cast_ne_zero (by linarith)
  Then (‖v‖ : F) • (((‖v‖ : F)⁻¹) • v) = v using scalar_inverse_product
    := by rw [← VectorSpace.scalar_associativity, (scalar_inverse_product this).1,
      VectorSpace.multiplicative_identity]

@[junk_condition]
Theorem indexed_norm_square_ne_zero
  Let n ∈ ℕ and f : Fin n → V.
  Suppose ∀ k, f k ≠ 0.
  Let k ∈ Fin n.
  Then (‖f k‖ : F) ^ 2 ≠ 0.
Proof
  We have (‖f k‖ : F) ≠ 0 using indexed_norm_coe_ne_zero
    := indexed_norm_coe_ne_zero f ‹∀ k, f k ≠ 0› k
  Suppose for a contradiction that (‖f k‖ : F) ^ 2 = 0
  We have (‖f k‖ : F) ⋅ ‖f k‖ = 0
    := by rw [← this]; ring
  We have (‖f k‖ : F) = 0 ∨ (‖f k‖ : F) = 0 using product_zero
    := (product_zero _ _).mp this
  We have (‖f k‖ : F) = 0
    := this.resolve_left ‹(‖f k‖ : F) ≠ 0›
  This is a contradiction

Theorem gram_schmidt_diagonal
  Let n ∈ ℕ and v, f : Fin n → V.
  Suppose ∀ k, f k ≠ 0.
  Suppose ∀ k, f k = v k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
    (⟪v k, f j⟫ / ‖f j‖ ^ 2) • f j.
  Suppose (fun k ↦ ((‖f k‖ : F)⁻¹) • f k) is orthonormal.
  Then ∀ k, ⟪v k, ((‖f k‖ : F)⁻¹) • f k⟫ = ‖f k‖.
Proof
  Define e = fun k ↦ ((‖f k‖ : F)⁻¹) • f k
  We claim that ∀ k, f k = (‖f k‖ : F) • e k
    Let k ∈ Fin n
    We have f k ≠ 0
      := ‹∀ k, f k ≠ 0› k
    Then f k = (‖f k‖ : F) • e k using normalized_vector_recovered
      := (normalized_vector_recovered this).symm
  Let k ∈ Fin n
  Define S = Finset.univ.filter (fun j ↦ j < k)
  Define d = fun j ↦ ⟪v k, f j⟫ / ‖f j‖ ^ 2
  Define h = fun w ↦ ⟪w, e k⟫
  We have f k = (‖f k‖ : F) • e k
    := ‹∀ k, f k = (‖f k‖ : F) • e k› k
  We have ⟪f k, e k⟫ = ⟪(‖f k‖ : F) • e k, e k⟫
    := congrArg h this
  We have ⟪f k, e k⟫ = ‖f k‖ using inner_scale_left
    := by rw [this, inner_scale_left, ‹IsOrthonormal e› k k, ite_eq_left rfl]; ring
  We claim that ∀ j ∈ S, ⟪d j • f j, e k⟫ = 0
    Let j ∈ S
    We have j < k using Arta.Almanac.FiniteSets.member_filter
      := ((Arta.Almanac.FiniteSets.member_filter _ _).mp ‹j ∈ S›).2
    We have j ≠ k
      := by omega
    Then ⟪d j • f j, e k⟫ = 0 using inner_scale_left
      := by rw [inner_scale_left, ‹∀ j, f j = (‖f j‖ : F) • e j› j,
        inner_scale_left, ‹IsOrthonormal e› j k, ite_eq_right this]; ring
  We have ⟪∑ j ∈ S, d j • f j, e k⟫ = 0
      using inner_finset_sum_left, Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_zero
    := by
      rw [inner_finset_sum_left S (fun j ↦ d j • f j) (e k),
        Arta.Almanac.FiniteSums.sum_equal this]
      exact Arta.Almanac.FiniteSums.sum_zero S
  We have ⟪f k, e k⟫ = ⟪v k, e k⟫ using inner_subtract_left
    := by rw [‹∀ k, f k = v k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
      (⟪v k, f j⟫ / ‖f j‖ ^ 2) • f j› k, inner_subtract_left, this]; ring
  Then ⟪v k, e k⟫ = ‖f k‖
    := this.symm.trans ‹⟪f k, e k⟫ = ‖f k‖›

Theorem orthonormal_triangular_vectors
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is linearly independent.
  Then ∃ e : Fin n → V, e is orthonormal ∧
    (∀ k, span (upTo v k) = span (upTo e k)) ∧
      ∀ k, im ⟪v k, e k⟫ = 0 ∧ 0 < re ⟪v k, e k⟫.
Proof
  Choose f ∈ Fin n → V such that (∀ k, f k ≠ 0) ∧
      (∀ k, f k = v k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
        (⟪v k, f j⟫ / ‖f j‖ ^ 2) • f j) ∧
      (fun k ↦ ((‖f k‖ : F)⁻¹) • f k) is orthonormal ∧
      ∀ k, span (upTo v k) = span (upTo (fun j ↦ ((‖f j‖ : F)⁻¹) • f j) k),
      and call this orthogonalization using 6.32
    := gram_schmidt ‹LinIndep v›
  Define e = fun k ↦ ((‖f k‖ : F)⁻¹) • f k
  We have ∀ k, ⟪v k, e k⟫ = ‖f k‖ using gram_schmidt_diagonal and orthogonalization
    := gram_schmidt_diagonal orthogonalization.1 orthogonalization.2.1 orthogonalization.2.2.1
  We claim that ∀ k, im ⟪v k, e k⟫ = 0 ∧ 0 < re ⟪v k, e k⟫
    Let k ∈ Fin n
    We have f k ≠ 0 using orthogonalization
      := orthogonalization.1 k
    We have 0 < ‖f k‖ using norm_positive
      := norm_positive this
    Then im ⟪v k, e k⟫ = 0 ∧ 0 < re ⟪v k, e k⟫ using real_cast_parts
      := by rw [‹∀ k, ⟪v k, e k⟫ = ‖f k‖› k,
        (real_cast_parts _).1, (real_cast_parts _).2]; exact ⟨rfl, this⟩
  Then ∃ e : Fin n → V, e is orthonormal ∧
      (∀ k, span (upTo v k) = span (upTo e k)) ∧
        ∀ k, im ⟪v k, e k⟫ = 0 ∧ 0 < re ⟪v k, e k⟫ using orthogonalization
    := ⟨e, orthogonalization.2.2.1, orthogonalization.2.2.2, this⟩

Theorem triangular_column_expansion
  Let n ∈ ℕ and A, Q, R : Fin n → Fin n → F.
  Suppose A = matrix_product Q R.
  Then ∀ k, col A k = ∑ j, R j k • col Q j.
Proof
  Let k ∈ Fin n
  Then col A k = ∑ j, R j k • col Q j using 3.51
    := by rw [‹A = matrix_product Q R›]; exact (mul_eq_combinations Q R).1 k

Theorem qr_exists
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Suppose (col A) is linearly independent.
  Then ∃ Q R : Fin n → Fin n → F,
    Q is a unitary matrix ∧ R is upper triangular ∧
      (∀ k, im (R k k) = 0 ∧ 0 < re (R k k)) ∧
      A = matrix_product Q R.
Proof
  Define v = col A
  Choose e ∈ Fin n → (Fin n → F) such that e is orthonormal ∧
      (∀ k, span (upTo v k) = span (upTo e k)) ∧
        ∀ k, im (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (v k) (e k)) = 0 ∧
          0 < re (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (v k) (e k)),
      and call this orthogonalization using orthonormal_triangular_vectors
    := orthonormal_triangular_vectors ‹LinIndep (col A)›
  Define Q = fun j k : Fin n ↦ e k j
  Define R = fun j k : Fin n ↦ InnerProductSpace.inner_product (self := euclideanInnerSpace n) (v k) (e j)
  We have e is orthonormal using orthogonalization
    := orthogonalization.1
  We have IsOrthonormalBasis (Set.univ : Set (Fin n → F)) e using square_orthonormal_basis
    := square_orthonormal_basis this
  We have Q is a unitary matrix
    := ‹IsOrthonormal e›
  We claim that R is upper triangular
    Let j, k ∈ Fin n
    Suppose k < j
    We have upTo v k k = v k
      := ite_eq_left (by omega)
    We have v k ∈ span (upTo v k) using 2.6
      := by rw [← this]; exact (span_smallest (upTo v k)).2.1 k
    We have v k ∈ span (upTo e k) using orthogonalization
      := by rw [← orthogonalization.2.1 k]; exact this
    Then R j k = 0 using orthonormal_prefix_orthogonal
      := orthonormal_prefix_orthogonal ‹IsOrthonormal e› ‹k < j› this
  We claim that A = matrix_product Q R
    It suffices to show that ∀ j k : Fin n, A j k = matrix_product Q R j k
      := Arta.Almanac.Functions.equal_two_variables
    Let j, k ∈ Fin n
    We have v k = ∑ i, R i k • e i using 6.30
      := (orthonormal_expansion (v k) (v k)
        ‹IsOrthonormalBasis (Set.univ : Set (Fin n → F)) e›).1
    We have col (matrix_product Q R) k = ∑ i, R i k • e i using 3.51
      := (mul_eq_combinations Q R).1 k
    We have v k = col (matrix_product Q R) k
      := ‹v k = ∑ i, R i k • e i›.trans this.symm
    Then A j k = matrix_product Q R j k
      := congrFun this j
  We have ∀ k, im (R k k) = 0 ∧ 0 < re (R k k) using orthogonalization
    := orthogonalization.2.2
  Then ∃ Q R : Fin n → Fin n → F,
      Q is a unitary matrix ∧ R is upper triangular ∧
        (∀ k, im (R k k) = 0 ∧ 0 < re (R k k)) ∧
        A = matrix_product Q R
    := ⟨Q, R, ‹IsUnitaryMatrix Q›, ‹upper_triangular_matrix R›, this,
      ‹A = matrix_product Q R›⟩

Theorem vector_add_cancel_right
  Let u, v, w ∈ V.
  Suppose u + w = v + w.
  Then u = v.
Proof
  We have (u + w) + -w = (v + w) + -w
    := congrArg (fun z ↦ z + -w) ‹u + w = v + w›
  Then u = v
    := by rw [VectorSpace.associativity, VectorSpace.associativity,
      inverse_equation, VectorSpace.additive_identity, VectorSpace.additive_identity] at this; exact this

Theorem orthonormal_norm_one
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is orthonormal.
  Then ∀ k, ‖e k‖ = 1.
Proof
  Let k ∈ Fin n
  We have ‖e k‖ ^ 2 = 1 using norm_square_inner and real_part_one
    := by rw [norm_square_inner, ‹IsOrthonormal e› k k, ite_eq_left rfl,
      real_part_one]
  We have e k ≠ 0 using orthonormal_nonzero
    := orthonormal_nonzero ‹IsOrthonormal e› k
  We have 0 < ‖e k‖ using norm_positive
    := norm_positive this
  Then ‖e k‖ = 1
    := by nlinarith [‹‖e k‖ ^ 2 = 1›]

Theorem positive_normalized_vectors_unique
  Let u, v ∈ V and a, b ∈ F.
  Suppose ‖u‖ = 1 and ‖v‖ = 1.
  Suppose im a = 0 ∧ 0 < re a.
  Suppose im b = 0 ∧ 0 < re b.
  Suppose a • u = b • v.
  Then u = v.
Proof
  We have re a = a using cast_real_part
    := cast_real_part ‹RCLike.im a = 0 ∧ 0 < RCLike.re a›.1
  We have re b = b using cast_real_part
    := cast_real_part ‹RCLike.im b = 0 ∧ 0 < RCLike.re b›.1
  We have 0 ≤ re a
    := by linarith [‹RCLike.im a = 0 ∧ 0 < RCLike.re a›.2]
  We have ‖(re a : F)‖ = re a using scalar_norm_real
    := scalar_norm_real this
  We have ‖a‖ = re a
    := by rw [‹RCLike.re a = a›] at this; exact this
  We have 0 ≤ re b
    := by linarith [‹RCLike.im b = 0 ∧ 0 < RCLike.re b›.2]
  We have ‖(re b : F)‖ = re b using scalar_norm_real
    := scalar_norm_real this
  We have ‖b‖ = re b
    := by rw [‹RCLike.re b = b›] at this; exact this
  We have ‖a • u‖ = ‖b • v‖
    := congrArg norm ‹a • u = b • v›
  We have re a ⋅ 1 = re b ⋅ 1 using 6.9
    := by rw [(norm_basic u).2 a, (norm_basic v).2 b, ‹‖u‖ = 1›, ‹‖v‖ = 1›,
      ‹‖a‖ = RCLike.re a›, ‹‖b‖ = RCLike.re b›] at this; exact this
  We have re a = re b
    := by nlinarith [‹RCLike.re a ⋅ 1 = RCLike.re b ⋅ 1›]
  We have im a = im b
    := by rw [‹RCLike.im a = 0 ∧ 0 < RCLike.re a›.1, ‹RCLike.im b = 0 ∧ 0 < RCLike.re b›.1]
  We have a = b using scalar_equal_of_parts
    := scalar_equal_of_parts ‹RCLike.re a = RCLike.re b› this
  We have a ≠ 0 using real_cast_ne_zero
    := by
      rw [← ‹RCLike.re a = a›]
      exact real_cast_ne_zero
        (by linarith [‹RCLike.im a = 0 ∧ 0 < RCLike.re a›.2])
  We have a⁻¹ • (a • u) = a⁻¹ • (a • v)
    := by rw [‹a • u = b • v›, ‹a = b›]
  Then u = v using scalar_inverse_product
    := by rw [← VectorSpace.scalar_associativity, ← VectorSpace.scalar_associativity,
      (scalar_inverse_product ‹a ≠ 0›).2, VectorSpace.multiplicative_identity,
      VectorSpace.multiplicative_identity] at this; exact this

Theorem orthonormal_triangular_unique
  Let n ∈ ℕ and v, e, q : Fin n → V and R, S : Fin n → Fin n → F.
  Suppose e is orthonormal and q is orthonormal.
  Suppose R is upper triangular and S is upper triangular.
  Suppose ∀ k, im (R k k) = 0 ∧ 0 < re (R k k).
  Suppose ∀ k, im (S k k) = 0 ∧ 0 < re (S k k).
  Suppose ∀ k, v k = ∑ j, R j k • e j.
  Suppose ∀ k, v k = ∑ j, S j k • q j.
  Then e = q.
Proof
  We claim that ∀ m : ℕ, ∀ k : Fin n, k.val = m → e k = q k
    Let m ∈ ℕ
    We use strong induction on m
    Let k ∈ Fin n
    Suppose k.val = m
    We claim that ∀ j : Fin n, j < k → e j = q j
      Let j ∈ Fin n
      Suppose j < k
      By the induction hypothesis, e j = q j
        := ih j.val (by omega) j rfl
    We claim that ∀ j : Fin n, j < k → R j k = S j k
      Let j ∈ Fin n
      Suppose j < k
      We have e j = q j
        := ‹∀ j : Fin n, j < k → e j = q j› j this
      We have ⟪v k, e j⟫ = R j k using orthonormal_combination_coefficient
        := by
          rw [‹∀ k, v k = ∑ j, R j k • e j› k]
          exact
            orthonormal_combination_coefficient ‹IsOrthonormal e› (fun i ↦ R i k) j
      We have ⟪v k, q j⟫ = S j k using orthonormal_combination_coefficient
        := by
          rw [‹∀ k, v k = ∑ j, S j k • q j› k]
          exact
            orthonormal_combination_coefficient ‹IsOrthonormal q› (fun i ↦ S i k) j
      Then R j k = S j k
        := by rw [← ‹⟪v k, e j⟫ = R j k›, ‹e j = q j›, this]
    We claim that ∀ j ∈ Finset.univ.erase k, R j k • e j = S j k • q j
      Let j ∈ Finset.univ.erase k
      We have j ≠ k using Arta.Almanac.FiniteSets.member_erase
        := ((Arta.Almanac.FiniteSets.member_erase _ _ _).mp ‹j ∈ Finset.univ.erase k›).1
      We consider the cases j < k and k < j
        := by omega
      Case j < k
        Then R j k • e j = S j k • q j
          := by rw [‹∀ j : Fin n, j < k → e j = q j› j this,
            ‹∀ j : Fin n, j < k → R j k = S j k› j this]
      Case k < j
        Then R j k • e j = S j k • q j using 1.30
          := by rw [‹upper_triangular_matrix R› j k this,
            ‹upper_triangular_matrix S› j k this, zero_smul, zero_smul]
    We have (∑ j ∈ Finset.univ.erase k, R j k • e j) =
        ∑ j ∈ Finset.univ.erase k, S j k • q j using Arta.Almanac.FiniteSums.sum_equal
      := Arta.Almanac.FiniteSums.sum_equal this
    We have v k = R k k • e k + (∑ j ∈ Finset.univ.erase k, R j k • e j)
        using Arta.Almanac.FiniteSums.sum_split_at
      := by
        rw [‹∀ k, v k = ∑ j, R j k • e j› k]
        exact Arta.Almanac.FiniteSums.sum_split_at k (fun j ↦ R j k • e j)
    We have v k = R k k • e k + (∑ j ∈ Finset.univ.erase k, S j k • q j)
      := by rw [← ‹(∑ j ∈ Finset.univ.erase k, R j k • e j) =
        ∑ j ∈ Finset.univ.erase k, S j k • q j›]; exact this
    We have v k = S k k • q k + (∑ j ∈ Finset.univ.erase k, S j k • q j)
        using Arta.Almanac.FiniteSums.sum_split_at
      := by
        rw [‹∀ k, v k = ∑ j, S j k • q j› k]
        exact Arta.Almanac.FiniteSums.sum_split_at k (fun j ↦ S j k • q j)
    We have R k k • e k + (∑ j ∈ Finset.univ.erase k, S j k • q j) =
        S k k • q k + (∑ j ∈ Finset.univ.erase k, S j k • q j)
      := ‹v k = R k k • e k + (∑ j ∈ Finset.univ.erase k, S j k • q j)›.symm.trans this
    We have R k k • e k = S k k • q k using vector_add_cancel_right
      := vector_add_cancel_right this
    We have ‖e k‖ = 1 using orthonormal_norm_one
      := orthonormal_norm_one ‹IsOrthonormal e› k
    We have ‖q k‖ = 1 using orthonormal_norm_one
      := orthonormal_norm_one ‹IsOrthonormal q› k
    We have im (R k k) = 0 ∧ 0 < re (R k k)
      := ‹∀ k, RCLike.im (R k k) = 0 ∧ 0 < RCLike.re (R k k)› k
    We have im (S k k) = 0 ∧ 0 < re (S k k)
      := ‹∀ k, RCLike.im (S k k) = 0 ∧ 0 < RCLike.re (S k k)› k
    Then e k = q k using positive_normalized_vectors_unique
      := positive_normalized_vectors_unique ‹‖e k‖ = 1› ‹‖q k‖ = 1›
        ‹RCLike.im (R k k) = 0 ∧ 0 < RCLike.re (R k k)›
        ‹RCLike.im (S k k) = 0 ∧ 0 < RCLike.re (S k k)›
        ‹R k k • e k = S k k • q k›
  Then e = q
    := funext (fun k ↦ this k.val k rfl)

Theorem qr_unique
  Let n ∈ ℕ and A, Q, R, P, S : Fin n → Fin n → F.
  Suppose Q is a unitary matrix and P is a unitary matrix.
  Suppose R is upper triangular and S is upper triangular.
  Suppose ∀ k, im (R k k) = 0 ∧ 0 < re (R k k).
  Suppose ∀ k, im (S k k) = 0 ∧ 0 < re (S k k).
  Suppose A = matrix_product Q R and A = matrix_product P S.
  Then Q = P ∧ R = S.
Proof
  We have ∀ k, col A k = ∑ j, R j k • col Q j using triangular_column_expansion
    := triangular_column_expansion ‹A = matrix_product Q R›
  We have ∀ k, col A k = ∑ j, S j k • col P j using triangular_column_expansion
    := triangular_column_expansion ‹A = matrix_product P S›
  We have col Q = col P using orthonormal_triangular_unique
    := orthonormal_triangular_unique ‹IsUnitaryMatrix Q› ‹IsUnitaryMatrix P›
      ‹upper_triangular_matrix R› ‹upper_triangular_matrix S›
      ‹∀ k, RCLike.im (R k k) = 0 ∧ 0 < RCLike.re (R k k)›
      ‹∀ k, RCLike.im (S k k) = 0 ∧ 0 < RCLike.re (S k k)›
      ‹∀ k, col A k = ∑ j, R j k • col Q j› this
  We claim that ∀ j k : Fin n, Q j k = P j k
    Let j, k ∈ Fin n
    We have col Q k = col P k
      := congrFun ‹col Q = col P› k
    Then Q j k = P j k
      := congrFun this j
  We have Q = P using Arta.Almanac.Functions.equal_two_variables
    := Arta.Almanac.Functions.equal_two_variables this
  We claim that ∀ j k : Fin n, R j k = S j k
    Let j, k ∈ Fin n
    We have InnerProductSpace.inner_product (self := euclideanInnerSpace n) (col A k) (col Q j) = R j k
        using orthonormal_combination_coefficient
      := by
        rw [‹∀ k, col A k = ∑ j, R j k • col Q j› k]
        exact
          orthonormal_combination_coefficient ‹IsUnitaryMatrix Q› (fun i ↦ R i k) j
    We have InnerProductSpace.inner_product (self := euclideanInnerSpace n) (col A k) (col P j) = S j k
        using orthonormal_combination_coefficient
      := by
        rw [‹∀ k, col A k = ∑ j, S j k • col P j› k]
        exact
          orthonormal_combination_coefficient ‹IsUnitaryMatrix P› (fun i ↦ S i k) j
    Then R j k = S j k
      := by rw [← ‹InnerProductSpace.inner_product (self := euclideanInnerSpace n) (col A k) (col Q j) = R j k›,
        ‹Q = P›, this]
  Then Q = P ∧ R = S using Arta.Almanac.Functions.equal_two_variables
    := ⟨‹Q = P›, Arta.Almanac.Functions.equal_two_variables this⟩

Theorem 7.58 qr_factorization (QR factorization)
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Suppose (col A) is linearly independent.
  Then ∃! p : (Fin n → Fin n → F) × (Fin n → Fin n → F),
    p.1 is a unitary matrix ∧ p.2 is upper triangular ∧
      (∀ k, im (p.2 k k) = 0 ∧ 0 < re (p.2 k k)) ∧
      A = matrix_product p.1 p.2.
Proof
  Choose Q ∈ Fin n → Fin n → F such that ∃ R : Fin n → Fin n → F,
      Q is a unitary matrix ∧ R is upper triangular ∧
        (∀ k, im (R k k) = 0 ∧ 0 < re (R k k)) ∧
        A = matrix_product Q R using qr_exists
    := qr_exists ‹LinIndep (col A)›
  Choose R ∈ Fin n → Fin n → F such that
      Q is a unitary matrix ∧ R is upper triangular ∧
        (∀ k, im (R k k) = 0 ∧ 0 < re (R k k)) ∧
        A = matrix_product Q R, and call this factorization
    := this
  Take (Q, R)
  Then Q is a unitary matrix ∧ R is upper triangular ∧
      (∀ k, im (R k k) = 0 ∧ 0 < re (R k k)) ∧
      A = matrix_product Q R, as desired using factorization
    := factorization
  Let p ∈ (Fin n → Fin n → F) × (Fin n → Fin n → F)
    Suppose p.1 is a unitary matrix ∧ p.2 is upper triangular ∧
      (∀ k, im (p.2 k k) = 0 ∧ 0 < re (p.2 k k)) ∧
      A = matrix_product p.1 p.2, and call this alternative
    We have p.1 = Q ∧ p.2 = R using qr_unique, factorization and alternative
      := qr_unique alternative.1 factorization.1 alternative.2.1 factorization.2.1
        alternative.2.2.1 factorization.2.2.1 alternative.2.2.2 factorization.2.2.2
    Then p = (Q, R), as desired
      := Prod.ext this.1 this.2

Theorem 7.61 positive_invertible_iff (positive invertible operator)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is self-adjoint.
  Then (T is positive ∧ T is invertible) ↔
    ∀ v : V, v ≠ 0 → im ⟪T v, v⟫ = 0 ∧ 0 < re ⟪T v, v⟫.
Proof of the forward direction
  Suppose T is positive ∧ T is invertible
  Let v ∈ V
  Suppose v ≠ 0
  We claim that T v ≠ 0
    Suppose for a contradiction that T v = 0
    By 3.63, ∀ u w : V, T u = T w → u = w
      := ((invertible_iff T).mp ‹IsPositive T ∧ IsInvertible T›.2).1
    By 3.10, T v = T 0
      := by rw [‹T v = 0›, linear_map_zero T]
    Hence v = 0
      := ‹∀ u w : V, T u = T w → u = w› v 0 this
    This is a contradiction
  We claim that ⟪T v, v⟫ ≠ 0
    Suppose for a contradiction that ⟪T v, v⟫ = 0
    By 7.43, T v = 0
      := positive_inner_eq_zero
        ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsPositive T ∧ IsInvertible T›.1 this
    This is a contradiction
  We have im ⟪T v, v⟫ = 0 ∧ 0 ≤ re ⟪T v, v⟫ using 7.34
    := ‹IsPositive T ∧ IsInvertible T›.1.2 v
  We claim that re ⟪T v, v⟫ ≠ 0
    Suppose for a contradiction that re ⟪T v, v⟫ = 0
    We have ⟪T v, v⟫ = 0 using zero_of_parts
      := zero_of_parts this
        ‹RCLike.im ⟪T v, v⟫ = 0 ∧ 0 ≤ RCLike.re ⟪T v, v⟫›.1
    This is a contradiction
  Hence im ⟪T v, v⟫ = 0 ∧ 0 < re ⟪T v, v⟫, as desired
    := ⟨‹RCLike.im ⟪T v, v⟫ = 0 ∧ 0 ≤ RCLike.re ⟪T v, v⟫›.1,
      by linarith (config := {splitNe := true})
        [‹RCLike.im ⟪T v, v⟫ = 0 ∧ 0 ≤ RCLike.re ⟪T v, v⟫›.2]⟩
Proof of the converse
  Suppose ∀ v : V, v ≠ 0 → im ⟪T v, v⟫ = 0 ∧ 0 < re ⟪T v, v⟫
  We claim that ∀ v : V, v ≠ 0 → T v ≠ 0
    Let v ∈ V
    Suppose v ≠ 0
    We have 0 < re ⟪T v, v⟫
      := (‹∀ v : V, v ≠ 0 → RCLike.im ⟪T v, v⟫ = 0 ∧
        0 < RCLike.re ⟪T v, v⟫› v this).2
    Suppose for a contradiction that T v = 0
    We have re ⟪T v, v⟫ = 0 using 6.6 and real_part_zero
      := by rw [this, inner_basic.2.1 v, real_part_zero]
    Because 0 < re ⟪T v, v⟫, re ⟪T v, v⟫ ≠ 0, a contradiction
      := Arta.Almanac.Reals.positive_nonzero ‹0 < re ⟪T v, v⟫›
  We claim that ∀ v ∈ null T, v = 0
    Let v ∈ null T
    Suppose for a contradiction that v ≠ 0
    Because v ∈ null T, T v = 0
      := ‹v ∈ null T›
    Because v ≠ 0, T v ≠ 0, a contradiction
      := ‹∀ v : V, v ≠ 0 → T v ≠ 0› v ‹v ≠ 0›
  We have 0 ∈ null T using 3.10
    := linear_map_zero T
  We have null T = {0} using Arta.Almanac.Sets.equal_singleton
    := (Arta.Almanac.Sets.equal_singleton (null T) 0).mpr ⟨this, ‹∀ v ∈ null T, v = 0›⟩
  Hence T is injective using 3.15
    := (injective_iff_null T).mpr this
  Thus T is invertible using 3.65
    := (invertible_injective_surjective
      ‹IsFiniteDimensional V› ‹IsFiniteDimensional V›
      rfl T).1.mpr this
  We claim that ∀ v : V, im ⟪T v, v⟫ = 0 ∧ 0 ≤ re ⟪T v, v⟫
    Let v ∈ V
    We consider the cases of v = 0
    Case v = 0
      Then im ⟪T v, v⟫ = 0 ∧ 0 ≤ re ⟪T v, v⟫
          using 6.6, imaginary_part_zero and real_part_zero
        := by rw [this, inner_basic.2.2.1, imaginary_part_zero, real_part_zero]; norm_num
    Case v ≠ 0
      We have im ⟪T v, v⟫ = 0 ∧ 0 < re ⟪T v, v⟫
        := ‹∀ v : V, v ≠ 0 → RCLike.im ⟪T v, v⟫ = 0 ∧
          0 < RCLike.re ⟪T v, v⟫› v this
      Then im ⟪T v, v⟫ = 0 ∧ 0 ≤ re ⟪T v, v⟫
        := ⟨this.1, by linarith [this.2]⟩
  Hence T is positive ∧ T is invertible, as desired using 7.34
    := ⟨⟨‹IsSelfAdjoint T›, this⟩, ‹IsInvertible T›⟩

Definition 7.62 IsPositiveDefinite (positive definite)
  Let n ∈ ℕ and B : Fin n → Fin n → F.
  B is positive definite iff conjTranspose B = B ∧
    ∀ x : Fin n → F, x ≠ 0 →
      im (∑ j, matrix_vec B x j ⋅ star (x j)) = 0 ∧
      0 < re (∑ j, matrix_vec B x j ⋅ star (x j)).

Theorem matrix_action_in_coordinates
  Let n ∈ ℕ.
  Let T be a linear map from (Fin n → F) to (Fin n → F).
  Let v ∈ Fin n → F.
  Then T v = matrix_vec (ℳ(T, col (identity_matrix n))) v.
Proof
  Define e = col (identity_matrix (F := F) n)
  Define A = ℳ(T, e)
  Choose S ∈ LinearMap (Fin n → F) (Fin n → F) such that
      (∀ v, S v = matrix_vec A v) ∧ ℳ(S, e) = A using matrix_linear_action
    := matrix_linear_action A
  We have e is a basis of (Set.univ : Set (Fin n → F)) using coordinate_basis_orthonormal
    := (coordinate_basis_orthonormal n).2
  We have S = T using operators_equal_of_matrix
    := operators_equal_of_matrix this ‹(∀ v, S v = matrix_vec A v) ∧ ℳ(S, e) = A›.2
  Then T v = matrix_vec A v
    := by rw [← this]; exact ‹(∀ v, S v = matrix_vec A v) ∧ ℳ(S, e) = A›.1 v

Theorem gram_matrix
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis Set.univ e.
  Then ℳ(adjoint T ⋅ T, e) = matrix_product (conjTranspose (ℳ(T, e))) (ℳ(T, e)).
Proof
  We have ℳ(adjoint T, e) = conjTranspose (ℳ(T, e)) using 7.9
    := matrix_adjoint ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› T
      ‹IsOrthonormalBasis Set.univ e› ‹IsOrthonormalBasis Set.univ e›
  We have ℳ(adjoint T ⋅ T, e) = matrix_product (ℳ(adjoint T, e)) (ℳ(T, e)) using 3.43
    := matrixOf_comp T (adjoint T) ‹IsOrthonormalBasis Set.univ e›.2
      ‹IsOrthonormalBasis Set.univ e›.2 ‹IsOrthonormalBasis Set.univ e›.2
  Then ℳ(adjoint T ⋅ T, e) = matrix_product (conjTranspose (ℳ(T, e))) (ℳ(T, e))
    := by rw [this, ‹ℳ(adjoint T, e) = conjTranspose (ℳ(T, e))›]

Theorem strict_gram_invertible
  Suppose V is finite-dimensional.
  Let T and R be linear maps from V to V.
  Suppose ∀ v : V, v ≠ 0 → 0 < re ⟪T v, v⟫.
  Suppose T = adjoint R ⋅ R.
  Then R is invertible.
Proof
  We claim that ∀ v : V, v ≠ 0 → R v ≠ 0
    Let v ∈ V
    Suppose v ≠ 0
    We have 0 < re ⟪T v, v⟫
      := ‹∀ v : V, v ≠ 0 → 0 < RCLike.re ⟪T v, v⟫› v this
    Suppose for a contradiction that R v = 0
    We have T v = 0 using operator_composition_apply and 3.10
      := by rw [‹T = adjoint R ⋅ R›, operator_composition_apply, this, linear_map_zero]
    We have re ⟪T v, v⟫ = 0 using 6.6 and real_part_zero
      := by rw [this, inner_basic.2.1 v, real_part_zero]
    Because 0 < re ⟪T v, v⟫, re ⟪T v, v⟫ ≠ 0, a contradiction
      := Arta.Almanac.Reals.positive_nonzero ‹0 < re ⟪T v, v⟫›
  Then R is invertible using invertible_of_nonzero
    := invertible_of_nonzero ‹IsFiniteDimensional V› this

Theorem invertible_coordinate_columns
  Let n ∈ ℕ.
  Let T be a linear map from (Fin n → F) to (Fin n → F).
  Suppose T is invertible.
  Then (col (ℳ(T, col (identity_matrix n)))) is linearly independent.
Proof
  Define A = ℳ(T, col (identity_matrix n))
  Let a ∈ Fin n → F
  Suppose (∑ k, a k • col A k) = 0
  We have matrix_vec A a = 0 using matrix_vec_combination
    := by rw [matrix_vec_combination A a]; exact this
  We have T a = 0 using matrix_action_in_coordinates
    := by rw [matrix_action_in_coordinates T a]; exact this
  We have T a = T 0 using 3.10
    := by rw [linear_map_zero T]; exact this
  We have ∀ u w : Fin n → F, T u = T w → u = w using 3.63
    := ((invertible_iff T).mp ‹IsInvertible T›).1
  We have a = 0
    := this a 0 ‹T a = T 0›
  Let k ∈ Fin n
  Then a k = 0
    := congrFun ‹a = 0› k

Theorem matrix_gram_entry
  Let n ∈ ℕ and A : Fin n → Fin n → F and j, k ∈ Fin n.
  Then matrix_product (conjTranspose A) A j k =
    InnerProductSpace.inner_product (self := euclideanInnerSpace n) (col A k) (col A j).
Proof
  We claim that ∀ i : Fin n, star (A i j) ⋅ A i k = A i k ⋅ star (A i j)
    Let i ∈ Fin n
    Then star (A i j) ⋅ A i k = A i k ⋅ star (A i j)
      := by ring
  Then matrix_product (conjTranspose A) A j k =
      InnerProductSpace.inner_product (self := euclideanInnerSpace n) (col A k) (col A j)
      using Arta.Almanac.FiniteSums.sum_equal
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)

Theorem inner_combination_right
  Let n ∈ ℕ and u : Fin n → V and a : Fin n → F and v ∈ V.
  Then ⟪v, ∑ k, a k • u k⟫ = ∑ k, star (a k) ⋅ ⟪v, u k⟫.
Proof
  We have ⟪v, 0⟫ = 0 using 6.6
    := inner_basic.2.2.1 v
  We have ⟪v, ∑ k, a k • u k⟫ = ∑ k, ⟪v, a k • u k⟫
      using Arta.Almanac.FiniteSums.sum_map and 6.6
    := Arta.Almanac.FiniteSums.sum_map Finset.univ (f := fun w ↦ ⟪v, w⟫)
      (fun k ↦ a k • u k) ‹⟪v, 0⟫ = 0›
      (fun x y ↦ inner_basic.2.2.2.1 v x y)
  We claim that ∀ k, ⟪v, a k • u k⟫ = star (a k) ⋅ ⟪v, u k⟫
    Let k ∈ Fin n
    Then ⟪v, a k • u k⟫ = star (a k) ⋅ ⟪v, u k⟫ using inner_scale_right
      := inner_scale_right (a k) v (u k)
  Then ⟪v, ∑ k, a k • u k⟫ = ∑ k, star (a k) ⋅ ⟪v, u k⟫
      using Arta.Almanac.FiniteSums.sum_equal
    := by
      rw [‹⟪v, ∑ k, a k • u k⟫ = ∑ k, ⟪v, a k • u k⟫›]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)

Theorem orthonormal_combinations_inner
  Let n ∈ ℕ and e : Fin n → V and a, b : Fin n → F.
  Suppose e is orthonormal.
  Then ⟪∑ k, a k • e k, ∑ k, b k • e k⟫ = ∑ k, a k ⋅ star (b k).
Proof
  We claim that ∀ k, star (b k) ⋅ ⟪∑ j, a j • e j, e k⟫ = a k ⋅ star (b k)
    Let k ∈ Fin n
    Then star (b k) ⋅ ⟪∑ j, a j • e j, e k⟫ = a k ⋅ star (b k)
        using orthonormal_combination_coefficient
      := by rw [orthonormal_combination_coefficient ‹IsOrthonormal e›]; ring
  Then ⟪∑ k, a k • e k, ∑ k, b k • e k⟫ = ∑ k, a k ⋅ star (b k)
      using inner_combination_right and Arta.Almanac.FiniteSums.sum_equal
    := by
      rw [inner_combination_right e b (∑ k, a k • e k)]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)

Theorem qr_gram
  Let n ∈ ℕ and A, Q, R : Fin n → Fin n → F.
  Suppose Q is a unitary matrix.
  Suppose A = matrix_product Q R.
  Then matrix_product (conjTranspose A) A = matrix_product (conjTranspose R) R.
Proof
  We have ∀ k, col A k = ∑ j, R j k • col Q j using triangular_column_expansion
    := triangular_column_expansion ‹A = matrix_product Q R›
  It suffices to show that ∀ j k : Fin n,
      matrix_product (conjTranspose A) A j k = matrix_product (conjTranspose R) R j k
      using Arta.Almanac.Functions.equal_two_variables
    := Arta.Almanac.Functions.equal_two_variables
  Let j, k ∈ Fin n
  We have InnerProductSpace.inner_product (self := euclideanInnerSpace n) (col A k) (col A j) =
      ∑ i, R i k ⋅ star (R i j) using orthonormal_combinations_inner
    := by
      rw [‹∀ k, col A k = ∑ j, R j k • col Q j› k,
        ‹∀ k, col A k = ∑ j, R j k • col Q j› j]
      exact orthonormal_combinations_inner (fun i ↦ R i k) (fun i ↦ R i j) ‹IsUnitaryMatrix Q›
  Then matrix_product (conjTranspose A) A j k = matrix_product (conjTranspose R) R j k
      using matrix_gram_entry
    := by rw [matrix_gram_entry A j k, matrix_gram_entry R j k]; exact this

Theorem equal_gram_unitary_quotient
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let A and S be linear maps from V to V.
  Suppose S is invertible.
  Suppose adjoint A ⋅ A = adjoint S ⋅ S.
  Then (A ⋅ inverse S) is unitary ∧ (A ⋅ inverse S) ⋅ S = A.
Proof
  Define U = (A ⋅ inverse S)
  We have inverse S ⋅ S = I ∧ S ⋅ inverse S = I using 3.61
    := (inverse_spec S).1 ‹IsInvertible S›
  We have S ⋅ inverse S = I ∧ inverse S ⋅ S = I
    := ⟨this.2, this.1⟩
  We claim that ∀ v : V, S (inverse S v) = v
    Let v ∈ V
    Then S (inverse S v) = v using operator_composition_apply and map_id_spec
      := by rw [← operator_composition_apply,
        ‹S ⋅ inverse S = I ∧ inverse S ⋅ S = I›.1, map_id_spec]
  We claim that U is an isometry
    Let v ∈ V
    Define x = inverse S v
    We have ⟪A x, A x⟫ = ⟪x, adjoint A (A x)⟫ using 7.1
      := (adjoint_spec A).1 ‹IsFiniteDimensional V› x (A x)
    We have (adjoint A ⋅ A) x = (adjoint S ⋅ S) x
      := congrArg (fun R : LinearMap V V ↦ R x)
        ‹adjoint A ⋅ A = adjoint S ⋅ S›
    We have adjoint A (A x) = adjoint S (S x) using operator_composition_apply
      := by rw [operator_composition_apply, operator_composition_apply] at this; exact this
    We have ⟪A x, A x⟫ = ⟪S x, S x⟫ using 7.1
      := by rw [‹⟪A x, A x⟫ = ⟪x, adjoint A (A x)⟫›, this,
        ← (adjoint_spec S).1 ‹IsFiniteDimensional V› x (S x)]
    We have ‖A x‖ ^ 2 = ‖v‖ ^ 2 using norm_square_inner
      := by rw [norm_square_inner, norm_square_inner, this, ‹∀ v : V, S (inverse S v) = v› v]
    We have 0 ≤ re ⟪A x, A x⟫
      := inner_self_nonnegative (A x)
    We have 0 ≤ ‖A x‖ using Arta.Almanac.Reals.sqrt_nonnegative
      := Arta.Almanac.Reals.sqrt_nonnegative this
    We have 0 ≤ re ⟪v, v⟫
      := inner_self_nonnegative v
    We have 0 ≤ ‖v‖ using Arta.Almanac.Reals.sqrt_nonnegative
      := Arta.Almanac.Reals.sqrt_nonnegative this
    We have ‖A x‖ = ‖v‖
      := by nlinarith [‹‖A x‖ ^ 2 = ‖v‖ ^ 2›]
    Then ‖U v‖ = ‖v‖ using operator_composition_apply
      := by rw [operator_composition_apply]; exact this
  We have U is invertible using isometry_invertible
    := isometry_invertible ‹IsFiniteDimensional V› this
  We claim that ∀ v : V, inverse S (S v) = v
    Let v ∈ V
    Then inverse S (S v) = v using operator_composition_apply and map_id_spec
      := by rw [← operator_composition_apply (inverse S) S v,
        ‹S ⋅ inverse S = I ∧ inverse S ⋅ S = I›.2, map_id_spec]
  We claim that U ⋅ S = A
    It suffices to show that ∀ v : V, (U ⋅ S) v = A v using linear_map_ext
      := linear_map_ext
    Let v ∈ V
    Then (U ⋅ S) v = A v using operator_composition_apply
      := by rw [operator_composition_apply, operator_composition_apply, ‹∀ v : V, inverse S (S v) = v› v]
  Then U is unitary ∧ U ⋅ S = A
    := ⟨⟨‹IsInvertible U›, ‹IsIsometry U›⟩, this⟩

Theorem 7.63 cholesky (Cholesky factorization)
  Let n ∈ ℕ and B : Fin n → Fin n → F.
  Suppose B is positive definite.
  Then ∃! R : Fin n → Fin n → F,
    R is upper triangular ∧ (∀ k, im (R k k) = 0 ∧ 0 < re (R k k)) ∧
      B = matrix_product (conjTranspose R) R.
Proof
  We consider the cases n = 0 and 0 < n
    := by omega
  Case n = 0
    We claim that ∀ C D : Fin n → Fin n → F, C = D
      Let C, D ∈ Fin n → Fin n → F
      It suffices to show that ∀ j k : Fin n, C j k = D j k
        := Arta.Almanac.Functions.equal_two_variables
      Let j, k ∈ Fin n
      We have j.val < n
        := j.isLt
      Then C j k = D j k
        := by omega
    We claim that B is upper triangular
      Let j, k ∈ Fin n
      Suppose k < j
      Then B j k = 0
        := by omega
    We claim that ∀ k, im (B k k) = 0 ∧ 0 < re (B k k)
      Let k ∈ Fin n
      We have k.val < n
        := k.isLt
      Then im (B k k) = 0 ∧ 0 < re (B k k)
        := by omega
    We have B = matrix_product (conjTranspose B) B
      := ‹∀ C D : Fin n → Fin n → F, C = D› B (matrix_product (conjTranspose B) B)
    Take B
    Then B is upper triangular ∧ (∀ k, im (B k k) = 0 ∧ 0 < re (B k k)) ∧
        B = matrix_product (conjTranspose B) B, as desired
      := ⟨‹upper_triangular_matrix B›,
        ‹∀ k, RCLike.im (B k k) = 0 ∧ 0 < RCLike.re (B k k)›, this⟩
    Let R ∈ Fin n → Fin n → F
      Suppose R is upper triangular ∧ (∀ k, im (R k k) = 0 ∧ 0 < re (R k k)) ∧
        B = matrix_product (conjTranspose R) R
      Then R = B, as desired
        := ‹∀ C D : Fin n → Fin n → F, C = D› R B
  Case 0 < n
    Define e = col (identity_matrix (F := F) n)
    We have IsOrthonormalBasis (Set.univ : Set (Fin n → F)) e using coordinate_basis_orthonormal
      := coordinate_basis_orthonormal n
    We have (Set.univ : Set (Fin n → F)) is finite-dimensional using coordinate_space_dimension
      := (coordinate_space_dimension n).1
    We have (Set.univ : Set (Fin n → F)) ≠ {0} using coordinate_space_nonzero
      := coordinate_space_nonzero ‹0 < n›
    Choose T ∈ LinearMap (Fin n → F) (Fin n → F) such that
        (∀ v, T v = matrix_vec B v) ∧ ℳ(T, e) = B using matrix_linear_action
      := matrix_linear_action B
    We have ℳ(adjoint T, e) = conjTranspose B using 7.9
      := by
        rw [← ‹(∀ v, T v = matrix_vec B v) ∧ ℳ(T, e) = B›.2]
        exact
          matrix_adjoint ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
            ‹(Set.univ : Set (Fin n → F)) ≠ {0}›
            ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
            ‹(Set.univ : Set (Fin n → F)) ≠ {0}› T
            ‹IsOrthonormalBasis Set.univ e› ‹IsOrthonormalBasis Set.univ e›
    We have ℳ(T, e) = ℳ(adjoint T, e)
      := by
        rw [‹(∀ v, T v = matrix_vec B v) ∧ ℳ(T, e) = B›.2, this]
        exact ‹IsPositiveDefinite B›.1.symm
    We have T is self-adjoint using operators_equal_of_matrix
      := operators_equal_of_matrix ‹IsOrthonormalBasis Set.univ e›.2 this
    We claim that (∀ v : Fin n → F, v ≠ 0 →
        im (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v) = 0 ∧
          0 < re (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v)),
        and call this strict_positivity
      Let v ∈ Fin n → F
      Suppose v ≠ 0
      Then im (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v) = 0 ∧
          0 < re (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v)
        := by
          rw [‹(∀ v, T v = matrix_vec B v) ∧ ℳ(T, e) = B›.1 v]
          exact
            ‹IsPositiveDefinite B›.2 v this
    We claim that (∀ v : Fin n → F,
        im (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v) = 0 ∧
          0 ≤ re (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v))
      Let v ∈ Fin n → F
      We consider the cases of v = 0
      Case v = 0
        We have InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v = 0 using 6.6
          := by rw [this, inner_basic.2.2.1]
        We have im (0 : F) = 0 using imaginary_part_zero
          := imaginary_part_zero
        We have 0 ≤ (0 : ℝ)
          := by norm_num
        We have 0 ≤ re (0 : F) using real_part_zero
          := by simp only [real_part_zero]; exact this
        Then im (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v) = 0 ∧
            0 ≤ re (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v)
          := by
            rw [‹InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v = 0›]
            exact ⟨‹RCLike.im (0 : F) = 0›, this⟩
      Case v ≠ 0
        We have im (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v) = 0 ∧
            0 < re (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v)
            using strict_positivity
          := strict_positivity v this
        We have im (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v) = 0
          := this.1
        We have 0 ≤ re (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v)
          := by linarith [‹RCLike.im (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v) = 0 ∧
            0 < RCLike.re (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v)›.2]
        Then im (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v) = 0 ∧
            0 ≤ re (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v)
          := ⟨‹RCLike.im (InnerProductSpace.inner_product (self := euclideanInnerSpace n) (T v) v) = 0›, this⟩
    We have T is positive
      := ⟨‹IsSelfAdjoint T›, this⟩
    We have T is positive ↔
        ∃ R : LinearMap (Fin n → F) (Fin n → F), T = adjoint R ⋅ R using 7.38
      := (positive_characterizations ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
        ‹(Set.univ : Set (Fin n → F)) ≠ {0}› T).iff (i := 0) (j := 5)
        (by simp only [List.length_cons, List.length_nil]; omega)
        (by simp only [List.length_cons, List.length_nil]; omega)
    Choose L ∈ LinearMap (Fin n → F) (Fin n → F) such that T = adjoint L ⋅ L
      := this.mp ‹IsPositive T›
    We have L is invertible using strict_gram_invertible and strict_positivity
      := strict_gram_invertible ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
        (fun v hv ↦ (strict_positivity v hv).2) ‹T = adjoint L ⋅ L›
    Define A = ℳ(L, e)
    We have (col A) is linearly independent using invertible_coordinate_columns
      := invertible_coordinate_columns ‹IsInvertible L›
    We have ∃! p : (Fin n → Fin n → F) × (Fin n → Fin n → F),
        p.1 is a unitary matrix ∧ p.2 is upper triangular ∧
          (∀ k, im (p.2 k k) = 0 ∧ 0 < re (p.2 k k)) ∧
          A = matrix_product p.1 p.2 using 7.58
      := qr_factorization ‹LinIndep (col A)›
    Choose p ∈ (Fin n → Fin n → F) × (Fin n → Fin n → F) such that
        p.1 is a unitary matrix ∧ p.2 is upper triangular ∧
          (∀ k, im (p.2 k k) = 0 ∧ 0 < re (p.2 k k)) ∧
          A = matrix_product p.1 p.2, and call this factorization using Arta.Almanac.Logic.unique_exists
      := Arta.Almanac.Logic.unique_exists this
    Define R = p.2
    We have B = matrix_product (conjTranspose A) A using gram_matrix
      := by
        rw [← ‹(∀ v, T v = matrix_vec B v) ∧ ℳ(T, e) = B›.2,
          ‹T = adjoint L ⋅ L›]
        exact gram_matrix ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          ‹(Set.univ : Set (Fin n → F)) ≠ {0}› L
          ‹IsOrthonormalBasis Set.univ e›
    We have B = matrix_product (conjTranspose R) R using qr_gram and factorization
      := by rw [this]; exact qr_gram factorization.1 factorization.2.2.2
    Take R
    Then R is upper triangular ∧ (∀ k, im (R k k) = 0 ∧ 0 < re (R k k)) ∧
        B = matrix_product (conjTranspose R) R, as desired using factorization
      := ⟨factorization.2.1, factorization.2.2.1, this⟩
    Let S ∈ Fin n → Fin n → F
      Suppose S is upper triangular ∧ (∀ k, im (S k k) = 0 ∧ 0 < re (S k k)) ∧
        B = matrix_product (conjTranspose S) S, and call this alternative
      Choose H ∈ LinearMap (Fin n → F) (Fin n → F) such that
          (∀ v, H v = matrix_vec S v) ∧ ℳ(H, e) = S using matrix_linear_action
        := matrix_linear_action S
      We have ℳ(adjoint H ⋅ H, e) = B using gram_matrix and alternative
        := by rw [gram_matrix ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          ‹(Set.univ : Set (Fin n → F)) ≠ {0}› H
          ‹IsOrthonormalBasis Set.univ e›,
          ‹(∀ v, H v = matrix_vec S v) ∧ ℳ(H, e) = S›.2]; exact alternative.2.2.symm
      We have ℳ(T, e) = ℳ(adjoint H ⋅ H, e)
        := ‹(∀ v, T v = matrix_vec B v) ∧ ℳ(T, e) = B›.2.trans this.symm
      We have T = adjoint H ⋅ H using operators_equal_of_matrix
        := operators_equal_of_matrix ‹IsOrthonormalBasis Set.univ e›.2 ‹ℳ(T, e) = ℳ(adjoint H ⋅ H, e)›
      We have H is invertible using strict_gram_invertible and strict_positivity
        := strict_gram_invertible ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          (fun v hv ↦ (strict_positivity v hv).2) this
      We have adjoint L ⋅ L = adjoint H ⋅ H
        := ‹T = adjoint L ⋅ L›.symm.trans ‹T = adjoint H ⋅ H›
      Define U = (L ⋅ inverse H)
      We have U is unitary ∧ U ⋅ H = L using equal_gram_unitary_quotient
        := equal_gram_unitary_quotient ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          ‹(Set.univ : Set (Fin n → F)) ≠ {0}› ‹IsInvertible H› this
      Define P = ℳ(U, e)
      We have matrix_product (conjTranspose P) P = identity_matrix n ∧
          matrix_product P (conjTranspose P) = identity_matrix n using unitary_matrix_products
        := unitary_matrix_products ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
          ‹(Set.univ : Set (Fin n → F)) ≠ {0}›
          ‹IsUnitary U ∧ U ⋅ H = L›.1 ‹IsOrthonormalBasis Set.univ e›
      We have P is a unitary matrix ↔ matrix_product (conjTranspose P) P = identity_matrix n ∧
          matrix_product P (conjTranspose P) = identity_matrix n using 7.57
        := (unitaryMatrix_characterizations P).iff (i := 0) (j := 3)
          (by simp only [List.length_cons, List.length_nil]; omega)
          (by simp only [List.length_cons, List.length_nil]; omega)
      We have P is a unitary matrix
        := this.mpr ‹matrix_product (conjTranspose P) P = identity_matrix n ∧
          matrix_product P (conjTranspose P) = identity_matrix n›
      We have ℳ(U ⋅ H, e) = matrix_product P (ℳ(H, e)) using 3.43
        := matrixOf_comp H U ‹IsOrthonormalBasis Set.univ e›.2
          ‹IsOrthonormalBasis Set.univ e›.2
          ‹IsOrthonormalBasis Set.univ e›.2
      We have ℳ(L, e) = matrix_product P S
        := by rw [← ‹IsUnitary U ∧ U ⋅ H = L›.2, this,
          ‹(∀ v, H v = matrix_vec S v) ∧ ℳ(H, e) = S›.2]
      We have A = matrix_product P S
        := this
      We have P = p.1 ∧ S = R using qr_unique, alternative and factorization
        := qr_unique ‹IsUnitaryMatrix P› factorization.1 alternative.1 factorization.2.1
          alternative.2.1 factorization.2.2.1 this factorization.2.2.2
      Then S = R, as desired
        := this.2


end Corpus.Axler
