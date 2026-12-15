import Corpus.Axler.Ch6B

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open Arta.Almanac.FiniteSets Arta.Almanac.Sets
open Arta.Almanac.Reals (square_root_nonnegative square_root_squared divide_positive positive_nonzero)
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

Definition 6.46 orthogonalComplement (orthogonal complement)
  Let U ⊆ V.
  Define orthogonalComplement U = {v : V | ∀ u ∈ U, ⟪u, v⟫ = 0}.

Theorem 6.48 orthogonalComplement_properties (properties of orthogonal complement)
  the following hold:
    (a) ∀ U : Set V, (orthogonalComplement U) is a subspace of V;
    (b) orthogonalComplement ({0} : Set V) = Set.univ;
    (c) orthogonalComplement V = {0};
    (d) ∀ U : Set V, U ∩ orthogonalComplement U ⊆ {0};
    (e) ∀ G H : Set V, G ⊆ H → orthogonalComplement H ⊆ orthogonalComplement G.
Proof of (a)
  Let U : Set V
  We claim that ∀ u ∈ U, ⟪u, 0⟫ = 0
    Let u ∈ U
    By 6.6, ⟪u, 0⟫ = 0, as desired
      := inner_basic.2.2.1 u
  Hence 0 ∈ orthogonalComplement U
    := this
  We claim that ∀ v ∈ orthogonalComplement U,
      ∀ w ∈ orthogonalComplement U,
      v + w ∈ orthogonalComplement U
    Let v ∈ orthogonalComplement U
    Let w ∈ orthogonalComplement U
    We claim that ∀ u ∈ U, ⟪u, v + w⟫ = 0
      Let u ∈ U
      By 6.6, ⟪u, v + w⟫ = ⟪u, v⟫ + ⟪u, w⟫
        := inner_basic.2.2.2.1 u v w
      Hence ⟪u, v + w⟫ = 0, as desired
        := by rw [this, ‹v ∈ orthogonalComplement U› u ‹u ∈ U›,
          ‹w ∈ orthogonalComplement U› u ‹u ∈ U›]; ring
    Thus v + w ∈ orthogonalComplement U, as desired
      := this
  We claim that ∀ a : F, ∀ v ∈ orthogonalComplement U,
      a • v ∈ orthogonalComplement U
    Let a ∈ F
    Let v ∈ orthogonalComplement U
    We claim that ∀ u ∈ U, ⟪u, a • v⟫ = 0
      Let u ∈ U
      By 6.6, ⟪u, a • v⟫ = star a ⋅ ⟪u, v⟫
        := inner_basic.2.2.2.2 a u v
      Hence ⟪u, a • v⟫ = 0, as desired
        := by rw [this, ‹v ∈ orthogonalComplement U› u ‹u ∈ U›]; ring
    Thus a • v ∈ orthogonalComplement U, as desired
      := this
  By 1.34, (orthogonalComplement U) is a subspace of V, as desired
    := (subspace_iff _).mpr ⟨‹0 ∈ orthogonalComplement U›,
      ‹∀ v ∈ orthogonalComplement U,
        ∀ w ∈ orthogonalComplement U,
        v + w ∈ orthogonalComplement U›, this⟩
Proof of (b)
  We claim that ∀ v : V, v ∈ orthogonalComplement {0}
    Let v ∈ V
    By 6.6, ⟪0, v⟫ = 0
      := inner_basic.2.1 v
    Let u ∈ ({0} : Set V)
    Then u = 0
      := ‹u ∈ ({0} : Set V)›
    Hence ⟪u, v⟫ = 0, as desired
      := by rw [this]; exact ‹⟪0, v⟫ = 0›
  Hence orthogonalComplement ({0} : Set V) = Set.univ, as desired
    := Arta.Almanac.Sets.eq_univ_of_forall this
Proof of (c)
  We claim that 0 ∈ orthogonalComplement V
    Let u ∈ V
    By 6.6, ⟪u, 0⟫ = 0, as desired
      := inner_basic.2.2.1 u
  We claim that ∀ v ∈ orthogonalComplement V, v = 0
    Let v ∈ orthogonalComplement V
    Then ⟪v, v⟫ = 0
      := ‹v ∈ orthogonalComplement V› v True.intro
    Hence v = 0, as desired
      := (InnerProductSpace.inner_product_laws.2.1 v).mp this
  Hence orthogonalComplement V = {0}, as desired
    := (Arta.Almanac.Sets.equal_singleton _ _).mpr
      ⟨‹0 ∈ orthogonalComplement V›, this⟩
Proof of (d)
  Let U : Set V
  Let u ∈ U ∩ orthogonalComplement U
  Then ⟪u, u⟫ = 0
    := ‹u ∈ U ∩ orthogonalComplement U›.2 u
      ‹u ∈ U ∩ orthogonalComplement U›.1
  Hence u = 0, as desired
    := (InnerProductSpace.inner_product_laws.2.1 u).mp this
Proof of (e)
  Let G, H : Set V
  Suppose G ⊆ H
  Let v ∈ orthogonalComplement H
  Let u ∈ G
  Then u ∈ H
    := ‹G ⊆ H› ‹u ∈ G›
  Hence ⟪u, v⟫ = 0, as desired
    := ‹v ∈ orthogonalComplement H› u this

@[junk_condition]
Theorem indexed_vector_norm_square_nonzero
  Let m ∈ ℕ and f : Fin m → V.
  Suppose ∀ k, f k ≠ 0.
  Let k ∈ Fin m.
  Then (‖f k‖ : F) ^ 2 ≠ 0.
Proof
  Because ∀ j, f j ≠ 0, f k ≠ 0
    := ‹∀ k, f k ≠ 0› k
  By this and 6.9, ‖f k‖ ≠ 0
    := by rw [Ne, (norm_basic (f k)).1]; exact this
  By real_cast_ne_zero, (‖f k‖ : F) ≠ 0
    := real_cast_ne_zero this
  By scalar_square_nonzero, (‖f k‖ : F) ^ 2 ≠ 0, as desired
    := scalar_square_nonzero this

Theorem orthonormalBasis_in
  Let U ⊆ V.
  Suppose U is finite-dimensional.
  Then ∃ m : ℕ, ∃ e : Fin m → V, IsOrthonormalBasis U e.
Proof
  By finite_basis, choose m ∈ ℕ such that ∃ b : Fin m → V, b is a basis of U
    := finite_basis ‹IsFiniteDimensional U›
  Choose b : Fin m → V such that b is a basis of U
    := ‹∃ b : Fin m → V, IsBasis b U›
  By 6.32, choose f : Fin m → V such that
      (∀ k, f k ≠ 0) ∧
      (∀ k, f k = b k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
        (⟪b k, f j⟫ / ‖f j‖ ^ 2) • f j) ∧
      (fun k ↦ ((‖f k‖ : F)⁻¹) • f k) is orthonormal ∧
      ∀ k : Fin m, span (upTo b k) =
        span (upTo (fun j ↦ ((‖f j‖ : F)⁻¹) • f j) k), and call this hgram
    := gram_schmidt ‹IsBasis b U›.1
  Define e = fun k ↦ ((‖f k‖ : F)⁻¹) • f k
  By hgram, e is orthonormal
    := hgram.2.2.1
  We claim that span b = span e
    We consider the cases of m
    Case zero
      We claim that ∀ k : Fin 0, b k = e k
        Let k ∈ Fin 0
        Then b k = e k, as desired
          := Fin.elim0 k
      Hence span b = span e, as desired
        := by rw [funext this]
    Case succ n
      We claim that ∀ k : Fin (n + 1), k ≤ Fin.last n
        Let k ∈ Fin (n + 1)
        Then k ≤ Fin.last n, as desired
          := Nat.le_of_lt_succ k.isLt
      We claim that upTo b (Fin.last n) = b
        We claim that ∀ k : Fin (n + 1), upTo b (Fin.last n) k = b k
          Let k ∈ Fin (n + 1)
          Then k ≤ Fin.last n
            := ‹∀ k : Fin (n + 1), k ≤ Fin.last n› k
          Then upTo b (Fin.last n) k = b k, as desired
            := ite_eq_left this
        Hence upTo b (Fin.last n) = b, as desired
          := funext this
      We claim that upTo e (Fin.last n) = e
        We claim that ∀ k : Fin (n + 1), upTo e (Fin.last n) k = e k
          Let k ∈ Fin (n + 1)
          Then k ≤ Fin.last n
            := ‹∀ k : Fin (n + 1), k ≤ Fin.last n› k
          Then upTo e (Fin.last n) k = e k, as desired
            := ite_eq_left this
        Hence upTo e (Fin.last n) = e, as desired
          := funext this
      By hgram, span (upTo b (Fin.last n)) = span (upTo e (Fin.last n))
        := hgram.2.2.2 (Fin.last n)
      Hence span b = span e, as desired
        := by rw [‹upTo b (Fin.last n) = b›, ‹upTo e (Fin.last n) = e›] at this; exact this
  Hence e spans U
    := this.symm.trans ‹IsBasis b U›.2
  By 6.25, e is linearly independent
    := orthonormal_linIndep ‹IsOrthonormal e›
  Thus ∃ m : ℕ, ∃ e : Fin m → V, IsOrthonormalBasis U e, as desired
    := ⟨m, e, ‹IsOrthonormal e›, this, ‹Spans e U›⟩

Theorem inner_sum_left
  Let m ∈ ℕ and v : Fin m → V and w ∈ V.
  Then ⟪∑ k, v k, w⟫ = ∑ k, ⟪v k, w⟫.
Proof
  Define f = fun x ↦ ⟪x, w⟫
  By 6.6, f 0 = 0
    := inner_basic.2.1 w
  We have ∀ x y : V, f (x + y) = f x + f y
    := fun x y ↦ InnerProductSpace.inner_product_laws.2.2.1 x y w
  By this and sum_map, ⟪∑ k, v k, w⟫ = ∑ k, ⟪v k, w⟫, as desired
    := sum_map Finset.univ v ‹f 0 = 0› this

Theorem inner_difference_left
  Let u, v, w ∈ V.
  Then ⟪u - v, w⟫ = ⟪u, w⟫ - ⟪v, w⟫.
Proof
  By 1.32, ⟪-v, w⟫ = ⟪(-1) • v, w⟫
    := by rw [neg_one_smul]
  Then ⟪(-1) • v, w⟫ = (-1) ⋅ ⟪v, w⟫
    := InnerProductSpace.inner_product_laws.2.2.2.1 (-1) v w
  Hence ⟪-v, w⟫ = -⟪v, w⟫
    := by rw [‹⟪-v, w⟫ = ⟪(-1) • v, w⟫›, this]; ring
  Then ⟪u - v, w⟫ = ⟪u, w⟫ + ⟪-v, w⟫
    := InnerProductSpace.inner_product_laws.2.2.1 u (-v) w
  Hence ⟪u - v, w⟫ = ⟪u, w⟫ - ⟪v, w⟫, as desired
    := by rw [this, ‹⟪-v, w⟫ = -⟪v, w⟫›]; ring

Theorem orthogonality_symmetric
  Let u, v ∈ V.
  Suppose ⟪u, v⟫ = 0.
  Then ⟪v, u⟫ = 0.
Proof
  Then ⟪v, u⟫ = star ⟪u, v⟫
    := InnerProductSpace.inner_product_laws.2.2.2.2 v u
  Hence ⟪v, u⟫ = 0, as desired using conjugate_zero
    := by rw [this, ‹⟪u, v⟫ = 0›, conjugate_zero]

Theorem orthonormal_coefficient
  Let m ∈ ℕ and e : Fin m → V.
  Suppose e is orthonormal.
  Let a : Fin m → F and k : Fin m.
  Then ⟪∑ j, a j • e j, e k⟫ = a k.
Proof
  We claim that ∀ j : Fin m, ⟪a j • e j, e k⟫ = if j = k then a k else 0
    Let j ∈ Fin m
    Then ⟪a j • e j, e k⟫ = a j ⋅ ⟪e j, e k⟫
      := InnerProductSpace.inner_product_laws.2.2.2.1 (a j) (e j) (e k)
    We consider the cases of j = k
    Case j = k
      Then ⟪a j • e j, e k⟫ = a k, as desired
        := by rw [‹⟪a j • e j, e k⟫ = a j ⋅ ⟪e j, e k⟫›,
          ‹IsOrthonormal e› j k, ite_eq_left this, this]; ring
    Case j ≠ k
      Then ⟪a j • e j, e k⟫ = 0, as desired
        := by rw [‹⟪a j • e j, e k⟫ = a j ⋅ ⟪e j, e k⟫›,
          ‹IsOrthonormal e› j k, ite_eq_right this]; ring
  By inner_sum_left, sum_equal and sum_single, ⟪∑ j, a j • e j, e k⟫ = a k, as desired
    := by rw [inner_sum_left (fun j ↦ a j • e j) (e k),
      sum_equal (S := Finset.univ) (fun j _ ↦ this j), sum_single k (a k)]

Theorem orthonormal_decomposition
  Let U ⊆ V and m ∈ ℕ and e : Fin m → V.
  Suppose IsOrthonormalBasis U e.
  Let v ∈ V.
  Then (∑ k, ⟪v, e k⟫ • e k) ∈ U ∧
    v - (∑ k, ⟪v, e k⟫ • e k) ∈ orthogonalComplement U.
Proof
  Define a = fun k ↦ ⟪v, e k⟫
  Define u = ∑ k, a k • e k
  Define w = v - u
  We have u ∈ span e
    := ⟨a, rfl⟩
  Hence u ∈ U
    := by rw [← ‹IsOrthonormalBasis U e›.2.2]; exact this
  We claim that ∀ k : Fin m, ⟪w, e k⟫ = 0
    Let k ∈ Fin m
    By inner_difference_left and orthonormal_coefficient, ⟪w, e k⟫ = ⟪v, e k⟫ - ⟪v, e k⟫
      := by rw [inner_difference_left,
        orthonormal_coefficient ‹IsOrthonormalBasis U e›.1]
    Hence ⟪w, e k⟫ = 0, as desired
      := by rw [this]; ring
  We claim that w ∈ orthogonalComplement U
    Let x ∈ U
    Then x ∈ span e
      := by rw [‹IsOrthonormalBasis U e›.2.2]; exact ‹x ∈ U›
    Choose c : Fin m → F such that x = ∑ k, c k • e k
      := this
    We claim that ∀ k : Fin m, ⟪c k • e k, w⟫ = 0
      Let k ∈ Fin m
      Then ⟪w, e k⟫ = 0
        := ‹∀ k : Fin m, ⟪w, e k⟫ = 0› k
      By orthogonality_symmetric, ⟪e k, w⟫ = 0
        := orthogonality_symmetric this
      Then ⟪c k • e k, w⟫ = c k ⋅ ⟪e k, w⟫
        := InnerProductSpace.inner_product_laws.2.2.2.1 (c k) (e k) w
      Hence ⟪c k • e k, w⟫ = 0, as desired
        := by rw [this, ‹⟪e k, w⟫ = 0›]; ring
    By inner_sum_left, sum_equal and sum_zero, ⟪x, w⟫ = 0, as desired
      := by rw [‹x = ∑ k, c k • e k›, inner_sum_left,
        sum_equal (S := Finset.univ) (fun k _ ↦ this k), sum_zero]
  Thus (∑ k, ⟪v, e k⟫ • e k) ∈ U ∧
      v - (∑ k, ⟪v, e k⟫ • e k) ∈ orthogonalComplement U, as desired
    := ⟨‹u ∈ U›, this⟩

Theorem 6.49 orthogonal_direct_sum (direct sum of a subspace and its orthogonal complement)
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is finite-dimensional.
  Then V = sum_space ![U, orthogonalComplement U] ∧
    ![U, orthogonalComplement U] is a direct sum.
Proof
  By orthonormalBasis_in, choose m ∈ ℕ such that
      ∃ e : Fin m → V, IsOrthonormalBasis U e
    := orthonormalBasis_in ‹IsFiniteDimensional U›
  Choose e : Fin m → V such that IsOrthonormalBasis U e
    := ‹∃ e : Fin m → V, IsOrthonormalBasis U e›
  We claim that ∀ v : V, v ∈ sum_space ![U, orthogonalComplement U]
    Let v ∈ V
    Define u = ∑ k, ⟪v, e k⟫ • e k
    Define w = v - u
    We have v = u + w
      := by inspection
    By orthonormal_decomposition, u ∈ U ∧ w ∈ orthogonalComplement U
      := orthonormal_decomposition ‹IsOrthonormalBasis U e› v
    Then ∀ k : Fin 2, (![u, w] : Fin 2 → V) k ∈ ![U, orthogonalComplement U] k
      := (forall_two _).mpr this
    Hence v ∈ sum_space ![U, orthogonalComplement U], as desired using sum_two
      := ⟨![u, w], this, by rw [sum_two ![u, w]]; exact ‹v = u + w›⟩
  Hence V = sum_space ![U, orthogonalComplement U]
    := (eq_univ_of_forall this).symm
  By 6.48, (orthogonalComplement U) is a subspace of V
    := orthogonalComplement_properties.1 U
  By 1.34, 0 ∈ orthogonalComplement U
    := ((subspace_iff _).mp this).1
  By 1.34, 0 ∈ U
    := ((subspace_iff U).mp ‹Subspace U›).1
  Then 0 ∈ U ∩ orthogonalComplement U
    := ⟨this, ‹0 ∈ orthogonalComplement U›⟩
  By 6.48, U ∩ orthogonalComplement U = {0}
    := (equal_singleton _ _).mpr ⟨this,
      fun v hv ↦ orthogonalComplement_properties.2.2.2.1 U hv⟩
  By 1.46, ![U, orthogonalComplement U] is a direct sum
    := (direct_sum_two_iff ‹Subspace U›
      ‹Subspace (orthogonalComplement U)›).mpr this
  Thus V = sum_space ![U, orthogonalComplement U] ∧
      ![U, orthogonalComplement U] is a direct sum, as desired
    := ⟨‹V = sum_space ![U, orthogonalComplement U]›, this⟩

Theorem orthogonal_sum_decomposition
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is finite-dimensional.
  Let v ∈ V.
  Then ∃ u ∈ U, ∃ w ∈ orthogonalComplement U, v = u + w.
Proof
  By 6.49, v ∈ sum_space ![U, orthogonalComplement U]
    := by rw [← (orthogonal_direct_sum ‹Subspace U› ‹IsFiniteDimensional U›).1]; exact True.intro
  Choose z : Fin 2 → V such that
      (∀ k, z k ∈ ![U, orthogonalComplement U] k) ∧ v = ∑ k, z k
    := this
  Then v = z 0 + z 1 using sum_two
    := by rw [← sum_two z]; exact ‹(∀ k, z k ∈ ![U, orthogonalComplement U] k) ∧ v = ∑ k, z k›.2
  Thus ∃ u ∈ U, ∃ w ∈ orthogonalComplement U, v = u + w, as desired
    := ⟨z 0, ‹(∀ k, z k ∈ ![U, orthogonalComplement U] k) ∧ v = ∑ k, z k›.1 0,
      z 1, ‹(∀ k, z k ∈ ![U, orthogonalComplement U] k) ∧ v = ∑ k, z k›.1 1, this⟩

Theorem 6.51 dim_orthogonalComplement (dimension of orthogonal complement)
  Suppose V is finite-dimensional.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Then dim (orthogonalComplement U) =
    (dim V : ℤ) - dim U.
Proof
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
  By 6.49, V = sum_space ![U, orthogonalComplement U] ∧
      ![U, orthogonalComplement U] is a direct sum
    := orthogonal_direct_sum ‹Subspace U› this
  By 6.48, U is a subspace of V ∧ (orthogonalComplement U) is a subspace of V
    := ⟨‹Subspace U›, orthogonalComplement_properties.1 U⟩
  Then ∀ k : Fin 2, (![U, orthogonalComplement U] k) is a subspace of V
    := (forall_two _).mpr this
  By 3.94, dim (sum_space ![U, orthogonalComplement U]) =
      ∑ k : Fin 2, dim (![U, orthogonalComplement U] k)
    := (direct_sum_iff_dim ‹IsFiniteDimensional V› this).mp
      ‹V = sum_space ![U, orthogonalComplement U] ∧
        direct_sum ![U, orthogonalComplement U]›.2
  Hence dim V = dim U + dim (orthogonalComplement U)
    := by rw [← ‹V = sum_space ![U, orthogonalComplement U] ∧
      direct_sum ![U, orthogonalComplement U]›.1, sum_two] at this; exact this
  Thus dim (orthogonalComplement U) =
      (dim V : ℤ) - dim U, as desired
    := by omega

Theorem 6.52 orthogonalComplement_twice (orthogonal complement of the orthogonal complement)
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is finite-dimensional.
  Then U = orthogonalComplement (orthogonalComplement U).
Proof
  We claim that U ⊆ orthogonalComplement (orthogonalComplement U)
    Let u ∈ U
    Let w ∈ orthogonalComplement U
    Then ⟪u, w⟫ = 0
      := ‹w ∈ orthogonalComplement U› u ‹u ∈ U›
    By orthogonality_symmetric, ⟪w, u⟫ = 0, as desired
      := orthogonality_symmetric this
  We claim that orthogonalComplement (orthogonalComplement U) ⊆ U
    Let v ∈ orthogonalComplement (orthogonalComplement U)
    By orthogonal_sum_decomposition, choose u ∈ U such that
        ∃ w ∈ orthogonalComplement U, v = u + w
      := orthogonal_sum_decomposition ‹Subspace U› ‹IsFiniteDimensional U› v
    Then u ∈ U
      := ‹u ∈ U ∧ ∃ w ∈ orthogonalComplement U, v = u + w›.1
    Choose w ∈ orthogonalComplement U such that v = u + w
      := ‹u ∈ U ∧ ∃ w ∈ orthogonalComplement U, v = u + w›.2
    Then w ∈ orthogonalComplement U
      := ‹w ∈ orthogonalComplement U ∧ v = u + w›.1
    Then v = u + w
      := ‹w ∈ orthogonalComplement U ∧ v = u + w›.2
    Then v - u = w
      := by rw [‹v = u + w›]; inspection
    Hence v - u ∈ orthogonalComplement U
      := by rw [this]; exact ‹w ∈ orthogonalComplement U›
    We have u ∈ orthogonalComplement (orthogonalComplement U)
      := ‹U ⊆ orthogonalComplement (orthogonalComplement U)› ‹u ∈ U›
    By 6.48, (orthogonalComplement (orthogonalComplement U)) is a subspace of V
      := orthogonalComplement_properties.1 (orthogonalComplement U)
    By this and subspace_sub,
        v - u ∈ orthogonalComplement (orthogonalComplement U)
      := subspace_sub this
        ‹v ∈ orthogonalComplement (orthogonalComplement U)›
        ‹u ∈ orthogonalComplement (orthogonalComplement U)›
    By 6.48, v - u = 0
      := orthogonalComplement_properties.2.2.2.1 (orthogonalComplement U)
        ⟨‹v - u ∈ orthogonalComplement U›, this⟩
    Hence v = u using sub_eq_zero
      := (sub_eq_zero v u).mp this
    Thus v ∈ U, as desired
      := by rw [this]; exact ‹u ∈ U›
  Hence U = orthogonalComplement (orthogonalComplement U), as desired
    := Arta.Almanac.Sets.subset_antisymm ‹U ⊆ orthogonalComplement (orthogonalComplement U)› this

Theorem 6.54 orthogonalComplement_eq_zero_iff (orthogonal complement is zero iff subspace is the whole space)
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is finite-dimensional.
  Then orthogonalComplement U = {0} ↔ U = Set.univ.
Proof
  First suppose orthogonalComplement U = {0}
    By 6.52, U = orthogonalComplement (orthogonalComplement U)
      := orthogonalComplement_twice ‹Subspace U› ‹IsFiniteDimensional U›
    Hence U = Set.univ, as desired using 6.48
      := by rw [this, ‹orthogonalComplement U = {0}›,
        orthogonalComplement_properties.2.1]
  Conversely, suppose U = Set.univ
    By 6.48, orthogonalComplement U = {0}, as desired
      := by rw [this]; exact orthogonalComplement_properties.2.2.1

Theorem projection_component_unique
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Let v, u, y ∈ V.
  Suppose u ∈ U and v - u ∈ orthogonalComplement U.
  Suppose y ∈ U and v - y ∈ orthogonalComplement U.
  Then u = y.
Proof
  By subspace_sub, u - y ∈ U
    := subspace_sub ‹Subspace U› ‹u ∈ U› ‹y ∈ U›
  By 6.48, (orthogonalComplement U) is a subspace of V
    := orthogonalComplement_properties.1 U
  By this and subspace_sub,
      (v - y) - (v - u) ∈ orthogonalComplement U
    := subspace_sub this
      ‹v - y ∈ orthogonalComplement U› ‹v - u ∈ orthogonalComplement U›
  We have (v - y) - (v - u) = u - y
    := by inspection
  Hence u - y ∈ orthogonalComplement U
    := by rw [← this]; exact ‹(v - y) - (v - u) ∈ orthogonalComplement U›
  By 6.48, u - y = 0
    := orthogonalComplement_properties.2.2.2.1 U ⟨‹u - y ∈ U›, this⟩
  Hence u = y, as desired using sub_eq_zero
    := (sub_eq_zero u y).mp this

Theorem scalar_multiply_difference
  Let a ∈ F and u, v ∈ V.
  Then a • (u - v) = a • u - a • v.
Proof
  By 1.32, a • (-v) = a • ((-1) • v)
    := by rw [neg_one_smul]
  Then a • ((-1) • v) = (a ⋅ (-1)) • v
    := (VectorSpace.scalar_associativity a (-1) v).symm
  We have a ⋅ (-1) = (-1) ⋅ a
    := by ring
  Then ((-1) ⋅ a) • v = (-1) • (a • v)
    := VectorSpace.scalar_associativity (-1) a v
  Hence a • (-v) = (-1) • (a • v)
    := by rw [‹a • (-v) = a • ((-1) • v)›,
      ‹a • ((-1) • v) = (a ⋅ (-1)) • v›,
      ‹a ⋅ (-1) = (-1) ⋅ a›, this]
  By 1.32, a • (-v) = -(a • v)
    := by rw [this, neg_one_smul]
  Then a • (u - v) = a • u + a • (-v)
    := VectorSpace.distributivity_over_vectors a u (-v)
  Hence a • (u - v) = a • u - a • v, as desired
    := by rw [this, ‹a • (-v) = -(a • v)›]; inspection

Definition 6.55 orthogonalProjection (orthogonal projection)
  Let U ⊆ V.
  Define orthogonalProjection U to be the unique P ∈ LinearMap V V such that
    ((U is a subspace of V ∧ U is finite-dimensional) →
      ∀ v : V, P v ∈ U ∧ v - P v ∈ orthogonalComplement U) ∧
    (¬ (U is a subspace of V ∧ U is finite-dimensional) → P = 0).
Proof of existence and uniqueness
  We consider the cases of U is a subspace of V ∧ U is finite-dimensional
  Case U is a subspace of V ∧ U is finite-dimensional
    We have U is a subspace of V
      := ‹Subspace U ∧ IsFiniteDimensional U›.1
    We have U is finite-dimensional
      := ‹Subspace U ∧ IsFiniteDimensional U›.2
    We claim that ∀ v : V, ∃ u : V, u ∈ U ∧ v - u ∈ orthogonalComplement U
      Let v ∈ V
      By orthogonal_sum_decomposition, choose u ∈ U such that
          ∃ w ∈ orthogonalComplement U, v = u + w
        := orthogonal_sum_decomposition ‹Subspace U› ‹IsFiniteDimensional U› v
      Then u ∈ U
        := ‹u ∈ U ∧ ∃ w ∈ orthogonalComplement U, v = u + w›.1
      Choose w ∈ orthogonalComplement U such that v = u + w
        := ‹u ∈ U ∧ ∃ w ∈ orthogonalComplement U, v = u + w›.2
      Then w ∈ orthogonalComplement U
        := ‹w ∈ orthogonalComplement U ∧ v = u + w›.1
      Then v = u + w
        := ‹w ∈ orthogonalComplement U ∧ v = u + w›.2
      Then v - u = w
        := by rw [‹v = u + w›]; inspection
      Hence v - u ∈ orthogonalComplement U
        := by rw [this]; exact ‹w ∈ orthogonalComplement U›
      Thus ∃ u : V, u ∈ U ∧ v - u ∈ orthogonalComplement U, as desired
        := ⟨u, ‹u ∈ U›, this⟩
    Choose p : V → V such that ∀ v : V, p v ∈ U ∧ v - p v ∈ orthogonalComplement U,
        and call this hp
      := Classical.axiomOfChoice this
    By 6.48, (orthogonalComplement U) is a subspace of V
      := orthogonalComplement_properties.1 U
    We claim that ∀ v₁ v₂ : V, p (v₁ + v₂) = p v₁ + p v₂
      Let v₁, v₂ ∈ V
      By hp, p v₁ ∈ U ∧ v₁ - p v₁ ∈ orthogonalComplement U
        := hp v₁
      By hp, p v₂ ∈ U ∧ v₂ - p v₂ ∈ orthogonalComplement U
        := hp v₂
      By 1.34, for all u ∈ U and w ∈ U, u + w ∈ U
        := ((subspace_iff U).mp ‹Subspace U›).2.1
      Hence p v₁ + p v₂ ∈ U
        := this _ ‹p v₁ ∈ U ∧ v₁ - p v₁ ∈ orthogonalComplement U›.1
          _ ‹p v₂ ∈ U ∧ v₂ - p v₂ ∈ orthogonalComplement U›.1
      By 1.34, for all u ∈ orthogonalComplement U and
          w ∈ orthogonalComplement U, u + w ∈ orthogonalComplement U
        := ((subspace_iff _).mp ‹Subspace (orthogonalComplement U)›).2.1
      Hence (v₁ - p v₁) + (v₂ - p v₂) ∈ orthogonalComplement U
        := this _ ‹p v₁ ∈ U ∧ v₁ - p v₁ ∈ orthogonalComplement U›.2
          _ ‹p v₂ ∈ U ∧ v₂ - p v₂ ∈ orthogonalComplement U›.2
      We have (v₁ + v₂) - (p v₁ + p v₂) = (v₁ - p v₁) + (v₂ - p v₂)
        := by inspection
      Hence (v₁ + v₂) - (p v₁ + p v₂) ∈ orthogonalComplement U
        := by rw [this]; exact ‹(v₁ - p v₁) + (v₂ - p v₂) ∈ orthogonalComplement U›
      By hp, p (v₁ + v₂) ∈ U ∧ (v₁ + v₂) - p (v₁ + v₂) ∈ orthogonalComplement U
        := hp (v₁ + v₂)
      By projection_component_unique, p (v₁ + v₂) = p v₁ + p v₂, as desired
        := projection_component_unique ‹Subspace U› this.1 this.2
          ‹p v₁ + p v₂ ∈ U› ‹(v₁ + v₂) - (p v₁ + p v₂) ∈ orthogonalComplement U›
    We claim that ∀ a : F, ∀ v : V, p (a • v) = a • p v
      Let a ∈ F
      Let v ∈ V
      By hp, p v ∈ U ∧ v - p v ∈ orthogonalComplement U
        := hp v
      By 1.34, for all b ∈ F and u ∈ U, b • u ∈ U
        := ((subspace_iff U).mp ‹Subspace U›).2.2
      Hence a • p v ∈ U
        := this a (p v) ‹p v ∈ U ∧ v - p v ∈ orthogonalComplement U›.1
      By 1.34, for all b ∈ F and u ∈ orthogonalComplement U,
          b • u ∈ orthogonalComplement U
        := ((subspace_iff _).mp ‹Subspace (orthogonalComplement U)›).2.2
      Hence a • (v - p v) ∈ orthogonalComplement U
        := this a (v - p v) ‹p v ∈ U ∧ v - p v ∈ orthogonalComplement U›.2
      By scalar_multiply_difference, (a • v) - (a • p v) = a • (v - p v)
        := (scalar_multiply_difference a v (p v)).symm
      Hence (a • v) - (a • p v) ∈ orthogonalComplement U
        := by rw [this]; exact ‹a • (v - p v) ∈ orthogonalComplement U›
      By hp, p (a • v) ∈ U ∧ (a • v) - p (a • v) ∈ orthogonalComplement U
        := hp (a • v)
      By projection_component_unique, p (a • v) = a • p v, as desired
        := projection_component_unique ‹Subspace U› this.1 this.2
          ‹a • p v ∈ U› ‹(a • v) - (a • p v) ∈ orthogonalComplement U›
    Choose P ∈ LinearMap V V such that ∀ v : V, P v = p v
      := ⟨⟨p, ‹∀ v₁ v₂ : V, p (v₁ + v₂) = p v₁ + p v₂›, this⟩, fun _ ↦ rfl⟩
    We claim that ∀ v : V, P v ∈ U ∧ v - P v ∈ orthogonalComplement U
      Let v ∈ V
      By hp, P v ∈ U ∧ v - P v ∈ orthogonalComplement U, as desired
        := by rw [‹∀ v : V, P v = p v› v]; exact hp v
    We have (U is a subspace of V ∧ U is finite-dimensional) →
        ∀ v : V, P v ∈ U ∧ v - P v ∈ orthogonalComplement U
      := fun _ ↦ this
    We claim that ¬ (U is a subspace of V ∧ U is finite-dimensional) → P = 0
      Suppose ¬ (U is a subspace of V ∧ U is finite-dimensional)
      Then U is a subspace of V ∧ U is finite-dimensional, a contradiction
        := ‹Subspace U ∧ IsFiniteDimensional U›
    Take P
    Then ((U is a subspace of V ∧ U is finite-dimensional) →
        ∀ v : V, P v ∈ U ∧ v - P v ∈ orthogonalComplement U) ∧
        (¬ (U is a subspace of V ∧ U is finite-dimensional) → P = 0), as desired
      := ⟨‹(Subspace U ∧ IsFiniteDimensional U) →
        ∀ v : V, P v ∈ U ∧ v - P v ∈ orthogonalComplement U›, this⟩
    Let Q ∈ LinearMap V V
      Suppose ((U is a subspace of V ∧ U is finite-dimensional) →
          ∀ v : V, Q v ∈ U ∧ v - Q v ∈ orthogonalComplement U) ∧
          (¬ (U is a subspace of V ∧ U is finite-dimensional) → Q = 0), and call this hQ
      We claim that ∀ v : V, Q v = P v
        Let v ∈ V
        Then P v ∈ U ∧ v - P v ∈ orthogonalComplement U
          := ‹∀ v : V, P v ∈ U ∧ v - P v ∈ orthogonalComplement U› v
        By hQ, Q v ∈ U ∧ v - Q v ∈ orthogonalComplement U
          := hQ.1 ‹Subspace U ∧ IsFiniteDimensional U› v
        By projection_component_unique, Q v = P v, as desired
          := projection_component_unique ‹Subspace U› this.1 this.2
            ‹P v ∈ U ∧ v - P v ∈ orthogonalComplement U›.1
            ‹P v ∈ U ∧ v - P v ∈ orthogonalComplement U›.2
      Hence Q.toFun = P.toFun
        := funext this
      Hence Q = P, as desired
        := (LinearMap.mk.injEq Q.toFun Q.additivity Q.homogeneity
          P.toFun P.additivity P.homogeneity).mpr this
  Case ¬ (U is a subspace of V ∧ U is finite-dimensional)
    We claim that (U is a subspace of V ∧ U is finite-dimensional) →
        ∀ v : V, (0 : LinearMap V V) v ∈ U ∧
          v - (0 : LinearMap V V) v ∈ orthogonalComplement U
      Suppose U is a subspace of V ∧ U is finite-dimensional
      Then U is a subspace of V ∧ U is finite-dimensional, a contradiction
        := this
    Take 0
    Then ((U is a subspace of V ∧ U is finite-dimensional) →
        ∀ v : V, (0 : LinearMap V V) v ∈ U ∧
          v - (0 : LinearMap V V) v ∈ orthogonalComplement U) ∧
        (¬ (U is a subspace of V ∧ U is finite-dimensional) →
          (0 : LinearMap V V) = 0), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let Q ∈ LinearMap V V
      Suppose ((U is a subspace of V ∧ U is finite-dimensional) →
          ∀ v : V, Q v ∈ U ∧ v - Q v ∈ orthogonalComplement U) ∧
          (¬ (U is a subspace of V ∧ U is finite-dimensional) → Q = 0)
      Hence Q = 0, as desired
        := this.2 ‹¬ (Subspace U ∧ IsFiniteDimensional U)›

Theorem projection_specification
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is finite-dimensional.
  Let v ∈ V.
  Then orthogonalProjection U v ∈ U ∧
    v - orthogonalProjection U v ∈ orthogonalComplement U.
Proof
  By 6.55, orthogonalProjection U v ∈ U ∧
      v - orthogonalProjection U v ∈ orthogonalComplement U, as desired
    := (orthogonalProjection_spec U).1 ⟨‹Subspace U›, ‹IsFiniteDimensional U›⟩ v

Theorem projection_value
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is finite-dimensional.
  Let v, u ∈ V.
  Suppose u ∈ U.
  Suppose v - u ∈ orthogonalComplement U.
  Then orthogonalProjection U v = u.
Proof
  By projection_specification, orthogonalProjection U v ∈ U ∧
      v - orthogonalProjection U v ∈ orthogonalComplement U
    := projection_specification ‹Subspace U› ‹IsFiniteDimensional U› v
  By projection_component_unique, orthogonalProjection U v = u, as desired
    := projection_component_unique ‹Subspace U› this.1 this.2 ‹u ∈ U›
      ‹v - u ∈ orthogonalComplement U›

Theorem vector_norm_nonnegative
  Let v ∈ V.
  Then 0 ≤ ‖v‖.
Proof
  Then im ⟪v, v⟫ = 0 ∧ 0 ≤ re ⟪v, v⟫
    := InnerProductSpace.inner_product_laws.1 v
  By square_root_nonnegative, 0 ≤ ‖v‖, as desired
    := square_root_nonnegative this.2

Theorem 6.57 orthogonalProjection_properties (properties of orthogonal projection)
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is finite-dimensional.
  Then the following hold:
    (a) (∀ u v : V, orthogonalProjection U (u + v) =
      orthogonalProjection U u + orthogonalProjection U v) ∧
      ∀ a : F, ∀ v : V, orthogonalProjection U (a • v) = a • orthogonalProjection U v;
    (b) ∀ u ∈ U, orthogonalProjection U u = u;
    (c) ∀ w ∈ orthogonalComplement U, orthogonalProjection U w = 0;
    (d) range (orthogonalProjection U) = U;
    (e) null (orthogonalProjection U) = orthogonalComplement U;
    (f) ∀ v : V, v - orthogonalProjection U v ∈ orthogonalComplement U;
    (g) (orthogonalProjection U) ^ 2 = orthogonalProjection U;
    (h) ∀ v : V, ‖orthogonalProjection U v‖ ≤ ‖v‖;
    (i) ∀ m : ℕ, ∀ e : Fin m → V, IsOrthonormalBasis U e →
      ∀ v : V, orthogonalProjection U v = ∑ k, ⟪v, e k⟫ • e k.
Proof of (a)
  We have ∀ u v : V, orthogonalProjection U (u + v) =
      orthogonalProjection U u + orthogonalProjection U v
    := (orthogonalProjection U).additivity
  We have ∀ a : F, ∀ v : V, orthogonalProjection U (a • v) =
      a • orthogonalProjection U v
    := (orthogonalProjection U).homogeneity
  Then (∀ u v : V, orthogonalProjection U (u + v) =
      orthogonalProjection U u + orthogonalProjection U v) ∧
      ∀ a : F, ∀ v : V, orthogonalProjection U (a • v) =
        a • orthogonalProjection U v, as desired
    := ⟨‹∀ u v : V, orthogonalProjection U (u + v) =
      orthogonalProjection U u + orthogonalProjection U v›, this⟩
Proof of (b)
  Let u ∈ U
  By 6.48, (orthogonalComplement U) is a subspace of V
    := orthogonalComplement_properties.1 U
  By 1.34, 0 ∈ orthogonalComplement U
    := ((subspace_iff _).mp this).1
  Then u - u ∈ orthogonalComplement U
    := by rw [(sub_eq_zero u u).mpr rfl]; exact this
  By projection_value, orthogonalProjection U u = u, as desired
    := projection_value ‹Subspace U› ‹IsFiniteDimensional U› ‹u ∈ U› this
Proof of (c)
  Let w ∈ orthogonalComplement U
  By 1.34, 0 ∈ U
    := ((subspace_iff U).mp ‹Subspace U›).1
  We have w - 0 = w
    := by inspection
  Hence w - 0 ∈ orthogonalComplement U
    := by rw [this]; exact ‹w ∈ orthogonalComplement U›
  By projection_value, orthogonalProjection U w = 0, as desired
    := projection_value ‹Subspace U› ‹IsFiniteDimensional U› ‹0 ∈ U› this
Proof of (d)
  We claim that range (orthogonalProjection U) ⊆ U
    Let u ∈ range (orthogonalProjection U)
    Choose v ∈ V such that orthogonalProjection U v = u
      := ‹u ∈ range (orthogonalProjection U)›
    By projection_specification, orthogonalProjection U v ∈ U
      := (projection_specification ‹Subspace U› ‹IsFiniteDimensional U› v).1
    Hence u ∈ U, as desired
      := by rw [← ‹orthogonalProjection U v = u›]; exact this
  We claim that U ⊆ range (orthogonalProjection U)
    Let u ∈ U
    By (b), orthogonalProjection U u = u
      := ‹∀ u ∈ U, orthogonalProjection U u = u› u ‹u ∈ U›
    Hence u ∈ range (orthogonalProjection U), as desired
      := ⟨u, this⟩
  Hence range (orthogonalProjection U) = U, as desired
    := Arta.Almanac.Sets.subset_antisymm ‹range (orthogonalProjection U) ⊆ U› this
Proof of (e)
  We claim that orthogonalComplement U ⊆ null (orthogonalProjection U)
    Let w ∈ orthogonalComplement U
    By (c), orthogonalProjection U w = 0, as desired
      := ‹∀ w ∈ orthogonalComplement U, orthogonalProjection U w = 0› w
        ‹w ∈ orthogonalComplement U›
  We claim that null (orthogonalProjection U) ⊆ orthogonalComplement U
    Let v ∈ null (orthogonalProjection U)
    Then orthogonalProjection U v = 0
      := ‹v ∈ null (orthogonalProjection U)›
    By projection_specification, v - 0 ∈ orthogonalComplement U
      := by rw [← this]; exact (projection_specification ‹Subspace U› ‹IsFiniteDimensional U› v).2
    We have v - 0 = v
      := by inspection
    Hence v ∈ orthogonalComplement U, as desired
      := by rw [← this]; exact ‹v - 0 ∈ orthogonalComplement U›
  Hence null (orthogonalProjection U) = orthogonalComplement U, as desired
    := Arta.Almanac.Sets.subset_antisymm this
      ‹orthogonalComplement U ⊆ null (orthogonalProjection U)›
Proof of (f)
  Let v ∈ V
  By projection_specification,
      v - orthogonalProjection U v ∈ orthogonalComplement U, as desired
    := (projection_specification ‹Subspace U› ‹IsFiniteDimensional U› v).2
Proof of (g)
  Define P = orthogonalProjection U
  We claim that ∀ v : V, (P ^ 2) v = P v
    Let v ∈ V
    By projection_specification, P v ∈ U
      := (projection_specification ‹Subspace U› ‹IsFiniteDimensional U› v).1
    By (b), P (P v) = P v
      := ‹∀ u ∈ U, orthogonalProjection U u = u› (P v) this
    Then (P ^ 2) v = P v, as desired
      := this
  By linear_map_ext, P ^ 2 = P, as desired
    := linear_map_ext this
Proof of (h)
  Let v ∈ V
  Define u = orthogonalProjection U v
  Define w = v - u
  By projection_specification, u ∈ U ∧ w ∈ orthogonalComplement U
    := projection_specification ‹Subspace U› ‹IsFiniteDimensional U› v
  Hence ⟪u, w⟫ = 0
    := this.2 u this.1
  By 6.12, ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2
    := pythagoras this
  We have u + w = v
    := by inspection
  Hence ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2
    := by rw [← this]; exact ‹‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2›
  Thus ‖u‖ ≤ ‖v‖, as desired using vector_norm_nonnegative
    := by nlinarith [vector_norm_nonnegative u, vector_norm_nonnegative v]
Proof of (i)
  Let m ∈ ℕ
  Let e : Fin m → V
  Suppose IsOrthonormalBasis U e
  Let v ∈ V
  By orthonormal_decomposition, (∑ k, ⟪v, e k⟫ • e k) ∈ U ∧
      v - (∑ k, ⟪v, e k⟫ • e k) ∈ orthogonalComplement U
    := orthonormal_decomposition ‹IsOrthonormalBasis U e› v
  By projection_value, orthogonalProjection U v = ∑ k, ⟪v, e k⟫ • e k, as desired
    := projection_value ‹Subspace U› ‹IsFiniteDimensional U› this.1 this.2

Theorem inner_second_extensionality
  Let v, w ∈ V.
  Suppose ∀ u : V, ⟪u, v⟫ = ⟪u, w⟫.
  Then v = w.
Proof
  Then ⟪v - w, v⟫ = ⟪v - w, w⟫
    := ‹∀ u : V, ⟪u, v⟫ = ⟪u, w⟫› (v - w)
  Then ⟪v, v - w⟫ = star ⟪v - w, v⟫
    := InnerProductSpace.inner_product_laws.2.2.2.2 v (v - w)
  Then ⟪w, v - w⟫ = star ⟪v - w, w⟫
    := InnerProductSpace.inner_product_laws.2.2.2.2 w (v - w)
  Hence ⟪v, v - w⟫ = ⟪w, v - w⟫
    := by rw [‹⟪v, v - w⟫ = star ⟪v - w, v⟫›, this,
      ‹⟪v - w, v⟫ = ⟪v - w, w⟫›]
  By inner_difference_left, ⟪v - w, v - w⟫ = 0
    := by rw [inner_difference_left, this]; ring
  Then v - w = 0
    := (InnerProductSpace.inner_product_laws.2.1 (v - w)).mp this
  By sub_eq_zero, v = w, as desired
    := (sub_eq_zero v w).mp this

Theorem inner_self_norm_square
  Let v ∈ V.
  Then ⟪v, v⟫ = ‖v‖ ^ 2.
Proof
  Then im ⟪v, v⟫ = 0 ∧ 0 ≤ re ⟪v, v⟫
    := InnerProductSpace.inner_product_laws.1 v
  By square_root_squared, ‖v‖ ^ 2 = re ⟪v, v⟫
    := square_root_squared this.2
  By cast_real_part, re ⟪v, v⟫ = ⟪v, v⟫
    := cast_real_part ‹RCLike.im ⟪v, v⟫ = 0 ∧ 0 ≤ RCLike.re ⟪v, v⟫›.1
  Hence ⟪v, v⟫ = ‖v‖ ^ 2, as desired using real_cast_power
    := by rw [← this, ← ‹‖v‖ ^ 2 = RCLike.re ⟪v, v⟫›, real_cast_power]

Theorem inner_map_difference
  Let X be a vector space over F.
  Let T be a linear map from V to X.
  Let u, v ∈ V.
  Then T (u - v) = T u - T v.
Proof
  By 1.32, T (-v) = T ((-1) • v)
    := by rw [neg_one_smul]
  Then T ((-1) • v) = (-1) • T v
    := T.homogeneity (-1) v
  Hence T (-v) = -T v using 1.32
    := by rw [‹T (-v) = T ((-1) • v)›, this, neg_one_smul]
  Then T (u - v) = T u + T (-v)
    := T.additivity u (-v)
  Hence T (u - v) = T u - T v, as desired
    := by rw [this, ‹T (-v) = -T v›]; inspection

Theorem functional_difference
  Let φ be a linear map from V to F.
  Let u, v ∈ V.
  Then φ (u - v) = φ u - φ v.
Proof
  By 1.32, φ (-v) = φ ((-1) • v)
    := by rw [neg_one_smul]
  Then φ ((-1) • v) = (-1) ⋅ φ v
    := φ.homogeneity (-1) v
  Hence φ (-v) = -φ v
    := by rw [‹φ (-v) = φ ((-1) • v)›, this]; ring
  Then φ (u - v) = φ u + φ (-v)
    := φ.additivity u (-v)
  Hence φ (u - v) = φ u - φ v, as desired
    := by rw [this, ‹φ (-v) = -φ v›]; ring

Theorem inner_maps_equal
  Let X be a vector space over F.
  Let S and T be linear maps from V to X.
  Suppose ∀ v : V, S v = T v.
  Then S = T.
Proof
  We have S.toFun = T.toFun
    := funext ‹∀ v : V, S v = T v›
  Then S = T, as desired
    := (LinearMap.mk.injEq S.toFun S.additivity S.homogeneity
      T.toFun T.additivity T.homogeneity).mpr this

Definition rieszFunctional (6.58 inner product linear functional)
  Let v ∈ V.
  Define rieszFunctional v to be the unique φ ∈ LinearMap V F such that
    ∀ u : V, φ u = ⟪u, v⟫.
Proof of existence and uniqueness
  By 6.6, choose φ ∈ LinearMap V F such that ∀ u : V, φ u = ⟪u, v⟫
    := inner_basic.1 v
  Take φ
  Then ∀ u : V, φ u = ⟪u, v⟫, as desired
    := ‹∀ u : V, φ u = ⟪u, v⟫›
  Let ψ ∈ LinearMap V F
    Suppose ∀ u : V, ψ u = ⟪u, v⟫
    We claim that ∀ u : V, ψ u = φ u
      Let u ∈ V
      Then ψ u = φ u, as desired
        := by rw [‹∀ u : V, ψ u = ⟪u, v⟫› u, ‹∀ u : V, φ u = ⟪u, v⟫› u]
    Hence ψ.toFun = φ.toFun
      := funext this
    Hence ψ = φ, as desired
      := (LinearMap.mk.injEq ψ.toFun ψ.additivity ψ.homogeneity
        φ.toFun φ.additivity φ.homogeneity).mpr this

section
open Corpus.Axler hiding Injective Surjective
open Arta.Almanac.Functions
Theorem 6.58 riesz_bijection (Riesz representation theorem, revisited)
  Suppose V is finite-dimensional.
  Then (rieszFunctional (V := V)) is a bijection.
Proof
  We claim that ((rieszFunctional (V := V)) is injective)
    Let v, w ∈ V
    Suppose rieszFunctional v = rieszFunctional w
    We claim that ∀ u : V, ⟪u, v⟫ = ⟪u, w⟫
      Let u ∈ V
      By rieszFunctional, ⟪u, v⟫ = ⟪u, w⟫, as desired
        := by rw [← rieszFunctional_spec v u, ‹rieszFunctional v = rieszFunctional w›,
          rieszFunctional_spec w u]
    By inner_second_extensionality, v = w, as desired
      := inner_second_extensionality this
  We claim that ((rieszFunctional (V := V)) is surjective)
    Let φ ∈ LinearMap V F
    We consider the cases of φ = 0
    Case φ = 0
      We claim that ∀ u : V, rieszFunctional 0 u = φ u
        Let u ∈ V
        By 3.3, (0 : LinearMap V F) u = 0
          := map_zero_spec (W := F) u
        By rieszFunctional and 6.6, rieszFunctional 0 u = φ u, as desired
          := by rw [rieszFunctional_spec, inner_basic.2.2.1 u, ‹φ = 0›, this]
      By inner_maps_equal, rieszFunctional 0 = φ
        := inner_maps_equal this
      Thus ∃ v : V, rieszFunctional v = φ, as desired
        := ⟨0, this⟩
    Case φ ≠ 0
      By 3.13, (null φ) is a subspace of V
        := null_subspace φ
      By 2.25, (null φ) is finite-dimensional
        := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace (null φ)›
      We claim that null φ ≠ Set.univ
        Suppose for a contradiction that null φ = Set.univ
        We claim that ∀ u : V, φ u = (0 : LinearMap V F) u
          Let u ∈ V
          Then u ∈ null φ
            := by rw [‹null φ = Set.univ›]; exact True.intro
          Then φ u = 0
            := this
          By 3.3, (0 : LinearMap V F) u = 0
            := map_zero_spec (W := F) u
          Hence φ u = (0 : LinearMap V F) u, as desired
            := ‹φ u = 0›.trans this.symm
        By inner_maps_equal, φ = 0, a contradiction
          := inner_maps_equal this
      We claim that orthogonalComplement (null φ) ≠ {0}
        Suppose for a contradiction that orthogonalComplement (null φ) = {0}
        By 6.54, null φ = Set.univ, a contradiction
          := (orthogonalComplement_eq_zero_iff ‹Subspace (null φ)› ‹IsFiniteDimensional (null φ)›).mp this
      We claim that ∃ w ∈ orthogonalComplement (null φ), w ≠ 0
        Suppose for a contradiction that ¬ ∃ w ∈ orthogonalComplement (null φ), w ≠ 0
        We claim that ∀ w ∈ orthogonalComplement (null φ), w = 0
          Let w ∈ orthogonalComplement (null φ)
          Suppose for a contradiction that w ≠ 0
          Then ∃ w ∈ orthogonalComplement (null φ), w ≠ 0, a contradiction
            := ⟨w, ‹w ∈ orthogonalComplement (null φ)›, this⟩
        By 6.48, (orthogonalComplement (null φ)) is a subspace of V
          := orthogonalComplement_properties.1 (null φ)
        By 1.34, 0 ∈ orthogonalComplement (null φ)
          := ((subspace_iff _).mp this).1
        By equal_singleton, orthogonalComplement (null φ) = {0}, a contradiction
          := (equal_singleton _ _).mpr ⟨this,
            ‹∀ w ∈ orthogonalComplement (null φ), w = 0›⟩
      Choose w ∈ orthogonalComplement (null φ) such that w ≠ 0
        := this
      Then w ∈ orthogonalComplement (null φ)
        := ‹w ∈ orthogonalComplement (null φ) ∧ w ≠ 0›.1
      Then w ≠ 0
        := ‹w ∈ orthogonalComplement (null φ) ∧ w ≠ 0›.2
      We claim that φ w ≠ 0
        Suppose for a contradiction that φ w = 0
        Then w ∈ null φ
          := this
        By 6.48, w = 0, a contradiction
          := orthogonalComplement_properties.2.2.2.1 (null φ)
            ⟨this, ‹w ∈ orthogonalComplement (null φ)›⟩
      We claim that ‖w‖ ≠ 0
        Suppose for a contradiction that ‖w‖ = 0
        By 6.9, w = 0, a contradiction
          := (norm_basic w).1.mp this
      By vector_norm_nonnegative, 0 ≤ ‖w‖
        := vector_norm_nonnegative (F := F) w
      By real_positive_of_nonnegative_nonzero, 0 < ‖w‖
        := real_positive_of_nonnegative_nonzero this ‹‖w‖ ≠ 0›
      By real_cast_ne_zero, (‖w‖ : F) ≠ 0
        := real_cast_ne_zero ‹‖w‖ ≠ 0›
      By scalar_square_nonzero, (‖w‖ : F) ^ 2 ≠ 0
        := scalar_square_nonzero this
      Define c = star (φ w) / ‖w‖ ^ 2
      Define v = c • w
      By 6.48, (orthogonalComplement (null φ)) is a subspace of V
        := orthogonalComplement_properties.1 (null φ)
      By 1.34, for all b ∈ F and u ∈ orthogonalComplement (null φ),
          b • u ∈ orthogonalComplement (null φ)
        := ((subspace_iff _).mp this).2.2
      Hence v ∈ orthogonalComplement (null φ)
        := this c w ‹w ∈ orthogonalComplement (null φ)›
      By real_absolute_of_nonnegative, |‖w‖| = ‖w‖
        := real_absolute_of_nonnegative ‹0 ≤ ‖w‖›
      By scalar_norm_quotient, scalar_norm_conjugate, scalar_norm_power and norm_real, ‖c‖ = ‖φ w‖ / ‖w‖ ^ 2
        := by simp only [c, scalar_norm_quotient _ ‹(‖w‖ : F) ^ 2 ≠ 0›, scalar_norm_conjugate, scalar_norm_power, norm_real, this]
      By 6.9, ‖v‖ = ‖c‖ ⋅ ‖w‖
        := (norm_basic (F := F) w).2 c
      By quotient_square_multiply, ‖φ w‖ / ‖w‖ ^ 2 ⋅ ‖w‖ = ‖φ w‖ / ‖w‖
        := quotient_square_multiply ‖φ w‖ ‹‖w‖ ≠ 0›
      Hence ‖v‖ = ‖φ w‖ / ‖w‖
        := by rw [‹‖v‖ = ‖c‖ ⋅ ‖w‖›, ‹‖c‖ = ‖φ w‖ / ‖w‖ ^ 2›, this]
      By scalar_norm_positive, 0 < ‖φ w‖
        := scalar_norm_positive ‹φ w ≠ 0›
      By divide_positive, 0 < ‖v‖
        := by rw [‹‖v‖ = ‖φ w‖ / ‖w‖›]; exact divide_positive ‹0 < ‖φ w‖› ‹0 < ‖w‖›
      By positive_nonzero, ‖v‖ ≠ 0
        := positive_nonzero this
      We claim that v ≠ 0
        Suppose for a contradiction that v = 0
        By 6.9, ‖v‖ = 0, a contradiction
          := (norm_basic (F := F) v).1.mpr this
      Then φ v = c ⋅ φ w
        := φ.homogeneity c w
      We have c ⋅ φ w = star (φ w) ⋅ φ w / ‖w‖ ^ 2
        := by simp only [c]; ring
      By conjugate_times_self, φ v = ‖φ w‖ ^ 2 / ‖w‖ ^ 2
        := by rw [‹φ v = c ⋅ φ w›, this, conjugate_times_self]
      Then (‖v‖ : F) = ((‖φ w‖ / ‖w‖ : ℝ) : F)
        := congrArg (fun r : ℝ ↦ (r : F)) ‹‖v‖ = ‖φ w‖ / ‖w‖›
      By real_divide, ((‖φ w‖ / ‖w‖ : ℝ) : F) = ‖φ w‖ / ‖w‖
        := real_divide ‖φ w‖ ‹‖w‖ ≠ 0›
      Hence (‖v‖ : F) = (‖φ w‖ : F) / (‖w‖ : F)
        := ‹(‖v‖ : F) = (‖φ w‖ / ‖w‖ : ℝ)›.trans this
      By quotient_square, (‖v‖ : F) ^ 2 = ‖φ w‖ ^ 2 / ‖w‖ ^ 2
        := by rw [this]; exact quotient_square (‖φ w‖ : F) ‹(‖w‖ : F) ≠ 0›
      Hence φ v = ‖v‖ ^ 2
        := ‹φ v = ‖φ w‖ ^ 2 / ‖w‖ ^ 2›.trans this.symm
      We claim that φ v ≠ 0
        Suppose for a contradiction that φ v = 0
        By inner_self_norm_square, ⟪v, v⟫ = 0
          := by rw [inner_self_norm_square, ← ‹φ v = ‖v‖ ^ 2›, this]
        Then v = 0, a contradiction
          := (InnerProductSpace.inner_product_laws.2.1 v).mp this
      We claim that ∀ u : V, rieszFunctional v u = φ u
        Let u ∈ V
        Define q = φ u / φ v
        Define x = u - q • v
        By functional_difference, φ x = φ u - φ (q • v)
          := functional_difference φ u (q • v)
        Then φ (q • v) = q ⋅ φ v
          := φ.homogeneity q v
        By quotient_multiply_cancel, q ⋅ φ v = φ u
          := quotient_multiply_cancel (φ u) ‹φ v ≠ 0›
        Hence φ x = 0
          := by rw [‹φ x = φ u - φ (q • v)›, ‹φ (q • v) = q ⋅ φ v›, this]; ring
        Then x ∈ null φ
          := this
        Hence ⟪x, v⟫ = 0
          := ‹v ∈ orthogonalComplement (null φ)› x this
        We have u = x + q • v
          := by inspection
        Then ⟪x + q • v, v⟫ = ⟪x, v⟫ + ⟪q • v, v⟫
          := InnerProductSpace.inner_product_laws.2.2.1 x (q • v) v
        Then ⟪u, v⟫ = ⟪x + q • v, v⟫
          := congrArg (fun z ↦ (⟪z, v⟫ : F)) ‹u = x + q • v›
        Hence ⟪u, v⟫ = ⟪x, v⟫ + ⟪q • v, v⟫
          := this.trans ‹⟪x + q • v, v⟫ = ⟪x, v⟫ + ⟪q • v, v⟫›
        Then ⟪q • v, v⟫ = q ⋅ ⟪v, v⟫
          := InnerProductSpace.inner_product_laws.2.2.2.1 q v v
        By inner_self_norm_square, ⟪u, v⟫ = φ u
          := by rw [‹⟪u, v⟫ = ⟪x, v⟫ + ⟪q • v, v⟫›, this,
            ‹⟪x, v⟫ = 0›, inner_self_norm_square, ← ‹φ v = ‖v‖ ^ 2›,
            ‹q ⋅ φ v = φ u›]; ring
        By rieszFunctional, rieszFunctional v u = φ u, as desired
          := by rw [rieszFunctional_spec v u]; exact this
      By inner_maps_equal, rieszFunctional v = φ
        := inner_maps_equal this
      Thus ∃ v : V, rieszFunctional v = φ, as desired
        := ⟨v, this⟩
  Thus (rieszFunctional (V := V)) is a bijection, as desired
    := ⟨‹Function.Injective rieszFunctional›, this⟩

end

Theorem 6.61 closest_point (minimizing distance to a subspace)
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is finite-dimensional.
  Let v ∈ V and u ∈ U.
  Then ‖v - orthogonalProjection U v‖ ≤ ‖v - u‖ ∧
    (‖v - orthogonalProjection U v‖ = ‖v - u‖ ↔ u = orthogonalProjection U v).
Proof
  Define p = orthogonalProjection U v
  By projection_specification, p ∈ U ∧ v - p ∈ orthogonalComplement U
    := projection_specification ‹Subspace U› ‹IsFiniteDimensional U› v
  By subspace_sub, p - u ∈ U
    := subspace_sub ‹Subspace U› this.1 ‹u ∈ U›
  Then ⟪p - u, v - p⟫ = 0
    := ‹p ∈ U ∧ v - p ∈ orthogonalComplement U›.2 (p - u) this
  By orthogonality_symmetric, ⟪v - p, p - u⟫ = 0
    := orthogonality_symmetric this
  By 6.12, ‖(v - p) + (p - u)‖ ^ 2 = ‖v - p‖ ^ 2 + ‖p - u‖ ^ 2
    := pythagoras this
  We have (v - p) + (p - u) = v - u
    := by inspection
  Hence ‖v - u‖ ^ 2 = ‖v - p‖ ^ 2 + ‖p - u‖ ^ 2
    := by rw [← this]; exact ‹‖(v - p) + (p - u)‖ ^ 2 = ‖v - p‖ ^ 2 + ‖p - u‖ ^ 2›
  By vector_norm_nonnegative, ‖v - p‖ ≤ ‖v - u‖
    := by nlinarith [vector_norm_nonnegative (v - p),
      vector_norm_nonnegative (v - u)]
  We claim that ‖v - p‖ = ‖v - u‖ ↔ u = p
    First suppose ‖v - p‖ = ‖v - u‖
      Then ‖v - p‖ ^ 2 = ‖v - u‖ ^ 2
        := congrArg (fun r : ℝ ↦ r ^ 2) this
      Hence ‖p - u‖ ^ 2 = 0
        := by linarith [‹‖v - u‖ ^ 2 = ‖v - p‖ ^ 2 + ‖p - u‖ ^ 2›]
      By real_square_zero, ‖p - u‖ = 0
        := (real_square_zero ‖p - u‖).mp this
      By 6.9, p - u = 0
        := (norm_basic (p - u)).1.mp this
      By sub_eq_zero, u = p, as desired
        := ((sub_eq_zero p u).mp this).symm
    Conversely, suppose u = p
      Then ‖v - p‖ = ‖v - u‖, as desired
        := by rw [this]
  Thus ‖v - p‖ ≤ ‖v - u‖ ∧ (‖v - p‖ = ‖v - u‖ ↔ u = p), as desired
    := ⟨‹‖v - p‖ ≤ ‖v - u‖›, this⟩

Throughout, let W be an inner product space over F.

Theorem 6.67 restriction_bijection (restriction of a linear map to obtain a one-to-one and onto map)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Then (∀ u ∈ orthogonalComplement (null T), ∀ v ∈ orthogonalComplement (null T),
    T u = T v → u = v) ∧
    ∀ w ∈ range T, ∃ v ∈ orthogonalComplement (null T), T v = w.
Proof
  By 3.13, (null T) is a subspace of V
    := null_subspace T
  By 2.25, (null T) is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace (null T)›
  We claim that ∀ u ∈ orthogonalComplement (null T),
      ∀ v ∈ orthogonalComplement (null T), T u = T v → u = v
    Let u ∈ orthogonalComplement (null T)
    Let v ∈ orthogonalComplement (null T)
    Suppose T u = T v
    By 6.48, (orthogonalComplement (null T)) is a subspace of V
      := orthogonalComplement_properties.1 (null T)
    By this and subspace_sub, u - v ∈ orthogonalComplement (null T)
      := subspace_sub this
        ‹u ∈ orthogonalComplement (null T)›
        ‹v ∈ orthogonalComplement (null T)›
    By 1.32, T (-v) = T ((-1) • v)
      := by rw [neg_one_smul]
    Hence T (-v) = -T v using 1.32
      := by rw [this, T.homogeneity, neg_one_smul]
    Then T (u - v) = T u + T (-v)
      := T.additivity u (-v)
    Hence T (u - v) = T u - T v
      := by rw [this, ‹T (-v) = -T v›]; inspection
    Hence T (u - v) = 0 using sub_eq_zero
      := by rw [this, ‹T u = T v›]; exact (sub_eq_zero (T v) (T v)).mpr rfl
    Then u - v ∈ null T
      := this
    By 6.48, u - v = 0
      := orthogonalComplement_properties.2.2.2.1 (null T)
        ⟨this, ‹u - v ∈ orthogonalComplement (null T)›⟩
    By sub_eq_zero, u = v, as desired
      := (sub_eq_zero u v).mp this
  We claim that ∀ w ∈ range T, ∃ v ∈ orthogonalComplement (null T), T v = w
    Let w ∈ range T
    Choose v ∈ V such that T v = w
      := ‹w ∈ range T›
    By orthogonal_sum_decomposition, choose u ∈ null T such that
        ∃ x ∈ orthogonalComplement (null T), v = u + x
      := orthogonal_sum_decomposition ‹Subspace (null T)› ‹IsFiniteDimensional (null T)› v
    Then u ∈ null T
      := ‹u ∈ null T ∧ ∃ x ∈ orthogonalComplement (null T), v = u + x›.1
    Choose x ∈ orthogonalComplement (null T) such that v = u + x
      := ‹u ∈ null T ∧ ∃ x ∈ orthogonalComplement (null T), v = u + x›.2
    Then x ∈ orthogonalComplement (null T)
      := ‹x ∈ orthogonalComplement (null T) ∧ v = u + x›.1
    Then v = u + x
      := ‹x ∈ orthogonalComplement (null T) ∧ v = u + x›.2
    Then T u = 0
      := ‹u ∈ null T›
    Hence T x = w
      := by rw [← ‹T v = w›, ‹v = u + x›, T.additivity, this]; inspection
    Thus ∃ v ∈ orthogonalComplement (null T), T v = w, as desired
      := ⟨x, ‹x ∈ orthogonalComplement (null T)›, this⟩
  Hence (∀ u ∈ orthogonalComplement (null T),
      ∀ v ∈ orthogonalComplement (null T), T u = T v → u = v) ∧
      ∀ w ∈ range T, ∃ v ∈ orthogonalComplement (null T), T v = w, as desired
    := ⟨‹∀ u ∈ orthogonalComplement (null T),
      ∀ v ∈ orthogonalComplement (null T), T u = T v → u = v›, this⟩

Definition 6.68 pseudoinverse (pseudoinverse)
  Let T be a linear map from V to W.
  Define pseudoinverse T to be the unique S ∈ LinearMap W V such that
    ((V is finite-dimensional) → ∀ w : W,
      S w ∈ orthogonalComplement (null T) ∧ T (S w) = orthogonalProjection (range T) w) ∧
    (¬ (V is finite-dimensional) → S = 0).
Proof of existence and uniqueness
  We consider the cases of V is finite-dimensional
  Case V is finite-dimensional
    By 6.48, (orthogonalComplement (null T)) is a subspace of V
      := orthogonalComplement_properties.1 (null T)
    By 3.18, (range T) is a subspace of W
      := range_subspace T
    By 3.21, (range T) is finite-dimensional
      := (fundamental_theorem ‹IsFiniteDimensional V› T).1
    We claim that ∀ w : W, ∃ v : V,
        v ∈ orthogonalComplement (null T) ∧
          T v = orthogonalProjection (range T) w
      Let w ∈ W
      By projection_specification, orthogonalProjection (range T) w ∈ range T
        := (projection_specification ‹Subspace (range T)› ‹IsFiniteDimensional (range T)› w).1
      By 6.67, ∃ v : V, v ∈ orthogonalComplement (null T) ∧
          T v = orthogonalProjection (range T) w, as desired
        := (restriction_bijection ‹IsFiniteDimensional V› T).2 _ this
    Choose p : W → V such that ∀ w : W,
        p w ∈ orthogonalComplement (null T) ∧
          T (p w) = orthogonalProjection (range T) w, and call this hp
      := Classical.axiomOfChoice this
    We claim that ∀ w₁ w₂ : W, p (w₁ + w₂) = p w₁ + p w₂
      Let w₁, w₂ ∈ W
      By hp, p w₁ ∈ orthogonalComplement (null T)
        := (hp w₁).1
      By hp, p w₂ ∈ orthogonalComplement (null T)
        := (hp w₂).1
      By hp, p (w₁ + w₂) ∈ orthogonalComplement (null T)
        := (hp (w₁ + w₂)).1
      By 1.34, for all u ∈ orthogonalComplement (null T) and
          x ∈ orthogonalComplement (null T), u + x ∈ orthogonalComplement (null T)
        := ((subspace_iff _).mp ‹Subspace (orthogonalComplement (null T))›).2.1
      Hence p w₁ + p w₂ ∈ orthogonalComplement (null T)
        := this _ ‹p w₁ ∈ orthogonalComplement (null T)›
          _ ‹p w₂ ∈ orthogonalComplement (null T)›
      By hp, T (p (w₁ + w₂)) = orthogonalProjection (range T) (w₁ + w₂)
        := (hp (w₁ + w₂)).2
      Then orthogonalProjection (range T) (w₁ + w₂) =
          orthogonalProjection (range T) w₁ + orthogonalProjection (range T) w₂
        := (orthogonalProjection (range T)).additivity w₁ w₂
      By hp, T (p w₁ + p w₂) =
          orthogonalProjection (range T) w₁ + orthogonalProjection (range T) w₂
        := by rw [T.additivity, (hp w₁).2, (hp w₂).2]
      Hence T (p (w₁ + w₂)) = T (p w₁ + p w₂)
        := by rw [‹T (p (w₁ + w₂)) = orthogonalProjection (range T) (w₁ + w₂)›,
          ‹orthogonalProjection (range T) (w₁ + w₂) =
            orthogonalProjection (range T) w₁ + orthogonalProjection (range T) w₂›,
          this]
      By 6.67, p (w₁ + w₂) = p w₁ + p w₂, as desired
        := (restriction_bijection ‹IsFiniteDimensional V› T).1
          _ ‹p (w₁ + w₂) ∈ orthogonalComplement (null T)›
          _ ‹p w₁ + p w₂ ∈ orthogonalComplement (null T)› this
    We claim that ∀ a : F, ∀ w : W, p (a • w) = a • p w
      Let a ∈ F
      Let w ∈ W
      By hp, p w ∈ orthogonalComplement (null T)
        := (hp w).1
      By hp, p (a • w) ∈ orthogonalComplement (null T)
        := (hp (a • w)).1
      By 1.34, for all b ∈ F and u ∈ orthogonalComplement (null T),
          b • u ∈ orthogonalComplement (null T)
        := ((subspace_iff _).mp ‹Subspace (orthogonalComplement (null T))›).2.2
      Hence a • p w ∈ orthogonalComplement (null T)
        := this a (p w) ‹p w ∈ orthogonalComplement (null T)›
      By hp, T (p (a • w)) = orthogonalProjection (range T) (a • w)
        := (hp (a • w)).2
      Then orthogonalProjection (range T) (a • w) =
          a • orthogonalProjection (range T) w
        := (orthogonalProjection (range T)).homogeneity a w
      By hp, T (a • p w) = a • orthogonalProjection (range T) w
        := by rw [T.homogeneity, (hp w).2]
      Hence T (p (a • w)) = T (a • p w)
        := by rw [‹T (p (a • w)) = orthogonalProjection (range T) (a • w)›,
          ‹orthogonalProjection (range T) (a • w) =
            a • orthogonalProjection (range T) w›, this]
      By 6.67, p (a • w) = a • p w, as desired
        := (restriction_bijection ‹IsFiniteDimensional V› T).1
          _ ‹p (a • w) ∈ orthogonalComplement (null T)›
          _ ‹a • p w ∈ orthogonalComplement (null T)› this
    Choose S ∈ LinearMap W V such that ∀ w : W, S w = p w
      := ⟨⟨p, ‹∀ w₁ w₂ : W, p (w₁ + w₂) = p w₁ + p w₂›, this⟩, fun _ ↦ rfl⟩
    We claim that ∀ w : W, S w ∈ orthogonalComplement (null T) ∧
        T (S w) = orthogonalProjection (range T) w
      Let w ∈ W
      By hp, S w ∈ orthogonalComplement (null T) ∧
          T (S w) = orthogonalProjection (range T) w, as desired
        := by rw [‹∀ w : W, S w = p w› w]; exact hp w
    We have (V is finite-dimensional) → ∀ w : W,
        S w ∈ orthogonalComplement (null T) ∧
          T (S w) = orthogonalProjection (range T) w
      := fun _ ↦ this
    We claim that ¬ (V is finite-dimensional) → S = 0
      Suppose ¬ (V is finite-dimensional)
      Then V is finite-dimensional, a contradiction
        := ‹IsFiniteDimensional V›
    Take S
    Then (((V is finite-dimensional) → ∀ w : W,
        S w ∈ orthogonalComplement (null T) ∧
          T (S w) = orthogonalProjection (range T) w) ∧
        (¬ (V is finite-dimensional) → S = 0)), as desired
      := ⟨‹IsFiniteDimensional V → ∀ w : W,
        S w ∈ orthogonalComplement (null T) ∧
          T (S w) = orthogonalProjection (range T) w›, this⟩
    Let Q ∈ LinearMap W V
      Suppose (((V is finite-dimensional) → ∀ w : W,
          Q w ∈ orthogonalComplement (null T) ∧
            T (Q w) = orthogonalProjection (range T) w) ∧
          (¬ (V is finite-dimensional) → Q = 0)), and call this hQ
      We claim that ∀ w : W, Q w = S w
        Let w ∈ W
        By hQ, Q w ∈ orthogonalComplement (null T) ∧
            T (Q w) = orthogonalProjection (range T) w
          := hQ.1 ‹IsFiniteDimensional V› w
        We have S w ∈ orthogonalComplement (null T) ∧
            T (S w) = orthogonalProjection (range T) w
          := ‹∀ w : W, S w ∈ orthogonalComplement (null T) ∧
            T (S w) = orthogonalProjection (range T) w› w
        Hence T (Q w) = T (S w)
          := ‹Q w ∈ orthogonalComplement (null T) ∧
            T (Q w) = orthogonalProjection (range T) w›.2.trans this.2.symm
        By 6.67, Q w = S w, as desired
          := (restriction_bijection ‹IsFiniteDimensional V› T).1
            _ ‹Q w ∈ orthogonalComplement (null T) ∧
              T (Q w) = orthogonalProjection (range T) w›.1
            _ ‹S w ∈ orthogonalComplement (null T) ∧
              T (S w) = orthogonalProjection (range T) w›.1 this
      By inner_maps_equal, Q = S, as desired
        := inner_maps_equal this
  Case ¬ (V is finite-dimensional)
    We claim that (V is finite-dimensional) → ∀ w : W,
        (0 : LinearMap W V) w ∈ orthogonalComplement (null T) ∧
          T ((0 : LinearMap W V) w) = orthogonalProjection (range T) w
      Suppose V is finite-dimensional
      Then V is finite-dimensional, a contradiction
        := this
    Take 0
    Then (((V is finite-dimensional) → ∀ w : W,
        (0 : LinearMap W V) w ∈ orthogonalComplement (null T) ∧
          T ((0 : LinearMap W V) w) = orthogonalProjection (range T) w) ∧
        (¬ (V is finite-dimensional) → (0 : LinearMap W V) = 0)), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let Q ∈ LinearMap W V
      Suppose (((V is finite-dimensional) → ∀ w : W,
          Q w ∈ orthogonalComplement (null T) ∧
            T (Q w) = orthogonalProjection (range T) w) ∧
          (¬ (V is finite-dimensional) → Q = 0))
      Hence Q = 0, as desired
        := this.2 ‹¬ IsFiniteDimensional V›

Theorem pseudoinverse_specification
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Let w ∈ W.
  Then pseudoinverse T w ∈ orthogonalComplement (null T) ∧
    T (pseudoinverse T w) = orthogonalProjection (range T) w.
Proof
  By 6.68, pseudoinverse T w ∈ orthogonalComplement (null T) ∧
      T (pseudoinverse T w) = orthogonalProjection (range T) w, as desired
    := (pseudoinverse_spec T).1 ‹IsFiniteDimensional V› w

Theorem pseudoinverse_value
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Let w ∈ W and v ∈ V.
  Suppose v ∈ orthogonalComplement (null T).
  Suppose T v = orthogonalProjection (range T) w.
  Then pseudoinverse T w = v.
Proof
  By pseudoinverse_specification, pseudoinverse T w ∈ orthogonalComplement (null T) ∧
      T (pseudoinverse T w) = orthogonalProjection (range T) w
    := pseudoinverse_specification ‹IsFiniteDimensional V› T w
  Hence T (pseudoinverse T w) = T v
    := this.2.trans ‹T v = orthogonalProjection (range T) w›.symm
  By 6.67, pseudoinverse T w = v, as desired
    := (restriction_bijection ‹IsFiniteDimensional V› T).1
      _ ‹pseudoinverse T w ∈ orthogonalComplement (null T) ∧
        T (pseudoinverse T w) = orthogonalProjection (range T) w›.1
      _ ‹v ∈ orthogonalComplement (null T)› this

Theorem maps_agree_on_orthogonal_parts
  Let U ⊆ V.
  Suppose U is a subspace of V and U is finite-dimensional.
  Let X be a vector space over F.
  Let S and T be linear maps from V to X.
  Suppose ∀ u ∈ U, S u = T u.
  Suppose ∀ w ∈ orthogonalComplement U, S w = T w.
  Then S = T.
Proof
  We claim that ∀ v : V, S v = T v
    Let v ∈ V
    By orthogonal_sum_decomposition, choose u ∈ U such that
        ∃ w ∈ orthogonalComplement U, v = u + w
      := orthogonal_sum_decomposition ‹Subspace U› ‹IsFiniteDimensional U› v
    Then u ∈ U
      := ‹u ∈ U ∧ ∃ w ∈ orthogonalComplement U, v = u + w›.1
    Choose w ∈ orthogonalComplement U such that v = u + w
      := ‹u ∈ U ∧ ∃ w ∈ orthogonalComplement U, v = u + w›.2
    Then w ∈ orthogonalComplement U
      := ‹w ∈ orthogonalComplement U ∧ v = u + w›.1
    Then v = u + w
      := ‹w ∈ orthogonalComplement U ∧ v = u + w›.2
    Then S u = T u
      := ‹∀ u ∈ U, S u = T u› u ‹u ∈ U›
    Then S w = T w
      := ‹∀ w ∈ orthogonalComplement U, S w = T w› w
        ‹w ∈ orthogonalComplement U›
    Hence S v = T v, as desired
      := by rw [‹v = u + w›, S.additivity, T.additivity, ‹S u = T u›, this]
  By inner_maps_equal, S = T, as desired
    := inner_maps_equal this

Theorem orthogonal_sum_norm
  Let u, w ∈ V.
  Suppose ⟪u, w⟫ = 0.
  Then ‖w‖ ≤ ‖u + w‖ ∧ (‖w‖ = ‖u + w‖ ↔ u = 0).
Proof
  By 6.12, ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2
    := pythagoras ‹⟪u, w⟫ = 0›
  By vector_norm_nonnegative, ‖w‖ ≤ ‖u + w‖
    := by nlinarith [vector_norm_nonnegative w,
      vector_norm_nonnegative (u + w)]
  We claim that ‖w‖ = ‖u + w‖ ↔ u = 0
    First suppose ‖w‖ = ‖u + w‖
      Then ‖w‖ ^ 2 = ‖u + w‖ ^ 2
        := congrArg (fun r : ℝ ↦ r ^ 2) this
      Hence ‖u‖ ^ 2 = 0
        := by linarith [‹‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2›]
      By real_square_zero, ‖u‖ = 0
        := (real_square_zero ‖u‖).mp this
      By 6.9, u = 0, as desired
        := (norm_basic u).1.mp this
    Conversely, suppose u = 0
      Then u + w = w
        := by rw [this]; inspection
      Hence ‖w‖ = ‖u + w‖, as desired
        := (congrArg (fun x : V ↦ ‖x‖) this).symm
  Thus ‖w‖ ≤ ‖u + w‖ ∧ (‖w‖ = ‖u + w‖ ↔ u = 0), as desired
    := ⟨‹‖w‖ ≤ ‖u + w‖›, this⟩

Theorem translated_difference
  Let U ⊆ V and u, v ∈ V.
  Then v ∈ translate u U ↔ v - u ∈ U.
Proof
  First suppose v ∈ translate u U
    Choose w ∈ U such that v = u + w
      := this
    Then w ∈ U
      := ‹w ∈ U ∧ v = u + w›.1
    Then v = u + w
      := ‹w ∈ U ∧ v = u + w›.2
    Hence v - u = w
      := by rw [this]; inspection
    Thus v - u ∈ U, as desired
      := by rw [this]; exact ‹w ∈ U›
  Conversely, suppose v - u ∈ U
    We have v = u + (v - u)
      := by inspection
    Hence v ∈ translate u U, as desired
      := ⟨v - u, ‹v - u ∈ U›, this⟩

Theorem 6.69 pseudoinverse_algebraic (algebraic properties of the pseudoinverse)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Then the following hold:
    (a) (T is invertible) → pseudoinverse T = inverse T;
    (b) T ⋅ pseudoinverse T = orthogonalProjection (range T);
    (c) pseudoinverse T ⋅ T = orthogonalProjection (orthogonalComplement (null T)).
Proof of (a)
  Suppose T is invertible
  By 3.63, T is injective ∧ T is surjective
    := (invertible_iff T).mp ‹IsInvertible T›
  By 3.15, null T = {0}
    := (injective_iff_null T).mp this.1
  By 6.48, orthogonalComplement (null T) = Set.univ
    := by rw [this]; exact orthogonalComplement_properties.2.1
  We claim that ∀ w : W, w ∈ range T
    Let w ∈ W
    Then w ∈ range T, as desired
      := ‹Injective T ∧ Surjective T›.2 w
  By eq_univ_of_forall, range T = Set.univ
    := eq_univ_of_forall this
  By 3.18, (range T) is a subspace of W
    := range_subspace T
  By 3.21, (range T) is finite-dimensional
    := (fundamental_theorem ‹IsFiniteDimensional V› T).1
  By 3.61, T ⋅ inverse T = I
    := ((inverse_spec T).1 ‹IsInvertible T›).2
  We claim that ∀ w : W, pseudoinverse T w = inverse T w
    Let w ∈ W
    Then inverse T w ∈ orthogonalComplement (null T)
      := by rw [‹orthogonalComplement (null T) = Set.univ›]; exact True.intro
    Then w ∈ range T
      := by rw [‹range T = Set.univ›]; exact True.intro
    By 6.57, orthogonalProjection (range T) w = w
      := (orthogonalProjection_properties ‹Subspace (range T)› ‹IsFiniteDimensional (range T)›).2.1 w this
    Then T (inverse T w) = w
      := by rw [← map_comp_spec T (inverse T) w, ‹T ⋅ inverse T = I›, map_id_spec]
    Hence T (inverse T w) = orthogonalProjection (range T) w
      := this.trans ‹orthogonalProjection (range T) w = w›.symm
    By pseudoinverse_value, pseudoinverse T w = inverse T w, as desired
      := pseudoinverse_value ‹IsFiniteDimensional V›
        ‹inverse T w ∈ orthogonalComplement (null T)› this
  By inner_maps_equal, pseudoinverse T = inverse T, as desired
    := inner_maps_equal this
Proof of (b)
  By 3.18, (range T) is a subspace of W
    := range_subspace T
  By 3.21, (range T) is finite-dimensional
    := (fundamental_theorem ‹IsFiniteDimensional V› T).1
  We claim that ∀ w ∈ range T,
      (T ⋅ pseudoinverse T) w = orthogonalProjection (range T) w
    Let w ∈ range T
    By 6.57, orthogonalProjection (range T) w = w
      := (orthogonalProjection_properties ‹Subspace (range T)› ‹IsFiniteDimensional (range T)›).2.1 w
        ‹w ∈ range T›
    By pseudoinverse_specification, T (pseudoinverse T w) = w
      := by rw [(pseudoinverse_specification ‹IsFiniteDimensional V› T w).2, this]
    By 3.7, (T ⋅ pseudoinverse T) w = orthogonalProjection (range T) w, as desired
      := by rw [map_comp_spec, this, ‹orthogonalProjection (range T) w = w›]
  We claim that ∀ w ∈ orthogonalComplement (range T),
      (T ⋅ pseudoinverse T) w = orthogonalProjection (range T) w
    Let w ∈ orthogonalComplement (range T)
    By 6.57, orthogonalProjection (range T) w = 0
      := (orthogonalProjection_properties ‹Subspace (range T)› ‹IsFiniteDimensional (range T)›).2.2.1 w
        ‹w ∈ orthogonalComplement (range T)›
    By 6.48, (orthogonalComplement (null T)) is a subspace of V
      := orthogonalComplement_properties.1 (null T)
    By 1.34, 0 ∈ orthogonalComplement (null T)
      := ((subspace_iff _).mp this).1
    By 3.10, T 0 = 0
      := linear_map_zero T
    Hence T 0 = orthogonalProjection (range T) w
      := this.trans ‹orthogonalProjection (range T) w = 0›.symm
    By pseudoinverse_value, pseudoinverse T w = 0
      := pseudoinverse_value ‹IsFiniteDimensional V›
        ‹0 ∈ orthogonalComplement (null T)› this
    By 3.7, (T ⋅ pseudoinverse T) w = orthogonalProjection (range T) w, as desired
      := by rw [map_comp_spec, this, ‹T 0 = 0›,
        ‹orthogonalProjection (range T) w = 0›]
  By maps_agree_on_orthogonal_parts,
      T ⋅ pseudoinverse T = orthogonalProjection (range T), as desired
    := maps_agree_on_orthogonal_parts ‹Subspace (range T)› ‹IsFiniteDimensional (range T)›
      ‹∀ w ∈ range T,
        (T ⋅ pseudoinverse T) w = orthogonalProjection (range T) w› this
Proof of (c)
  By 3.13, (null T) is a subspace of V
    := null_subspace T
  By 2.25, (null T) is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace (null T)›
  By 6.48, (orthogonalComplement (null T)) is a subspace of V
    := orthogonalComplement_properties.1 (null T)
  By 2.25, (orthogonalComplement (null T)) is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› this
  By 3.18, (range T) is a subspace of W
    := range_subspace T
  By 3.21, (range T) is finite-dimensional
    := (fundamental_theorem ‹IsFiniteDimensional V› T).1
  We claim that ∀ v ∈ orthogonalComplement (null T),
      (pseudoinverse T ⋅ T) v =
        orthogonalProjection (orthogonalComplement (null T)) v
    Let v ∈ orthogonalComplement (null T)
    Then T v ∈ range T
      := ⟨v, rfl⟩
    By 6.57, orthogonalProjection (range T) (T v) = T v
      := (orthogonalProjection_properties ‹Subspace (range T)› ‹IsFiniteDimensional (range T)›).2.1 (T v) this
    By pseudoinverse_value, pseudoinverse T (T v) = v
      := pseudoinverse_value ‹IsFiniteDimensional V›
        ‹v ∈ orthogonalComplement (null T)› this.symm
    By 6.57, orthogonalProjection (orthogonalComplement (null T)) v = v
      := (orthogonalProjection_properties ‹Subspace (orthogonalComplement (null T))›
        ‹IsFiniteDimensional (orthogonalComplement (null T))›).2.1 v
          ‹v ∈ orthogonalComplement (null T)›
    By 3.7, (pseudoinverse T ⋅ T) v =
        orthogonalProjection (orthogonalComplement (null T)) v, as desired
      := by rw [map_comp_spec, ‹pseudoinverse T (T v) = v›, this]
  We claim that ∀ v ∈ null T, (pseudoinverse T ⋅ T) v =
      orthogonalProjection (orthogonalComplement (null T)) v
    Let v ∈ null T
    Then T v = 0
      := ‹v ∈ null T›
    By 3.10, pseudoinverse T 0 = 0
      := linear_map_zero (pseudoinverse T)
    By 6.52, null T = orthogonalComplement (orthogonalComplement (null T))
      := orthogonalComplement_twice ‹Subspace (null T)› ‹IsFiniteDimensional (null T)›
    Hence v ∈ orthogonalComplement (orthogonalComplement (null T))
      := by rw [← this]; exact ‹v ∈ null T›
    By 6.57, orthogonalProjection (orthogonalComplement (null T)) v = 0
      := (orthogonalProjection_properties ‹Subspace (orthogonalComplement (null T))›
        ‹IsFiniteDimensional (orthogonalComplement (null T))›).2.2.1 v this
    By 3.7, (pseudoinverse T ⋅ T) v =
        orthogonalProjection (orthogonalComplement (null T)) v, as desired
      := by rw [map_comp_spec, ‹T v = 0›, ‹pseudoinverse T 0 = 0›, this]
  By maps_agree_on_orthogonal_parts,
      pseudoinverse T ⋅ T =
        orthogonalProjection (orthogonalComplement (null T)), as desired
    := maps_agree_on_orthogonal_parts ‹Subspace (null T)› ‹IsFiniteDimensional (null T)› this
      ‹∀ v ∈ orthogonalComplement (null T), (pseudoinverse T ⋅ T) v =
        orthogonalProjection (orthogonalComplement (null T)) v›

Theorem 6.70 pseudoinverse_best_solution (pseudoinverse provides best approximate solution or best solution)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Let w ∈ W.
  Then the following hold:
    (a) ∀ v : V, ‖T (pseudoinverse T w) - w‖ ≤ ‖T v - w‖ ∧
      (‖T (pseudoinverse T w) - w‖ = ‖T v - w‖ ↔
        v ∈ translate (pseudoinverse T w) (null T));
    (b) ∀ v ∈ translate (pseudoinverse T w) (null T),
      ‖pseudoinverse T w‖ ≤ ‖v‖ ∧ (‖pseudoinverse T w‖ = ‖v‖ ↔ v = pseudoinverse T w).
Proof of (a)
  Let v ∈ V
  By 3.18, (range T) is a subspace of W
    := range_subspace T
  By 3.21, (range T) is finite-dimensional
    := (fundamental_theorem ‹IsFiniteDimensional V› T).1
  Define x = T v - T (pseudoinverse T w)
  Define y = T (pseudoinverse T w) - w
  Then T v ∈ range T
    := ⟨v, rfl⟩
  Then T (pseudoinverse T w) ∈ range T
    := ⟨pseudoinverse T w, rfl⟩
  By subspace_sub, x ∈ range T
    := subspace_sub ‹Subspace (range T)› ‹T v ∈ range T› this
  By 6.69, T ⋅ pseudoinverse T = orthogonalProjection (range T)
    := (pseudoinverse_algebraic ‹IsFiniteDimensional V› T).2.1
  Hence T (pseudoinverse T w) = orthogonalProjection (range T) w using 3.7
    := by rw [← map_comp_spec T (pseudoinverse T) w, this]
  By projection_specification, w - T (pseudoinverse T w) ∈ orthogonalComplement (range T)
    := by rw [this]; exact (projection_specification ‹Subspace (range T)› ‹IsFiniteDimensional (range T)› w).2
  By 6.48, (orthogonalComplement (range T)) is a subspace of W
    := orthogonalComplement_properties.1 (range T)
  By this and subspace_neg, -(w - T (pseudoinverse T w)) ∈ orthogonalComplement (range T)
    := subspace_neg this ‹w - T (pseudoinverse T w) ∈ orthogonalComplement (range T)›
  We have y = -(w - T (pseudoinverse T w))
    := by inspection
  Hence y ∈ orthogonalComplement (range T)
    := by rw [this]; exact ‹-(w - T (pseudoinverse T w)) ∈ orthogonalComplement (range T)›
  Then ⟪x, y⟫ = 0
    := this x ‹x ∈ range T›
  By orthogonal_sum_norm, ‖y‖ ≤ ‖x + y‖ ∧ (‖y‖ = ‖x + y‖ ↔ x = 0)
    := orthogonal_sum_norm this
  We have x + y = T v - w
    := by inspection
  Hence ‖T (pseudoinverse T w) - w‖ ≤ ‖T v - w‖ ∧
      (‖T (pseudoinverse T w) - w‖ = ‖T v - w‖ ↔ x = 0)
    := by rw [← this]; exact ‹‖y‖ ≤ ‖x + y‖ ∧ (‖y‖ = ‖x + y‖ ↔ x = 0)›
  By inner_map_difference, T (v - pseudoinverse T w) = x
    := inner_map_difference T v (pseudoinverse T w)
  We claim that x = 0 ↔ v - pseudoinverse T w ∈ null T
    First suppose x = 0
      Then T (v - pseudoinverse T w) = 0
        := ‹T (v - pseudoinverse T w) = x›.trans this
      Thus v - pseudoinverse T w ∈ null T, as desired
        := this
    Conversely, suppose v - pseudoinverse T w ∈ null T
      Then T (v - pseudoinverse T w) = 0
        := this
      Hence x = 0, as desired
        := ‹T (v - pseudoinverse T w) = x›.symm.trans this
  By translated_difference, x = 0 ↔ v ∈ translate (pseudoinverse T w) (null T)
    := by rw [this, translated_difference (null T) (pseudoinverse T w) v]
  Hence ‖T (pseudoinverse T w) - w‖ = ‖T v - w‖ ↔
      v ∈ translate (pseudoinverse T w) (null T)
    := ‹‖T (pseudoinverse T w) - w‖ ≤ ‖T v - w‖ ∧
      (‖T (pseudoinverse T w) - w‖ = ‖T v - w‖ ↔ x = 0)›.2.trans this
  Thus ‖T (pseudoinverse T w) - w‖ ≤ ‖T v - w‖ ∧
      (‖T (pseudoinverse T w) - w‖ = ‖T v - w‖ ↔
        v ∈ translate (pseudoinverse T w) (null T)), as desired
    := ⟨‹‖T (pseudoinverse T w) - w‖ ≤ ‖T v - w‖ ∧
      (‖T (pseudoinverse T w) - w‖ = ‖T v - w‖ ↔ x = 0)›.1, this⟩
Proof of (b)
  Let v ∈ translate (pseudoinverse T w) (null T)
  By translated_difference, v - pseudoinverse T w ∈ null T
    := (translated_difference (null T) (pseudoinverse T w) v).mp
      ‹v ∈ translate (pseudoinverse T w) (null T)›
  By pseudoinverse_specification, pseudoinverse T w ∈ orthogonalComplement (null T)
    := (pseudoinverse_specification ‹IsFiniteDimensional V› T w).1
  Then ⟪v - pseudoinverse T w, pseudoinverse T w⟫ = 0
    := this (v - pseudoinverse T w) ‹v - pseudoinverse T w ∈ null T›
  By orthogonal_sum_norm,
      ‖pseudoinverse T w‖ ≤ ‖(v - pseudoinverse T w) + pseudoinverse T w‖ ∧
      (‖pseudoinverse T w‖ = ‖(v - pseudoinverse T w) + pseudoinverse T w‖ ↔
        v - pseudoinverse T w = 0), and call this norm_estimate
    := orthogonal_sum_norm this
  We have (v - pseudoinverse T w) + pseudoinverse T w = v
    := by inspection
  By norm_estimate, ‖pseudoinverse T w‖ ≤ ‖v‖ ∧
      (‖pseudoinverse T w‖ = ‖v‖ ↔ v - pseudoinverse T w = 0)
    := by rw [this] at norm_estimate; exact norm_estimate
  By sub_eq_zero, ‖pseudoinverse T w‖ = ‖v‖ ↔ v = pseudoinverse T w
    := by rw [this.2, sub_eq_zero v (pseudoinverse T w)]
  Thus ‖pseudoinverse T w‖ ≤ ‖v‖ ∧ (‖pseudoinverse T w‖ = ‖v‖ ↔ v = pseudoinverse T w), as desired
    := ⟨‹‖pseudoinverse T w‖ ≤ ‖v‖ ∧
      (‖pseudoinverse T w‖ = ‖v‖ ↔ v - pseudoinverse T w = 0)›.1, this⟩

end Corpus.Axler
