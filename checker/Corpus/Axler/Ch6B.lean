import Corpus.Axler.Ch5C
import Corpus.Axler.InnerCarriers
import ArtaReader.Almanac.OrderedArithmetic

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets Arta.Almanac.Sets
open Arta.Almanac.FiniteFamilies (exists_append)
open scoped BigOperators Classical

open Arta.Almanac.Identifications

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.
-- LADR 1.1, lines 626–627: "we think of 𝐑 as a subset of 𝐂";
-- with 1.6, line 731: "Throughout this book, 𝐅 stands for either 𝐑 or 𝐂."
Throughout, we think of ℝ as a subfield of F.
Throughout, let V be an inner product space over F.

Definition 6.22 IsOrthonormal (orthonormal)
  Let m ∈ ℕ and e : Fin m → V.
  e is orthonormal iff ∀ j k, ⟪e j, e k⟫ = if j = k then 1 else 0.

Theorem orthonormal_norm
  Let m ∈ ℕ and e : Fin m → V and k ∈ Fin m.
  Suppose e is orthonormal.
  Then ‖e k‖ = 1.
Proof
  We have ⟪e k, e k⟫ = 1
    := by rw [‹IsOrthonormal e› k k, ite_eq_left rfl]
  We have ‖e k‖ ^ 2 = 1 ^ 2
    := by rw [norm_sq_real, this, ← real_cast_one, real_part_cast]; ring
  We have 0 ≤ ‖e k‖
    := norm_nonnegative (e k)
  Then ‖e k‖ = 1, as desired
    := (Arta.Almanac.Reals.nonnegative_square_equality this (by norm_num)).mp
      ‹‖e k‖ ^ 2 = 1 ^ 2›

Theorem inner_orthonormal_combination
  Let m ∈ ℕ and e : Fin m → V and a : Fin m → F and k ∈ Fin m.
  Suppose e is orthonormal.
  Then ⟪∑ j, a j • e j, e k⟫ = a k.
Proof
  We claim that ∀ j, ⟪a j • e j, e k⟫ = if j = k then a k else 0
    Let j ∈ Fin m
    We consider the cases of j = k
    Case j = k
      Then ⟪a j • e j, e k⟫ = a k
        := by rw [inner_smul_first, ‹IsOrthonormal e› j k,
          ite_eq_left this, this]; ring
    Case j ≠ k
      Then ⟪a j • e j, e k⟫ = 0
        := by rw [inner_smul_first, ‹IsOrthonormal e› j k,
          ite_eq_right this]; ring
  We have (∑ j, ⟪a j • e j, e k⟫) = ∑ j, if j = k then a k else 0
    := sum_equal (S := Finset.univ) (fun j _ ↦ this j)
  Then ⟪∑ j, a j • e j, e k⟫ = a k, as desired
    := by rw [inner_sum_first, this, sum_single]

Theorem 6.24 norm_sq_orthonormal_combination (norm of an orthonormal linear combination)
  Let m ∈ ℕ and e : Fin m → V.
  Suppose e is orthonormal.
  Then ∀ a : Fin m → F, ‖∑ k, a k • e k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2.
Proof
  We claim that ∀ n : ℕ, ∀ b : Fin n → V, b is orthonormal →
      ∀ c : Fin n → F, ‖∑ k, c k • b k‖ ^ 2 = ∑ k, ‖c k‖ ^ 2
    Let n ∈ ℕ
    We use induction on n
    Case 0
      Let b ∈ Fin 0 → V
      Suppose b is orthonormal
      Let c ∈ Fin 0 → F
      Then ‖∑ k, c k • b k‖ ^ 2 = ∑ k, ‖c k‖ ^ 2
        := by rw [sum_fin_zero, sum_fin_zero, (norm_basic 0).1.mpr rfl]; ring
    Case n + 1
      Let b ∈ Fin (n + 1) → V
      Suppose b is orthonormal
      Let c ∈ Fin (n + 1) → F
      We claim that (fun j : Fin n ↦ b j.castSucc) is orthonormal
        Let j ∈ Fin n
        Let k ∈ Fin n
        Then ⟪b j.castSucc, b k.castSucc⟫ = if j = k then 1 else 0
          := by rw [‹IsOrthonormal b› j.castSucc k.castSucc]; simp only [Fin.castSucc_inj]
      By the induction hypothesis,
          ‖∑ j : Fin n, c j.castSucc • b j.castSucc‖ ^ 2 = ∑ j : Fin n, ‖c j.castSucc‖ ^ 2
        := ih (fun j ↦ b j.castSucc) this (fun j ↦ c j.castSucc)
      We claim that ∀ j : Fin n,
          ⟪c j.castSucc • b j.castSucc, c (Fin.last n) • b (Fin.last n)⟫ = 0
        Let j ∈ Fin n
        We have j.castSucc < Fin.last n
          := j.isLt
        Hence j.castSucc ≠ Fin.last n
          := by omega
        Then ⟪c j.castSucc • b j.castSucc, c (Fin.last n) • b (Fin.last n)⟫ = 0
          := by rw [inner_smul_first, inner_basic.2.2.2.2,
            ‹IsOrthonormal b› j.castSucc (Fin.last n), ite_eq_right this]; ring
      We have (∑ j : Fin n,
          ⟪c j.castSucc • b j.castSucc, c (Fin.last n) • b (Fin.last n)⟫) = 0
        := by rw [sum_equal (S := Finset.univ) (fun j _ ↦ this j), sum_zero Finset.univ]
      Hence ⟪∑ j : Fin n, c j.castSucc • b j.castSucc,
          c (Fin.last n) • b (Fin.last n)⟫ = 0
        := by rw [inner_sum_first, this]
      By 6.12, ‖(∑ j : Fin n, c j.castSucc • b j.castSucc) + c (Fin.last n) • b (Fin.last n)‖ ^ 2 =
          ‖∑ j : Fin n, c j.castSucc • b j.castSucc‖ ^ 2 + ‖c (Fin.last n) • b (Fin.last n)‖ ^ 2
        := pythagoras this
      We have ‖b (Fin.last n)‖ = 1
        := orthonormal_norm (k := Fin.last n) ‹IsOrthonormal b›
      Then ‖∑ k, c k • b k‖ ^ 2 = ∑ k, ‖c k‖ ^ 2
        := by rw [sum_initial_last, ‹‖(∑ j : Fin n, c j.castSucc • b j.castSucc) +
          c (Fin.last n) • b (Fin.last n)‖ ^ 2 =
          ‖∑ j : Fin n, c j.castSucc • b j.castSucc‖ ^ 2 + ‖c (Fin.last n) • b (Fin.last n)‖ ^ 2›,
          ‹‖∑ j : Fin n, c j.castSucc • b j.castSucc‖ ^ 2 = ∑ j : Fin n, ‖c j.castSucc‖ ^ 2›,
          (norm_basic (b (Fin.last n))).2, this, sum_initial_last]; ring
  Then ∀ a : Fin m → F, ‖∑ k, a k • e k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2, as desired
    := this m e ‹IsOrthonormal e›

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
    We have ⟪u, e k⟫ = ⟪v, e k⟫
      := inner_orthonormal_combination (fun k ↦ ⟪v, e k⟫) k ‹IsOrthonormal e›
    Then ⟪w, e k⟫ = 0
      := by simp only [w]; rw [inner_sub_first, this]; ring
  We claim that ∀ k, ⟪w, ⟪v, e k⟫ • e k⟫ = 0
    Let k ∈ Fin m
    Then ⟪w, ⟪v, e k⟫ • e k⟫ = 0
      := by rw [inner_basic.2.2.2.2, ‹∀ k, ⟪w, e k⟫ = 0› k]; ring
  We have (∑ k, ⟪w, ⟪v, e k⟫ • e k⟫) = 0
    := by rw [sum_equal (S := Finset.univ) (fun k _ ↦ this k), sum_zero Finset.univ]
  Hence ⟪w, u⟫ = 0
    := by simp only [u]; rw [inner_sum_second, this]
  Hence ⟪u, w⟫ = 0
    := by rw [inner_conjugate_symmetry, this, conjugate_zero]
  By 6.12, ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2
    := by rw [‹v = u + w›]; exact pythagoras this
  We have ‖u‖ ^ 2 ≤ ‖v‖ ^ 2
    := by nlinarith
  By 6.24, ‖u‖ ^ 2 = ∑ k, ‖⟪v, e k⟫‖ ^ 2
    := norm_sq_orthonormal_combination ‹IsOrthonormal e› _
  Then (∑ k, ‖⟪v, e k⟫‖ ^ 2) ≤ ‖v‖ ^ 2, as desired
    := by rw [← this]; exact ‹‖u‖ ^ 2 ≤ ‖v‖ ^ 2›

Definition 6.27 IsOrthonormalBasis (orthonormal basis)
  Let U ⊆ V and m ∈ ℕ and e : Fin m → V.
  Define IsOrthonormalBasis U e = e is orthonormal ∧ e is a basis of U.

Theorem 6.28 orthonormal_length_dim (orthonormal lists of the right length are orthonormal bases)
  Suppose V is finite-dimensional.
  Let m ∈ ℕ and e : Fin m → V.
  Suppose e is orthonormal.
  Suppose m = dim V.
  Then IsOrthonormalBasis V e.
Proof
  By 6.25, e is linearly independent
    := orthonormal_linIndep ‹IsOrthonormal e›
  By 2.38, e is a basis of V
    := isBasis_of_linIndep ‹IsFiniteDimensional V›
      ‹m = dim V› ‹LinIndep e›
  Then IsOrthonormalBasis V e, as desired
    := ⟨‹IsOrthonormal e›, this⟩

Theorem 6.30 orthonormal_expansion (writing a vector as a linear combination of an orthonormal basis)
  Let n ∈ ℕ and e : Fin n → V and u, v ∈ V.
  Suppose IsOrthonormalBasis V e.
  Then the following hold:
    (a) v = ∑ k, ⟪v, e k⟫ • e k;
    (b) ‖v‖ ^ 2 = ∑ k, ‖⟪v, e k⟫‖ ^ 2;
    (c) ⟪u, v⟫ = ∑ k, ⟪u, e k⟫ ⋅ star ⟪v, e k⟫.
Proof of (a)
  We have v ∈ span e
    := by rw [‹IsOrthonormalBasis V e›.2.2]; exact True.intro
  Choose a ∈ Fin n → F such that v = ∑ k, a k • e k
    := this
  We claim that ∀ k, ⟪v, e k⟫ = a k
    Let k ∈ Fin n
    Then ⟪v, e k⟫ = a k
      := by
        rw [‹v = ∑ k, a k • e k›]
        exact inner_orthonormal_combination a k ‹IsOrthonormalBasis V e›.1
  We claim that ∀ k, a k • e k = ⟪v, e k⟫ • e k
    Let k ∈ Fin n
    Then a k • e k = ⟪v, e k⟫ • e k
      := by rw [‹∀ k, ⟪v, e k⟫ = a k› k]
  Then v = ∑ k, ⟪v, e k⟫ • e k, as desired
    := by rw [← sum_equal (S := Finset.univ) (fun k _ ↦ this k)]; exact ‹v = ∑ k, a k • e k›
Proof of (b)
  By (a), ‖v‖ ^ 2 = ‖∑ k, ⟪v, e k⟫ • e k‖ ^ 2
    := congrArg (fun w : V ↦ ‖w‖ ^ 2) ‹v = ∑ k, ⟪v, e k⟫ • e k›
  By 6.24, ‖v‖ ^ 2 = ∑ k, ‖⟪v, e k⟫‖ ^ 2, as desired
    := by
      rw [this]
      exact norm_sq_orthonormal_combination
        ‹IsOrthonormalBasis V e›.1 _
Proof of (c)
  We claim that ∀ k, ⟪u, ⟪v, e k⟫ • e k⟫ = ⟪u, e k⟫ ⋅ star ⟪v, e k⟫
    Let k ∈ Fin n
    By 6.6, ⟪u, ⟪v, e k⟫ • e k⟫ = ⟪u, e k⟫ ⋅ star ⟪v, e k⟫
      := by rw [inner_basic.2.2.2.2]; ring
  We have (∑ k, ⟪u, ⟪v, e k⟫ • e k⟫) = ∑ k, ⟪u, e k⟫ ⋅ star ⟪v, e k⟫
    := sum_equal (S := Finset.univ) (fun k _ ↦ this k)
  By (a), ⟪u, v⟫ = ⟪u, ∑ k, ⟪v, e k⟫ • e k⟫
    := congrArg (fun w : V ↦ ⟪u, w⟫) ‹v = ∑ k, ⟪v, e k⟫ • e k›
  Hence ⟪u, v⟫ = ∑ k, ⟪u, e k⟫ ⋅ star ⟪v, e k⟫, as desired
    := by rw [this, inner_sum_second,
      ‹(∑ k, ⟪u, ⟪v, e k⟫ • e k⟫) = ∑ k, ⟪u, e k⟫ ⋅ star ⟪v, e k⟫›]

Theorem normalized_norm
  Let w ∈ V.
  Suppose w ≠ 0.
  Then ‖((‖w‖ : F)⁻¹) • w‖ = 1.
Proof
  By 6.9, ‖w‖ = 0 ↔ w = 0
    := (norm_basic w).1
  We have ‖w‖ ≠ 0
    := mt this.mp ‹w ≠ 0›
  We have 0 ≤ ‖w‖
    := norm_nonnegative w
  Then ‖((‖w‖ : F)⁻¹) • w‖ = 1, as desired
    := by rw [(norm_basic w).2 _]; exact norm_inverse_real_cancel this ‹‖w‖ ≠ 0›

Theorem projection_normalization
  Let u, w ∈ V.
  Suppose w ≠ 0.
  Then ⟪u, ((‖w‖ : F)⁻¹) • w⟫ • (((‖w‖ : F)⁻¹) • w) =
    (⟪u, w⟫ / ‖w‖ ^ 2) • w.
Proof
  By 6.9, ‖w‖ = 0 ↔ w = 0
    := (norm_basic w).1
  We have ‖w‖ ≠ 0
    := mt this.mp ‹w ≠ 0›
  Then ⟪u, ((‖w‖ : F)⁻¹) • w⟫ • (((‖w‖ : F)⁻¹) • w) =
      (⟪u, w⟫ / ‖w‖ ^ 2) • w, as desired
    := by rw [inner_basic.2.2.2.2, ← VectorSpace.scalar_associativity,
      normalized_scalar_product _ this]

Theorem projection_perpendicular
  Let n ∈ ℕ and e : Fin n → V and u ∈ V.
  Suppose e is orthonormal.
  Then ∀ k, ⟪u - ∑ j, ⟪u, e j⟫ • e j, e k⟫ = 0.
Proof
  Define a = fun j ↦ ⟪u, e j⟫
  Let k ∈ Fin n
  We have ⟪∑ j, a j • e j, e k⟫ = a k
    := inner_orthonormal_combination a k ‹IsOrthonormal e›
  Then ⟪u - ∑ j, ⟪u, e j⟫ • e j, e k⟫ = 0, as desired
    := by rw [inner_sub_first, this]; ring

Theorem combination_initial_last
  Let n ∈ ℕ and v : Fin (n + 1) → V and a : Fin n → F and b ∈ F.
  Then (∑ j, (Fin.snoc a b : Fin (n + 1) → F) j • v j) =
    (∑ j : Fin n, a j • v j.castSucc) + b • v (Fin.last n).
Proof
  We claim that ∀ j : Fin n, (Fin.snoc a b : Fin (n + 1) → F) j.castSucc • v j.castSucc =
      a j • v j.castSucc
    Let j ∈ Fin n
    Then (Fin.snoc a b : Fin (n + 1) → F) j.castSucc • v j.castSucc = a j • v j.castSucc
      := by rw [snoc_castSucc]
  We have (∑ j : Fin n, (Fin.snoc a b : Fin (n + 1) → F) j.castSucc • v j.castSucc) =
      ∑ j : Fin n, a j • v j.castSucc
    := sum_equal (S := Finset.univ) (fun j _ ↦ this j)
  Then (∑ j, (Fin.snoc a b : Fin (n + 1) → F) j • v j) =
      (∑ j : Fin n, a j • v j.castSucc) + b • v (Fin.last n), as desired
    := by rw [sum_initial_last, this, snoc_last]

Theorem independent_initial
  Let n ∈ ℕ and v : Fin (n + 1) → V.
  Suppose v is linearly independent.
  Then (the list v 0, …, v (n - 1)) is linearly independent.
Proof
  Let a ∈ Fin n → F
  Suppose ∑ j : Fin n, a j • v j.castSucc = 0
  We have (∑ j, (Fin.snoc a 0 : Fin (n + 1) → F) j • v j) = 0
    := by rw [combination_initial_last, this, zero_smul, VectorSpace.additive_identity]
  We have ∀ j, (Fin.snoc a 0 : Fin (n + 1) → F) j = 0
    := ‹LinIndep v› (Fin.snoc (α := fun _ ↦ F) a 0) this
  Let j ∈ Fin n
  Then a j = 0, as desired
    := by rw [← snoc_castSucc a 0 j]; exact ‹∀ j, (Fin.snoc a 0 : Fin (n + 1) → F) j = 0› j.castSucc

Theorem independent_last_not_in_span
  Let n ∈ ℕ and v : Fin (n + 1) → V.
  Suppose v is linearly independent.
  Then v (Fin.last n) ∉ span (the list v 0, …, v (n - 1)).
Proof
  Suppose not
  Choose a ∈ Fin n → F such that v (Fin.last n) = ∑ j, a j • v j.castSucc
    := this
  We have (∑ j, (Fin.snoc a (-1) : Fin (n + 1) → F) j • v j) = 0
    := by rw [combination_initial_last, ← this, neg_one_smul]; exact inverse_equation _
  We have (Fin.snoc a (-1) : Fin (n + 1) → F) (Fin.last n) = 0
    := ‹LinIndep v› (Fin.snoc (α := fun _ ↦ F) a (-1)) this (Fin.last n)
  We have (-1 : F) = 0
    := by rw [← snoc_last a (-1)]; exact this
  Then (-1 : F) ≠ 0, a contradiction
    := by norm_num

Theorem span_upTo_subset
  Let n ∈ ℕ and v : Fin n → V and k ∈ Fin n.
  Then span (upTo v k) ⊆ span v.
Proof
  We claim that ∀ j, upTo v k j ∈ span v
    Let j ∈ Fin n
    We consider the cases of j ≤ k
    Case j ≤ k
      By 2.6, upTo v k j ∈ span v
        := by rw [upTo, ite_eq_left this]; exact (span_smallest v).2.1 j
    Case ¬ j ≤ k
      By 2.6, upTo v k j ∈ span v
        := by rw [upTo, ite_eq_right this]; exact (span_smallest v).1.2.2.1
  By 2.6, (span v) is a subspace of V
    := (span_smallest v).1
  By 2.6, span (upTo v k) ⊆ span v, as desired
    := (span_smallest (upTo v k)).2.2 (span v) this ‹∀ j, upTo v k j ∈ span v›

Theorem member_span_upTo
  Let n ∈ ℕ and v : Fin n → V and j, k ∈ Fin n.
  Suppose j ≤ k.
  Then v j ∈ span (upTo v k).
Proof
  By 2.6, upTo v k j ∈ span (upTo v k)
    := (span_smallest (upTo v k)).2.1 j
  Then v j ∈ span (upTo v k), as desired
    := by rw [upTo, ite_eq_left ‹j ≤ k›] at this; exact this

Theorem span_equal_of_initial_spans
  Let n ∈ ℕ and v, e : Fin n → V.
  Suppose ∀ k, span (upTo v k) = span (upTo e k).
  Then span v = span e.
Proof
  We claim that ∀ k, v k ∈ span e
    Let k ∈ Fin n
    We have v k ∈ span (upTo v k)
      := member_span_upTo v (by omega)
    We have v k ∈ span (upTo e k)
      := by rw [← ‹∀ k, span (upTo v k) = span (upTo e k)› k]; exact this
    Then v k ∈ span e
      := span_upTo_subset e k this
  By 2.6, (span e) is a subspace of V
    := (span_smallest e).1
  By 2.6, span v ⊆ span e
    := (span_smallest v).2.2 (span e) this ‹∀ k, v k ∈ span e›
  We claim that ∀ k, e k ∈ span v
    Let k ∈ Fin n
    We have e k ∈ span (upTo e k)
      := member_span_upTo e (by omega)
    We have e k ∈ span (upTo v k)
      := by rw [‹∀ k, span (upTo v k) = span (upTo e k)› k]; exact this
    Then e k ∈ span v
      := span_upTo_subset v k this
  By 2.6, (span v) is a subspace of V
    := (span_smallest v).1
  By 2.6, span e ⊆ span v
    := (span_smallest e).2.2 (span v) this ‹∀ k, e k ∈ span v›
  Thus span v = span e, as desired
    := Arta.Almanac.Sets.subset_antisymm ‹span v ⊆ span e› this

Theorem span_eq_of_independent_length
  Let n ∈ ℕ and v, e : Fin n → V.
  Suppose v is linearly independent and e is linearly independent.
  Suppose span v ⊆ span e.
  Then span v = span e.
Proof
  We have (span e) is finite-dimensional
    := ⟨n, e, rfl⟩
  We claim that ∀ j, v j ∈ span e
    Let j ∈ Fin n
    By 2.6, v j ∈ span v
      := (span_smallest v).2.1 j
    Hence v j ∈ span e
      := ‹span v ⊆ span e› this
  Choose r ∈ ℕ such that ∃ b : Fin r → V, (Fin.append v b) is a basis of (span e) using extend_basis_in
    := extend_basis_in ‹IsFiniteDimensional (span e)› ‹LinIndep v› this
  Choose b ∈ Fin r → V such that (Fin.append v b) is a basis of (span e)
    := this
  By dim_eq_length, dim (span e) = n + r
    := dim_eq_length this
  We have e is a basis of (span e)
    := ⟨‹LinIndep e›, rfl⟩
  By dim_eq_length, dim (span e) = n
    := dim_eq_length this
  Hence r = 0
    := by omega
  Substituting 0 for r
    := this
  We have Fin.append v b = v
    := funext fun i ↦ append_left v b i
  Thus span v = span e, as desired
    := by rw [← this]; exact ‹IsBasis (Fin.append v b) (span e)›.2

Theorem upTo_last
  Let n ∈ ℕ and v : Fin (n + 1) → V.
  Then upTo v (Fin.last n) = v.
Proof
  We claim that ∀ j, upTo v (Fin.last n) j = v j
    Let j ∈ Fin (n + 1)
    We have j ≤ Fin.last n
      := show j.val ≤ n from by omega
    Then upTo v (Fin.last n) j = v j
      := by rw [upTo, ite_eq_left this]
  Thus upTo v (Fin.last n) = v, as desired
    := funext this

Theorem span_upTo_initial
  Let n ∈ ℕ and v : Fin (n + 1) → V and k ∈ Fin n.
  Then span (upTo v k.castSucc) = span (upTo (fun j : Fin n ↦ v j.castSucc) k).
Proof
  Define p = fun j : Fin n ↦ v j.castSucc
  We have ¬ Fin.last n ≤ k.castSucc
    := show ¬ n ≤ k.val from by omega
  We have upTo v k.castSucc (Fin.last n) ∈ span (upTo p k)
    := by rw [upTo, ite_eq_right this]; exact (span_smallest (upTo p k)).1.2.2.1
  We claim that ∀ j : Fin n, upTo v k.castSucc j.castSucc ∈ span (upTo p k)
    Let j ∈ Fin n
    We consider the cases of j ≤ k
    Case j ≤ k
      We have j.castSucc ≤ k.castSucc
        := this
      We have v j.castSucc ∈ span (upTo p k)
        := member_span_upTo p ‹j ≤ k›
      Then upTo v k.castSucc j.castSucc ∈ span (upTo p k)
        := by rw [upTo, ite_eq_left ‹j.castSucc ≤ k.castSucc›]; exact this
    Case ¬ j ≤ k
      We have ¬ j.castSucc ≤ k.castSucc
        := this
      Then upTo v k.castSucc j.castSucc ∈ span (upTo p k)
        := by rw [upTo, ite_eq_right this]; exact (span_smallest (upTo p k)).1.2.2.1
  We have ∀ j, upTo v k.castSucc j ∈ span (upTo p k)
    := Fin.lastCases ‹upTo v k.castSucc (Fin.last n) ∈ span (upTo p k)› this
  By 2.6, (span (upTo p k)) is a subspace of V
    := (span_smallest (upTo p k)).1
  By 2.6, span (upTo v k.castSucc) ⊆ span (upTo p k)
    := (span_smallest (upTo v k.castSucc)).2.2 _ this ‹∀ j, upTo v k.castSucc j ∈ span (upTo p k)›
  We claim that ∀ j, upTo p k j ∈ span (upTo v k.castSucc)
    Let j ∈ Fin n
    We consider the cases of j ≤ k
    Case j ≤ k
      We have j.castSucc ≤ k.castSucc
        := this
      We have v j.castSucc ∈ span (upTo v k.castSucc)
        := member_span_upTo v this
      Then upTo p k j ∈ span (upTo v k.castSucc)
        := by rw [upTo, ite_eq_left ‹j ≤ k›]; exact this
    Case ¬ j ≤ k
      Then upTo p k j ∈ span (upTo v k.castSucc)
        := by rw [upTo, ite_eq_right this]; exact (span_smallest (upTo v k.castSucc)).1.2.2.1
  By 2.6, (span (upTo v k.castSucc)) is a subspace of V
    := (span_smallest (upTo v k.castSucc)).1
  By 2.6, span (upTo p k) ⊆ span (upTo v k.castSucc)
    := (span_smallest (upTo p k)).2.2 _ this ‹∀ j, upTo p k j ∈ span (upTo v k.castSucc)›
  Thus span (upTo v k.castSucc) = span (upTo p k), as desired
    := Arta.Almanac.Sets.subset_antisymm ‹span (upTo v k.castSucc) ⊆ span (upTo p k)› this

Theorem span_initial_subset
  Let n ∈ ℕ and v : Fin (n + 1) → V.
  Then span (fun j : Fin n ↦ v j.castSucc) ⊆ span v.
Proof
  We claim that ∀ j : Fin n, v j.castSucc ∈ span v
    Let j ∈ Fin n
    By 2.6, v j.castSucc ∈ span v
      := (span_smallest v).2.1 j.castSucc
  By 2.6, (span v) is a subspace of V
    := (span_smallest v).1
  By 2.6, span (fun j : Fin n ↦ v j.castSucc) ⊆ span v, as desired
    := (span_smallest (fun j : Fin n ↦ v j.castSucc)).2.2 _ this ‹∀ j : Fin n, v j.castSucc ∈ span v›

Theorem orthonormal_snoc
  Let n ∈ ℕ and e : Fin n → V and w ∈ V.
  Suppose e is orthonormal.
  Suppose ‖w‖ = 1 and ∀ j, ⟪w, e j⟫ = 0.
  Then (Fin.snoc e w) is orthonormal.
Proof
  Define b = (Fin.snoc e w : Fin (n + 1) → V)
  We claim that ∀ j : Fin n, ∀ k : Fin (n + 1),
      ⟪b j.castSucc, b k⟫ = if j.castSucc = k then 1 else 0
    Let j ∈ Fin n
    We have j.castSucc < Fin.last n
      := j.isLt
    We have j.castSucc ≠ Fin.last n
      := by omega
    We have ⟪b j.castSucc, b (Fin.last n)⟫ = if j.castSucc = Fin.last n then 1 else 0,
        and call this last_column
      := by simp only [b]; rw [snoc_castSucc, snoc_last, ite_eq_right this,
        inner_conjugate_symmetry, ‹∀ j, ⟪w, e j⟫ = 0› j, conjugate_zero]
    We claim that ∀ k : Fin n,
        ⟪b j.castSucc, b k.castSucc⟫ = if j.castSucc = k.castSucc then 1 else 0
      Let k ∈ Fin n
      Then ⟪b j.castSucc, b k.castSucc⟫ = if j.castSucc = k.castSucc then 1 else 0
        := by
          simp only [b]
          rw [snoc_castSucc, snoc_castSucc, ‹IsOrthonormal e› j k]
          simp only [Fin.castSucc_inj]
    By last_column, ∀ k : Fin (n + 1), ⟪b j.castSucc, b k⟫ = if j.castSucc = k then 1 else 0
      := Fin.lastCases last_column this
  We have ∀ j : Fin n, ∀ k : Fin (n + 1),
      ⟪b j.castSucc, b k⟫ = if j.castSucc = k then 1 else 0, and call this initial_rows
    := this
  We have ⟪b (Fin.last n), b (Fin.last n)⟫ = if Fin.last n = Fin.last n then 1 else 0,
      and call this last_entry
    := by simp only [b]; rw [snoc_last, ← norm_sq_eq_inner, ‹‖w‖ = 1›,
      real_cast_one, ite_true]; ring
  We claim that ∀ k : Fin n,
      ⟪b (Fin.last n), b k.castSucc⟫ = if Fin.last n = k.castSucc then 1 else 0
    Let k ∈ Fin n
    We have k.castSucc < Fin.last n
      := k.isLt
    We have Fin.last n ≠ k.castSucc
      := by omega
    Then ⟪b (Fin.last n), b k.castSucc⟫ = if Fin.last n = k.castSucc then 1 else 0
      := by simp only [b]; rw [snoc_last, snoc_castSucc, ite_eq_right this, ‹∀ j, ⟪w, e j⟫ = 0› k]
  By last_entry, ∀ k, ⟪b (Fin.last n), b k⟫ = if Fin.last n = k then 1 else 0
    := Fin.lastCases last_entry this
  By initial_rows, b is orthonormal, as desired
    := Fin.lastCases this initial_rows

@[junk_condition]
Theorem indexed_norm_sq_ne_zero
  Let I be a set.
  Let f : I → V.
  Suppose ∀ i, f i ≠ 0.
  Let i ∈ I.
  Then (‖f i‖ : F) ^ 2 ≠ 0.
Proof
  We have (‖f i‖ : F) ≠ 0
    := indexed_norm_coe_ne_zero f ‹∀ i, f i ≠ 0› i
  Then (‖f i‖ : F) ^ 2 ≠ 0, as desired
    := nonzero_power 2 this

Theorem 6.32 gram_schmidt (Gram–Schmidt procedure)
  Let m ∈ ℕ and v : Fin m → V.
  Suppose v is linearly independent.
  Then ∃ f : Fin m → V, (∀ k, f k ≠ 0) ∧
    (∀ k, f k = v k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
      (⟪v k, f j⟫ / ‖f j‖ ^ 2) • f j) ∧
    (fun k ↦ ((‖f k‖ : F)⁻¹) • f k) is orthonormal ∧
    ∀ k : Fin m, span (upTo v k) =
      span (upTo (fun j ↦ ((‖f j‖ : F)⁻¹) • f j) k).
Proof
  We use induction on m, for every v
  Case 0
    Take v
    Then (∀ k, v k ≠ 0) ∧
        (∀ k, v k = v k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
          (⟪v k, v j⟫ / ‖v j‖ ^ 2) • v j) ∧
        (fun k ↦ ((‖v k‖ : F)⁻¹) • v k) is orthonormal ∧
        ∀ k : Fin 0, span (upTo v k) =
          span (upTo (fun j ↦ ((‖v j‖ : F)⁻¹) • v j) k), as desired
      := ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
        fun j ↦ Fin.elim0 j, fun k ↦ Fin.elim0 k⟩
  Case n + 1
    Define u = the list v 0, …, v (n - 1)
    By independent_initial, u is linearly independent
      := independent_initial ‹LinIndep v›
    By the induction hypothesis, ∃ f : Fin n → V, (∀ k, f k ≠ 0) ∧
        (∀ k, f k = u k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
          (⟪u k, f j⟫ / ‖f j‖ ^ 2) • f j) ∧
        (fun k ↦ ((‖f k‖ : F)⁻¹) • f k) is orthonormal ∧
        ∀ k : Fin n, span (upTo u k) =
          span (upTo (fun j ↦ ((‖f j‖ : F)⁻¹) • f j) k)
      := ih (v := u) this
    Choose f ∈ Fin n → V such that (∀ k, f k ≠ 0) ∧
        (∀ k, f k = u k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
          (⟪u k, f j⟫ / ‖f j‖ ^ 2) • f j) ∧
        (fun k ↦ ((‖f k‖ : F)⁻¹) • f k) is orthonormal ∧
        ∀ k : Fin n, span (upTo u k) =
          span (upTo (fun j ↦ ((‖f j‖ : F)⁻¹) • f j) k),
        and call this earlier
      := this
    Define e = fun j ↦ ((‖f j‖ : F)⁻¹) • f j
    By earlier, e is orthonormal
      := earlier.2.2.1
    By earlier, span u = span e
      := span_equal_of_initial_spans earlier.2.2.2
    Define a = fun j ↦ ⟪v (Fin.last n), e j⟫
    Define q = ∑ j, a j • e j
    Define w = v (Fin.last n) - q
    We have q ∈ span e
      := ⟨a, rfl⟩
    We have q ∈ span u
      := by rw [‹span u = span e›]; exact this
    We have v (Fin.last n) = q + w
      := (add_difference (v (Fin.last n)) q).symm
    We claim that w ≠ 0
      Suppose w = 0
      We have v (Fin.last n) = q
        := by rw [‹v (Fin.last n) = q + w›, this, VectorSpace.additive_identity]
      Hence v (Fin.last n) ∈ span u
        := by rw [this]; exact ‹q ∈ span u›
      By independent_last_not_in_span, v (Fin.last n) ∉ span u, a contradiction
        := independent_last_not_in_span ‹LinIndep v›
    By 6.9, ‖w‖ = 0 ↔ w = 0
      := (norm_basic w).1
    We have ‖w‖ ≠ 0
      := mt this.mp ‹w ≠ 0›
    We have (‖w‖ : F) ≠ 0
      := real_cast_ne_zero this
    Define t = ((‖w‖ : F)⁻¹) • w
    We have ‖t‖ = 1
      := normalized_norm ‹w ≠ 0›
    We have ∀ j, ⟪w, e j⟫ = 0
      := projection_perpendicular (v (Fin.last n)) ‹IsOrthonormal e›
    We claim that ∀ j, ⟪t, e j⟫ = 0
      Let j ∈ Fin n
      Then ⟪t, e j⟫ = 0
        := by simp only [t]; rw [inner_smul_first, ‹∀ j, ⟪w, e j⟫ = 0› j]; ring
    Define b = (Fin.snoc e t : Fin (n + 1) → V)
    We have b is orthonormal
      := orthonormal_snoc ‹IsOrthonormal e› ‹‖t‖ = 1› this
    Define g = (Fin.snoc f w : Fin (n + 1) → V)
    By earlier, ∀ k, g k ≠ 0
      := snoc_forall (P := fun x : V ↦ x ≠ 0) (u := f) (x := w) earlier.1 ‹w ≠ 0›
    We claim that ∀ j : Fin n, ((‖g j.castSucc‖ : F)⁻¹) • g j.castSucc = b j.castSucc
      Let j ∈ Fin n
      Then ((‖g j.castSucc‖ : F)⁻¹) • g j.castSucc = b j.castSucc
        := by simp only [g, b]; rw [snoc_castSucc, snoc_castSucc]
    We have ((‖g (Fin.last n)‖ : F)⁻¹) • g (Fin.last n) = b (Fin.last n)
      := by simp only [g, b]; rw [snoc_last, snoc_last]
    We have ∀ k, ((‖g k‖ : F)⁻¹) • g k = b k
      := Fin.lastCases this
        ‹∀ j : Fin n, ((‖g j.castSucc‖ : F)⁻¹) • g j.castSucc = b j.castSucc›
    Hence (fun k ↦ ((‖g k‖ : F)⁻¹) • g k) = b, and call this normalized
      := funext this
    We claim that ∀ k : Fin n,
        g k.castSucc = v k.castSucc - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k.castSucc),
          (⟪v k.castSucc, g j⟫ / ‖g j‖ ^ 2) • g j
      Let k ∈ Fin n
      We have g k.castSucc = f k
        := snoc_castSucc f w k
      We claim that ∀ j : Fin n,
          (⟪v k.castSucc, g j.castSucc⟫ / ‖g j.castSucc‖ ^ 2) • g j.castSucc =
            (⟪u k, f j⟫ / ‖f j‖ ^ 2) • f j
        Let j ∈ Fin n
        Then (⟪v k.castSucc, g j.castSucc⟫ / ‖g j.castSucc‖ ^ 2) • g j.castSucc =
            (⟪u k, f j⟫ / ‖f j‖ ^ 2) • f j
          := by simp only [g]; rw [snoc_castSucc]; exact rfl
      We have (∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
          (⟪v k.castSucc, g j.castSucc⟫ / ‖g j.castSucc‖ ^ 2) • g j.castSucc) =
            ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
              (⟪u k, f j⟫ / ‖f j‖ ^ 2) • f j
        := sum_equal (fun j _ ↦ this j)
      By earlier, g k.castSucc = v k.castSucc - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k.castSucc),
          (⟪v k.castSucc, g j⟫ / ‖g j‖ ^ 2) • g j
        := by rw [‹g k.castSucc = f k›, sum_filter_initial, this]; exact earlier.2.1 k
    We have ∀ k : Fin n,
        g k.castSucc = v k.castSucc - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k.castSucc),
          (⟪v k.castSucc, g j⟫ / ‖g j‖ ^ 2) • g j, and call this initial_recursion
      := this
    We claim that ∀ j : Fin n,
        (⟪v (Fin.last n), g j.castSucc⟫ / ‖g j.castSucc‖ ^ 2) • g j.castSucc = a j • e j
      Let j ∈ Fin n
      By earlier, f j ≠ 0
        := earlier.1 j
      Hence ⟪v (Fin.last n), e j⟫ • e j = (⟪v (Fin.last n), f j⟫ / ‖f j‖ ^ 2) • f j
        := projection_normalization (v (Fin.last n)) this
      Then (⟪v (Fin.last n), g j.castSucc⟫ / ‖g j.castSucc‖ ^ 2) • g j.castSucc = a j • e j
        := by simp only [g]; rw [snoc_castSucc]; exact this.symm
    We have (∑ j : Fin n,
        (⟪v (Fin.last n), g j.castSucc⟫ / ‖g j.castSucc‖ ^ 2) • g j.castSucc) = q
      := sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    We have g (Fin.last n) = v (Fin.last n) - ∑ j ∈ Finset.univ.filter (fun j ↦ j < Fin.last n),
        (⟪v (Fin.last n), g j⟫ / ‖g j‖ ^ 2) • g j
      := by rw [sum_filter_last, this]; simp only [g]; rw [snoc_last]
    By initial_recursion, ∀ k,
        g k = v k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
          (⟪v k, g j⟫ / ‖g j‖ ^ 2) • g j, and call this recursion
      := Fin.lastCases this initial_recursion
    We have (fun j : Fin n ↦ b j.castSucc) = e
      := funext fun j ↦ snoc_castSucc e t j
    We have span e ⊆ span b
      := by rw [← this]; exact span_initial_subset b
    We claim that ∀ j : Fin n, v j.castSucc ∈ span b
      Let j ∈ Fin n
      By 2.6, u j ∈ span u
        := (span_smallest u).2.1 j
      We have u j ∈ span e
        := by rw [← ‹span u = span e›]; exact this
      Then v j.castSucc ∈ span b
        := ‹span e ⊆ span b› this
    We have t ∈ span b
      := by rw [← snoc_last e t]; exact (span_smallest b).2.1 (Fin.last n)
    We have (‖w‖ : F) • t = w
      := by simp only [t]; rw [← VectorSpace.scalar_associativity,
        ScalarField.multiplicative_inverse _ ‹(‖w‖ : F) ≠ 0›, VectorSpace.multiplicative_identity]
    By 2.6, w ∈ span b
      := by rw [← this]; exact (span_smallest b).1.2.1 _ _ ‹t ∈ span b›
    We have q ∈ span b
      := ‹span e ⊆ span b› ‹q ∈ span e›
    By 2.6, v (Fin.last n) ∈ span b
      := by rw [‹v (Fin.last n) = q + w›]; exact (span_smallest b).1.1 _ this _ ‹w ∈ span b›
    We have ∀ j, v j ∈ span b
      := Fin.lastCases this ‹∀ j : Fin n, v j.castSucc ∈ span b›
    By 2.6, (span b) is a subspace of V
      := (span_smallest b).1
    By 2.6, span v ⊆ span b
      := (span_smallest v).2.2 _ this ‹∀ j, v j ∈ span b›
    By 6.25, b is linearly independent
      := orthonormal_linIndep ‹IsOrthonormal b›
    By span_eq_of_independent_length, span v = span b
      := span_eq_of_independent_length ‹LinIndep v› this ‹span v ⊆ span b›
    We have span (upTo v (Fin.last n)) = span (upTo b (Fin.last n))
      := by rw [upTo_last, upTo_last]; exact this
    We claim that ∀ k : Fin n, span (upTo v k.castSucc) = span (upTo b k.castSucc)
      Let k ∈ Fin n
      By earlier, span (upTo v k.castSucc) = span (upTo b k.castSucc)
        := by
          rw [span_upTo_initial, span_upTo_initial, ‹(fun j : Fin n ↦ b j.castSucc) = e›]
          exact earlier.2.2.2 k
    We have ∀ k, span (upTo v k) = span (upTo b k)
      := Fin.lastCases ‹span (upTo v (Fin.last n)) = span (upTo b (Fin.last n))› this
    By normalized, (fun k ↦ ((‖g k‖ : F)⁻¹) • g k) is orthonormal ∧
        ∀ k : Fin (n + 1), span (upTo v k) =
          span (upTo (fun j ↦ ((‖g j‖ : F)⁻¹) • g j) k)
      := by rw [normalized]; exact ⟨‹IsOrthonormal b›, this⟩
    By recursion, ∃ f : Fin (n + 1) → V, (∀ k, f k ≠ 0) ∧
        (∀ k, f k = v k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
          (⟪v k, f j⟫ / ‖f j‖ ^ 2) • f j) ∧
        (fun k ↦ ((‖f k‖ : F)⁻¹) • f k) is orthonormal ∧
        ∀ k : Fin (n + 1), span (upTo v k) =
          span (upTo (fun j ↦ ((‖f j‖ : F)⁻¹) • f j) k), as desired
      := ⟨g, ‹∀ k, g k ≠ 0›, recursion, this⟩

Theorem 6.35 exists_orthonormalBasis (existence of orthonormal basis)
  Suppose V is finite-dimensional.
  Then ∃ n : ℕ, ∃ e : Fin n → V, IsOrthonormalBasis V e.
Proof
  Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V using 2.31
    := exists_basis ‹IsFiniteDimensional V›
  Choose v ∈ Fin n → V such that v is a basis of V
    := this
  Choose f ∈ Fin n → V such that (∀ k, f k ≠ 0) ∧
      (∀ k, f k = v k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
        (⟪v k, f j⟫ / ‖f j‖ ^ 2) • f j) ∧
      (fun k ↦ ((‖f k‖ : F)⁻¹) • f k) is orthonormal ∧
      ∀ k : Fin n, span (upTo v k) =
        span (upTo (fun j ↦ ((‖f j‖ : F)⁻¹) • f j) k) using 6.32
    := gram_schmidt ‹IsBasis v V›.1
  Define e = fun k ↦ ((‖f k‖ : F)⁻¹) • f k
  We have e is orthonormal
    := this.2.2.1
  By dim_eq_length, n = dim V
    := (dim_eq_length ‹IsBasis v V›).symm
  By 6.28, IsOrthonormalBasis V e
    := orthonormal_length_dim ‹IsFiniteDimensional V›
      ‹IsOrthonormal e› this
  Thus ∃ n : ℕ, ∃ e : Fin n → V, IsOrthonormalBasis V e, as desired
    := ⟨n, e, this⟩

Theorem gram_schmidt_preserves_prefix
  Let m, n ∈ ℕ and e : Fin m → V and w : Fin n → V and f : Fin (m + n) → V.
  Suppose e is orthonormal.
  Suppose ∀ k, f k ≠ 0.
  Suppose ∀ k, f k = (the list e 0, …, e (m - 1), w 0, …, w (n - 1)) k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
    (⟪(the list e 0, …, e (m - 1), w 0, …, w (n - 1)) k, f j⟫ / ‖f j‖ ^ 2) • f j.
  Then ∀ k : Fin m, f (Fin.castAdd n k) = e k.
Proof
  We claim that ∀ r : ℕ, ∀ k : Fin m, k.val = r → f (Fin.castAdd n k) = e k
    Let r ∈ ℕ
    We use strong induction on r
    Let k ∈ Fin m
    Suppose k.val = r
    Define precedes = fun j : Fin (m + n) ↦ j < Fin.castAdd n k
    Define S = Finset.univ.filter precedes
    We claim that ∀ j ∈ Finset.univ.filter (fun j ↦ j < Fin.castAdd n k),
        (⟪Fin.append e w (Fin.castAdd n k), f j⟫ / ‖f j‖ ^ 2) • f j = 0
      Let j ∈ S
      We have j < Fin.castAdd n k
        := ((member_filter (S := Finset.univ) (p := precedes) (x := j)).mp ‹j ∈ S›).2
      We have (Fin.castAdd n k).val = k.val
        := rfl
      We have j.val < m
        := by omega
      Choose i ∈ Fin m such that i.val = j.val
        := ⟨⟨j.val, this⟩, rfl⟩
      We have Fin.castAdd n i = j
        := Fin.ext this
      By the induction hypothesis, f (Fin.castAdd n i) = e i
        := ih i.val (by omega) i rfl
      We have k ≠ i
        := by omega
      We have ⟪Fin.append e w (Fin.castAdd n k), f j⟫ = 0
        := by rw [append_left, ← ‹Fin.castAdd n i = j›,
          ‹f (Fin.castAdd n i) = e i›, ‹IsOrthonormal e› k i, ite_eq_right this]
      Hence ⟪Fin.append e w (Fin.castAdd n k), f j⟫ / ‖f j‖ ^ 2 = 0
        := by rw [this]; ring
      Then (⟪Fin.append e w (Fin.castAdd n k), f j⟫ / ‖f j‖ ^ 2) • f j = 0
        := by rw [this, zero_smul]
    We have (∑ j ∈ Finset.univ.filter (fun j ↦ j < Fin.castAdd n k),
        (⟪Fin.append e w (Fin.castAdd n k), f j⟫ / ‖f j‖ ^ 2) • f j) = 0
      := by rw [sum_equal (fun j h ↦ this j h), sum_zero _]
    Hence f (Fin.castAdd n k) = e k - 0
      := by rw [‹∀ k, f k = (the list e 0, …, e (m - 1), w 0, …, w (n - 1)) k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
          (⟪(the list e 0, …, e (m - 1), w 0, …, w (n - 1)) k, f j⟫ / ‖f j‖ ^ 2) • f j›, this, append_left]
    We have e k - 0 = e k
      := by rw [← VectorSpace.additive_identity (F := F) (e k - 0),
        VectorSpace.commutativity (e k - 0) 0, add_difference (e k) 0]
    Thus f (Fin.castAdd n k) = e k, as desired
      := by rw [‹f (Fin.castAdd n k) = e k - 0›, this]
  Let k ∈ Fin m
  Then f (Fin.castAdd n k) = e k, as desired
    := ‹∀ r : ℕ, ∀ k : Fin m, k.val = r → f (Fin.castAdd n k) = e k› k.val k rfl

Theorem 6.36 extend_orthonormal (every orthonormal list extends to an orthonormal basis)
  Suppose V is finite-dimensional.
  Let m ∈ ℕ and e : Fin m → V.
  Suppose e is orthonormal.
  Then ∃ n : ℕ, ∃ f : Fin n → V,
    IsOrthonormalBasis V (the list e 0, …, e (m - 1), f 0, …, f (n - 1)).
Proof
  By 6.25, e is linearly independent
    := orthonormal_linIndep ‹IsOrthonormal e›
  Choose n ∈ ℕ such that ∃ w : Fin n → V, (the list e 0, …, e (m - 1), w 0, …, w (n - 1)) is a basis of V using 2.32
    := extend_to_basis ‹IsFiniteDimensional V› this
  Choose w ∈ Fin n → V such that (the list e 0, …, e (m - 1), w 0, …, w (n - 1)) is a basis of V
    := this
  Choose g ∈ Fin (m + n) → V such that (∀ k, g k ≠ 0) ∧
      (∀ k, g k = (the list e 0, …, e (m - 1), w 0, …, w (n - 1)) k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
        (⟪(the list e 0, …, e (m - 1), w 0, …, w (n - 1)) k, g j⟫ / ‖g j‖ ^ 2) • g j) ∧
      (fun k ↦ ((‖g k‖ : F)⁻¹) • g k) is orthonormal ∧
      ∀ k : Fin (m + n), span (upTo (the list e 0, …, e (m - 1), w 0, …, w (n - 1)) k) =
        span (upTo (fun j ↦ ((‖g j‖ : F)⁻¹) • g j) k), and call this constructed using 6.32
    := gram_schmidt ‹IsBasis (Fin.append e w) V›.1
  Define b = fun k ↦ ((‖g k‖ : F)⁻¹) • g k
  By constructed, ∀ k : Fin m, g (Fin.castAdd n k) = e k
    := gram_schmidt_preserves_prefix ‹IsOrthonormal e› constructed.1 constructed.2.1
  We claim that ∀ k : Fin m, b (Fin.castAdd n k) = e k
    Let k ∈ Fin m
    We have ‖e k‖ = 1
      := orthonormal_norm k ‹IsOrthonormal e›
    We have ((‖e k‖ : F)⁻¹) = 1
      := by rw [this, real_cast_one]; norm_num
    Then b (Fin.castAdd n k) = e k
      := by simp only [b]; rw [‹∀ k : Fin m, g (Fin.castAdd n k) = e k› k,
        this, VectorSpace.multiplicative_identity]
  By exists_append, choose d ∈ Fin m → V and f ∈ Fin n → V such that
      b = the list d 0, …, d (m - 1), f 0, …, f (n - 1)
    := exists_append b
  We claim that ∀ k, d k = e k
    Let k ∈ Fin m
    Then d k = e k
      := by
        rw [← append_left d f k, ← ‹b = Fin.append d f›]
        exact ‹∀ k : Fin m, b (Fin.castAdd n k) = e k› k
  Hence b = the list e 0, …, e (m - 1), f 0, …, f (n - 1)
    := by rw [‹b = Fin.append d f›, funext this]
  By dim_eq_length, m + n = dim V
    := (dim_eq_length ‹IsBasis (Fin.append e w) V›).symm
  By constructed and 6.28, IsOrthonormalBasis V b
    := orthonormal_length_dim ‹IsFiniteDimensional V› constructed.2.2.1 this
  We have IsOrthonormalBasis V (the list e 0, …, e (m - 1), f 0, …, f (n - 1))
    := by rw [← ‹b = Fin.append e f›]; exact this
  Thus ∃ n : ℕ, ∃ f : Fin n → V,
      IsOrthonormalBasis V (the list e 0, …, e (m - 1), f 0, …, f (n - 1)), as desired
    := ⟨n, f, this⟩

Theorem 6.37 orthonormal_upper_triangular_iff (upper-triangular matrix with respect to some orthonormal basis)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then (∃ n : ℕ, ∃ e : Fin n → V,
    IsOrthonormalBasis V e ∧ (ℳ(T, e)) is upper triangular) ↔
    ∃ m : ℕ, ∃ a : Fin m → F, ∀ z : F, minimalPolynomial T z = ∏ k, (z - a k).
Proof
  First suppose ∃ n : ℕ, ∃ e : Fin n → V,
      IsOrthonormalBasis V e ∧ (ℳ(T, e)) is upper triangular
    We have ∃ n : ℕ, ∃ e : Fin n → V,
        e is a basis of V ∧ (ℳ(T, e)) is upper triangular
      := ⟨_, _, this.choose_spec.choose_spec.1.2, this.choose_spec.choose_spec.2⟩
    By 5.44, ∃ m : ℕ, ∃ a : Fin m → F, ∀ z : F, minimalPolynomial T z = ∏ k, (z - a k), as desired
      := (upper_triangular_iff ‹IsFiniteDimensional V› T).mp this
  Conversely, suppose ∃ m : ℕ, ∃ a : Fin m → F,
      ∀ z : F, minimalPolynomial T z = ∏ k, (z - a k)
    Choose n ∈ ℕ such that ∃ v : Fin n → V,
        v is a basis of V ∧ (ℳ(T, v)) is upper triangular using 5.44
      := (upper_triangular_iff ‹IsFiniteDimensional V› T).mpr this
    Choose v ∈ Fin n → V such that
        v is a basis of V ∧ (ℳ(T, v)) is upper triangular
      := this
    We have v is a basis of V
      := this.1
    By 5.39, ∀ k, (span (upTo v k)) is invariant under T
      := (upper_triangular_conditions T ‹IsBasis v V›).1.mp
        ‹IsBasis v V ∧ upper_triangular_matrix (ℳ(T, v))›.2
    Choose f ∈ Fin n → V such that (∀ k, f k ≠ 0) ∧
        (∀ k, f k = v k - ∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
          (⟪v k, f j⟫ / ‖f j‖ ^ 2) • f j) ∧
        (fun k ↦ ((‖f k‖ : F)⁻¹) • f k) is orthonormal ∧
        ∀ k : Fin n, span (upTo v k) =
          span (upTo (fun j ↦ ((‖f j‖ : F)⁻¹) • f j) k) using 6.32
      := gram_schmidt ‹IsBasis v V›.1
    Define e = fun k ↦ ((‖f k‖ : F)⁻¹) • f k
    We have e is orthonormal ∧ ∀ k, span (upTo v k) = span (upTo e k)
      := this.2.2
    By dim_eq_length, n = dim V
      := (dim_eq_length ‹IsBasis v V›).symm
    By 6.28, IsOrthonormalBasis V e
      := orthonormal_length_dim ‹IsFiniteDimensional V›
        ‹IsOrthonormal e ∧ ∀ k, span (upTo v k) = span (upTo e k)›.1 this
    We claim that ∀ k, (span (upTo e k)) is invariant under T
      Let k ∈ Fin n
      Then (span (upTo e k)) is invariant under T
        := by
          rw [← ‹IsOrthonormal e ∧ ∀ k, span (upTo v k) = span (upTo e k)›.2 k]
          exact ‹∀ k, invariant_subspace (span (upTo v k)) T› k
    By 5.39, (ℳ(T, e)) is upper triangular
      := (upper_triangular_conditions T ‹IsOrthonormalBasis V e›.2).1.mpr this
    Thus ∃ n : ℕ, ∃ e : Fin n → V,
        IsOrthonormalBasis V e ∧ (ℳ(T, e)) is upper triangular, as desired
      := ⟨n, e, ‹IsOrthonormalBasis V e›, this⟩


Theorem 6.38 schur (Schur’s theorem)
  Let W be an inner product space over ℂ.
  Suppose W is finite-dimensional.
  Let T be a linear map from W to W.
  Then ∃ n : ℕ, ∃ e : Fin n → W,
    IsOrthonormalBasis (F := ℂ) W e ∧ (ℳ(T, e)) is upper triangular.
Proof
  By 5.27(b), ∃ m : ℕ, ∃ a : Fin m → ℂ,
      (∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - a k)) ∧
        ∀ b : ℂ, b is an eigenvalue of T ↔ ∃ k, a k = b
    := minimalPolynomial_factors ‹IsFiniteDimensional W› T
  By 6.37, ∃ n : ℕ, ∃ e : Fin n → W,
      IsOrthonormalBasis (F := ℂ) W e ∧ (ℳ(T, e)) is upper triangular, as desired
    := (orthonormal_upper_triangular_iff ‹IsFiniteDimensional W› T).mpr
      ⟨_, _, this.choose_spec.choose_spec.1⟩

Definition 6.39 inner_linear_functionals (linear functional)
  Define inner_linear_functionals = LinearMap V F.

Definition 6.39(b) innerDual (dual space)
  Define innerDual = Dual (V := V).

Theorem 6.42 riesz (Riesz representation theorem)
  Suppose V is finite-dimensional.
  Let φ be a linear map from V to F.
  Then ∃! v : V, ∀ u : V, φ u = ⟪u, v⟫.
Proof
  Choose n ∈ ℕ such that ∃ e : Fin n → V, IsOrthonormalBasis V e using 6.35
    := exists_orthonormalBasis ‹IsFiniteDimensional V›
  Choose e ∈ Fin n → V such that IsOrthonormalBasis V e
    := this
  Define v = ∑ k, star (φ (e k)) • e k
  We claim that ∀ u : V, φ u = ⟪u, v⟫
    Let u ∈ V
    By 6.30, u = ∑ k, ⟪u, e k⟫ • e k
      := (orthonormal_expansion u u ‹IsOrthonormalBasis V e›).1
    We have φ u = φ (∑ k, ⟪u, e k⟫ • e k)
      := congrArg φ this
    Define a = fun k ↦ ⟪u, e k⟫ • e k
    By 3.10, φ 0 = 0
      := linear_map_zero φ
    We have φ (∑ k, a k) = ∑ k, φ (a k)
      := sum_map (f := φ) Finset.univ a this (fun x y ↦ φ.additivity x y)
    We claim that ∀ k, φ (a k) = ⟪u, e k⟫ ⋅ φ (e k)
      Let k ∈ Fin n
      Then φ (a k) = ⟪u, e k⟫ ⋅ φ (e k)
        := φ.homogeneity ⟪u, e k⟫ (e k)
    Hence (∑ k, φ (a k)) = ∑ k, ⟪u, e k⟫ ⋅ φ (e k)
      := sum_equal (S := Finset.univ) (fun k _ ↦ this k)
    We claim that ∀ k, ⟪u, star (φ (e k)) • e k⟫ = ⟪u, e k⟫ ⋅ φ (e k)
      Let k ∈ Fin n
      By 6.6, ⟪u, star (φ (e k)) • e k⟫ = ⟪u, e k⟫ ⋅ φ (e k)
        := by rw [inner_basic.2.2.2.2, conjugate_involution]; ring
    Hence (∑ k, ⟪u, star (φ (e k)) • e k⟫) = ∑ k, ⟪u, e k⟫ ⋅ φ (e k)
      := sum_equal (S := Finset.univ) (fun k _ ↦ this k)
    We have ⟪u, v⟫ = ∑ k, ⟪u, e k⟫ ⋅ φ (e k)
      := by simp only [v]; rw [inner_sum_second, this]
    Thus φ u = φ (∑ k, ⟪u, e k⟫ • e k)
               := ‹φ u = φ (∑ k, ⟪u, e k⟫ • e k)›
             = ∑ k, φ (a k)
               := ‹φ (∑ k, a k) = ∑ k, φ (a k)›
             = ∑ k, ⟪u, e k⟫ ⋅ φ (e k)
               := ‹(∑ k, φ (a k)) = ∑ k, ⟪u, e k⟫ ⋅ φ (e k)›
             = ⟪u, v⟫, as desired
               := ‹⟪u, v⟫ = ∑ k, ⟪u, e k⟫ ⋅ φ (e k)›.symm
  Take v
  Then ∀ u : V, φ u = ⟪u, v⟫, as desired
    := this
  Let w ∈ V
    Suppose ∀ u : V, φ u = ⟪u, w⟫
    We claim that ∀ u : V, ⟪u, w - v⟫ = 0
      Let u ∈ V
      Then ⟪u, w - v⟫ = 0
        := by rw [inner_sub_second, ← ‹∀ u : V, φ u = ⟪u, w⟫› u,
          ← ‹∀ u : V, φ u = ⟪u, v⟫› u]; ring
    Hence ⟪w - v, w - v⟫ = 0
      := this (w - v)
    Hence w - v = 0
      := (inner_definite _).mp this
    We have v + (w - v) = w
      := add_difference w v
    Then w = v, as desired
      := by rw [← this, ‹w - v = 0›, VectorSpace.additive_identity]

end Corpus.Axler
