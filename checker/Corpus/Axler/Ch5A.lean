import Corpus.Axler.Ch3D
import Corpus.Axler.Subspaces
import Corpus.Axler.Ch4

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets
open scoped BigOperators Classical Arta.Almanac.PolynomialFunctions
open Arta.Almanac.PolynomialFunctions (coefficientRepresentation coefficientRepresentation_spec
  polynomialCoefficient scalar_convolution)

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.

section Operators

Throughout, let V be a vector space over F.

Definition 5.1 Operator (operator)
  Define Operator = LinearMap V V.

Definition 5.2 invariant_subspace (invariant subspace)
  Let U ⊆ V.
  Let T be a linear map from V to V.
  U is invariant under T iff U is a subspace of V ∧ ∀ u ∈ U, T u ∈ U.

/-- An invariant image, with its membership proof supplied by the stated invariance. -/
def invariantImage {F : RealOrComplex} {V : Type*} [VectorSpace V F]
    (T : LinearMap V V) (U : Set V)
    (u : U) (hT : invariant_subspace U T := by assumption) :
    U :=
  ⟨T u, hT.2 u.val u.property⟩

section InvariantRestriction

Throughout, let T ∈ LinearMap V V.
Throughout, let U ⊆ V, and suppose U is a subspace of V.
Throughout, suppose U is invariant under T.

Definition restrictOp (5.2 restriction to an invariant subspace)
  Define restrictOp : LinearMap U U by
    restrictOp u = invariantImage T U u.
Proof of (additivity)
  Let u, v : U
  We have T (u + v) = T u + T v
    := LinearMap.additivity T u.val v.val
  By Subtype.ext, invariantImage T U (u + v) = invariantImage T U u + invariantImage T U v,
      as desired
    := Subtype.ext this
Proof of (homogeneity)
  Let a ∈ F and u : U
  We have T (a • u) = a • T u
    := LinearMap.homogeneity T a u.val
  By Subtype.ext, invariantImage T U (a • u) = a • invariantImage T U u, as desired
    := Subtype.ext this

Theorem restrictOp_spec
  Let u : U.
  Then restrictOp u = T u.
Proof
  Then restrictOp u = T u, as desired
    := rfl

Theorem restrictOp_unique
  Let R ∈ LinearMap U U.
  Then (∀ u : U, R u = T u) → R = restrictOp.
Proof
  Suppose ∀ u : U, R u = T u
  We claim that (∀ u : U, R u = restrictOp u)
    Let u : U
    We have R u = T u
      := ‹∀ u : U, R u = T u› u
    By Subtype.ext, R u = restrictOp u
      := Subtype.ext this
  By linear_map_ext, R = restrictOp, as desired
    := linear_map_ext this

section
attribute [eqns restrictOp_apply restrictOp_spec restrictOp_unique] restrictOp
end

end InvariantRestriction

Definition restrictOperator (restriction to an invariant subspace)
  Let T be a linear map from V to V.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is invariant under T.
  Define T |_ U, grouping as ^ does, =
    restrictOp (T := T) (U := U) ‹U is a subspace of V› ‹U is invariant under T›.

Definition 5.5 eigenvalue (eigenvalue)
  Let μ ∈ F.
  Let T be a linear map from V to V.
  μ is an eigenvalue of T iff ∃ v : V, v ≠ 0 ∧ T v = μ • v.

Theorem operator_difference_apply
  Let S and T be linear maps from V to V.
  Let v ∈ V.
  Then (S - T) v = S v - T v.
Proof
  By 1.32, -T = (-1 : F) • T
    := (neg_one_smul T).symm
  We have (S - T) v = (S + -T) v
    := rfl
  We have (S + -T) v = S v + (-T) v using 3.5
    := map_add_spec S (-T) v
  We have (-T) v = ((-1 : F) • T) v
    := by
      rw [‹-T = (-1) • T›]
  We have ((-1 : F) • T) v = (-1) • T v using map_smul
    := map_smul_spec (-1) T v
  Then (S - T) v = S v - T v, as desired using 1.32
    := by
      rw [‹(S - T) v = (S + -T) v›, ‹(S + -T) v = S v + (-T) v›,
      ‹(-T) v = ((-1) • T) v›, this, neg_one_smul]; exact rfl

Theorem shifted_operator_zero
  Let T be a linear map from V to V.
  Let μ ∈ F and v ∈ V.
  Then (T - μ • I (V := V)) v = 0 ↔ T v = μ • v.
Proof
  We have (μ • I) v = μ • I v using map_smul
    := map_smul_spec μ I v
  We have (T - μ • I (V := V)) v = T v - μ • v using operator_difference_apply and I
    := by
      rw [operator_difference_apply, this, map_id_spec v]
  By sub_eq_zero, (T - μ • I (V := V)) v = 0 ↔ T v = μ • v, as desired
    := by
      rw [this]; exact sub_eq_zero _ _

Theorem 5.7 eigenvalue_conditions (equivalent conditions to be an eigenvalue)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Then the following are equivalent:
    (a) μ is an eigenvalue of T;
    (b) ¬ ((fun v ↦ (T - μ • I (V := V)) v) is injective);
    (c) ¬ ((fun v ↦ (T - μ • I (V := V)) v) is surjective);
    (d) ¬ ((T - μ • I) is invertible).
Proof
  We claim that (μ is an eigenvalue of T ↔
      ¬ ((fun v ↦ (T - μ • I (V := V)) v) is injective))
    First suppose μ is an eigenvalue of T
      Choose v ∈ V such that v ≠ 0 ∧ T v = μ • v
        := this
      By shifted_operator_zero, (T - μ • I (V := V)) v = 0
        := (shifted_operator_zero T μ v).mpr ‹v ≠ 0 ∧ T v = μ • v›.2
      Suppose (fun v ↦ (T - μ • I (V := V)) v) is injective, and call this hinj
      By 3.10, (T - μ • I (V := V)) 0 = 0
        := linear_map_zero (T - μ • I)
      Hence (T - μ • I (V := V)) v = (T - μ • I (V := V)) 0
        := by rw [‹(T - μ • I (V := V)) v = 0›, this]
      By hinj, v = 0, a contradiction
        := hinj v 0 this
    Conversely, suppose ¬ ((fun v ↦ (T - μ • I (V := V)) v) is injective)
      Suppose not
      We claim that (∀ v ∈ null (T - μ • I (V := V)), v = 0)
        Let v ∈ null (T - μ • I (V := V))
        By shifted_operator_zero, T v = μ • v
          := (shifted_operator_zero T μ v).mp ‹v ∈ null (T - μ • I)›
        Suppose not
        Then μ is an eigenvalue of T, a contradiction
          := ⟨v, ‹v ≠ 0›, ‹T v = μ • v›⟩
      By 3.10, (T - μ • I (V := V)) 0 = 0
        := linear_map_zero (T - μ • I)
      We have null (T - μ • I (V := V)) = {0} using Arta.Almanac.Sets.equal_singleton
        := (Arta.Almanac.Sets.equal_singleton _ _).mpr
          ⟨this, ‹∀ v ∈ null (T - μ • I), v = 0›⟩
      By 3.15, (fun v ↦ (T - μ • I (V := V)) v) is injective, a contradiction
        := (injective_iff_null (T - μ • I (V := V))).mpr this
  Then (a) and (b) are equivalent
    := this
  By 3.65, (b) and (c) are equivalent
    := by rw [(invertible_injective_surjective
      ‹IsFiniteDimensional V› ‹IsFiniteDimensional V›
      rfl (T - μ • I)).2.1]
  By 3.65, (c) and (d) are equivalent
    := by rw [(invertible_injective_surjective
      ‹IsFiniteDimensional V› ‹IsFiniteDimensional V›
      rfl (T - μ • I (V := V))).1,
      (invertible_injective_surjective
      ‹IsFiniteDimensional V› ‹IsFiniteDimensional V›
      rfl (T - μ • I)).2.1]

Definition 5.8 eigenvector (eigenvector)
  Let v ∈ V.
  Let T be a linear map from V to V.
  Let μ ∈ F.
  v is an eigenvector of T with eigenvalue μ iff v ≠ 0 ∧ T v = μ • v.

Definition Eigenvector (5.8 eigenvector of an operator)
  Let v ∈ V.
  Let T be a linear map from V to V.
  v is an eigenvector of T iff
    ∃ μ : F, v is an eigenvector of T with eigenvalue μ.

Theorem scalar_times_nonzero
  Let a ∈ F and v ∈ V.
  Suppose v ≠ 0.
  Suppose a • v = 0.
  Then a = 0.
Proof
  Suppose not
  We have a ⋅ a⁻¹ = 1
    := ScalarField.multiplicative_inverse a ‹a ≠ 0›
  We have a⁻¹ ⋅ a = 1
    := by
      rw [ScalarField.multiplicative_commutativity]; exact this
  We have v = (a⁻¹ ⋅ a) • v
    := by
      rw [this, VectorSpace.multiplicative_identity]
  Hence v = a⁻¹ • (a • v)
    := by rw [← VectorSpace.scalar_associativity a⁻¹ a v]; exact this
  Hence v = 0, a contradiction using 1.31
    := by
      rw [this, ‹a • v = 0›, smul_zero]

Theorem operator_combination
  Let T be a linear map from V to V.
  Let n ∈ ℕ and a : Fin n → F and v : Fin n → V.
  Then T (∑ k, a k • v k) = ∑ k, a k • T (v k).
Proof
  By 3.10, T 0 = 0
    := linear_map_zero T
  We have T (∑ k, a k • v k) = ∑ k, T (a k • v k) using sum_map
    := sum_map Finset.univ (f := fun x ↦ T x) (fun k ↦ a k • v k)
      this T.additivity
  We claim that (∀ k, T (a k • v k) = a k • T (v k))
    Let k ∈ Fin n
    Then T (a k • v k) = a k • T (v k)
      := LinearMap.homogeneity T (a k) (v k)
  Hence T (∑ k, a k • v k) = ∑ k, a k • T (v k), as desired using sum_equal
    := by rw [‹T (∑ k, a k • v k) = ∑ k, T (a k • v k)›,
      sum_equal (S := Finset.univ) (fun k _ ↦ this k)]

section
open Arta.Almanac.Functions
open Corpus.Axler hiding Injective
Theorem 5.11 eigenvectors_linIndep (linearly independent eigenvectors)
  Let T be a linear map from V to V.
  Let m ∈ ℕ and v : Fin m → V and μ : Fin m → F.
  Suppose μ is injective.
  Suppose ∀ k, (v k) is an eigenvector of T with eigenvalue (μ k).
  Then v is linearly independent.
Proof
  Suppose not
  Define dependent_length = fun k : ℕ ↦ ∃ w : Fin k → V, ∃ ν : Fin k → F, ν is injective ∧ (∀ i, (w i) is an eigenvector of T with eigenvalue (ν i)) ∧ ¬ (w is linearly independent)
  We have ∃ k, dependent_length k
    := ⟨m, v, μ, ‹Function.Injective μ›, ‹∀ k, eigenvector (v k) T (μ k)›, ‹¬ LinIndep v›⟩
  Choose k ∈ ℕ such that dependent_length k ∧ ∀ j < k, ¬ dependent_length j
      using Arta.Almanac.Naturals.least_witness
    := Arta.Almanac.Naturals.least_witness (P := dependent_length) this
  Choose w ∈ Fin k → V such that ∃ ν : Fin k → F,
      ν is injective ∧ (∀ i, (w i) is an eigenvector of T with eigenvalue (ν i)) ∧ ¬ (w is linearly independent)
    := ‹dependent_length k ∧ ∀ j < k, ¬ dependent_length j›.1
  Choose ν ∈ Fin k → F such that
      ν is injective ∧ (∀ i, (w i) is an eigenvector of T with eigenvalue (ν i)) ∧ ¬ (w is linearly independent)
    := ‹∃ ν : Fin k → F, Function.Injective ν ∧ (∀ i, eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›
  We claim that (∀ j < k, ∀ u : Fin j → V, ∀ η : Fin j → F,
      η is injective → (∀ i, (u i) is an eigenvector of T with eigenvalue (η i)) → u is linearly independent)
    Let j < k
    Let u ∈ Fin j → V
    Let η ∈ Fin j → F
    Suppose η is injective
    Suppose ∀ i, (u i) is an eigenvector of T with eigenvalue (η i)
    Suppose not
    We have dependent_length j
      := ⟨u, η, ‹Function.Injective η›, ‹∀ i, eigenvector (u i) T (η i)›, ‹¬ LinIndep u›⟩
    Because j < k, ¬ dependent_length j, a contradiction
      := ‹dependent_length k ∧ ∀ j < k, ¬ dependent_length j›.2 j ‹j < k›
  We have ∀ j < k, ∀ u : Fin j → V, ∀ η : Fin j → F,
      η is injective → (∀ i, (u i) is an eigenvector of T with eigenvalue (η i)) → u is linearly independent,
      and call this shorter
    := this
  Choose a ∈ Fin k → F such that ¬ ((∑ i, a i • w i) = 0 → ∀ i, a i = 0)
    := Classical.not_forall.mp ‹Function.Injective ν ∧ (∀ i, eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.2.2
  We have (∑ i, a i • w i) = 0 ∧ ¬ (∀ i, a i = 0)
    := Classical.not_imp.mp this
  Choose t ∈ Fin k such that a t ≠ 0
    := Classical.not_forall.mp this.2
  We have t.val < k
    := t.isLt
  We have 0 < k
    := by
      omega
  Choose n ∈ ℕ such that k = n + 1
    := ⟨k - 1, by omega⟩
  Substituting n + 1 for k
  Define deleted_vectors = fun p : Fin (n + 1) ↦ fun i : Fin n ↦ w (p.succAbove i)
  Define deleted_values = fun p : Fin (n + 1) ↦ fun i : Fin n ↦ ν (p.succAbove i)
  Define deleted_coefficients = fun p : Fin (n + 1) ↦ fun i : Fin n ↦ a (p.succAbove i)
  We claim that (∀ p : Fin (n + 1), (deleted_values p) is injective)
    Let p ∈ Fin (n + 1)
    Let i, j ∈ Fin n
    Suppose ν (p.succAbove i) = ν (p.succAbove j)
    We have p.succAbove i = p.succAbove j
      := ‹Function.Injective ν ∧ (∀ i, eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.1 this
    By skip_index_injective, i = j
      := skip_index_injective p this
  We claim that (∀ p : Fin (n + 1), (deleted_vectors p) is linearly independent)
    Let p ∈ Fin (n + 1)
    We have (deleted_values p) is injective
      := ‹∀ p : Fin (n + 1), Function.Injective (deleted_values p)› p
    We claim that (∀ i, (deleted_vectors p i) is an eigenvector of T with eigenvalue (deleted_values p i))
      Let i ∈ Fin n
      Then (deleted_vectors p i) is an eigenvector of T with eigenvalue (deleted_values p i)
        := ‹Function.Injective ν ∧ (∀ i, eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.2.1 (p.succAbove i)
    By shorter, (deleted_vectors p) is linearly independent
      := shorter n (by omega) (deleted_vectors p) (deleted_values p)
        ‹Function.Injective (deleted_values p)› this
  We have ∀ p : Fin (n + 1), (deleted_vectors p) is linearly independent, and call this removed
    := this
  We claim that (∀ p : Fin (n + 1), a p ≠ 0)
    Let p ∈ Fin (n + 1)
    Suppose a p = 0
    We have (∑ i, a i • w i) = a p • w p + ∑ i : Fin n, a (p.succAbove i) • w (p.succAbove i)
        using sum_remove_index
      := sum_remove_index _ p
    We have (∑ i : Fin n, a (p.succAbove i) • w (p.succAbove i)) = 0 using 1.30
      := by
        rw [‹a p = 0›, zero_smul, VectorSpace.commutativity (0 : V),
        VectorSpace.additive_identity] at this; rw [← this]
        exact ‹(∑ i, a i • w i) = 0 ∧ ¬ (∀ i, a i = 0)›.1
    By removed, ∀ i : Fin n, a (p.succAbove i) = 0
      := removed p (deleted_coefficients p) this
    We consider the cases of t = p
    Case t = p
      Then a t = 0, a contradiction
        := by
          rw [this]; exact ‹a p = 0›
    Case t ≠ p
      Choose i ∈ Fin n such that p.succAbove i = t using exists_succAbove
        := exists_succAbove (i := t) this
      Then a t = 0, a contradiction
        := by
          rw [← this]; exact ‹∀ i : Fin n, a (p.succAbove i) = 0› i
  We have ∀ p : Fin (n + 1), a p ≠ 0, and call this coefficients
    := this
  We claim that 0 < n
    Suppose not
    We have n = 0
      := by
        omega
    We have (∑ i, a i • w i) = a 0 • w 0 + ∑ i : Fin n,
        a ((0 : Fin (n + 1)).succAbove i) • w ((0 : Fin (n + 1)).succAbove i), and call this singleton using sum_remove_index
      := sum_remove_index _ 0
    We claim that ∀ i : Fin n,
        a ((0 : Fin (n + 1)).succAbove i) • w ((0 : Fin (n + 1)).succAbove i) = 0
      Let i ∈ Fin n
      We have i.val < n
        := i.isLt
      We have i.val < 0
        := Nat.lt_of_lt_of_eq this ‹n = 0›
      Then a ((0 : Fin (n + 1)).succAbove i) • w ((0 : Fin (n + 1)).succAbove i) = 0
        := (Nat.not_lt_zero i.val this).elim
    By sum_equal, (∑ i : Fin n, a ((0 : Fin (n + 1)).succAbove i) • w ((0 : Fin (n + 1)).succAbove i)) =
        ∑ _i : Fin n, 0
      := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    By Arta.Almanac.FiniteSums.sum_zero, (∑ i : Fin n,
        a ((0 : Fin (n + 1)).succAbove i) • w ((0 : Fin (n + 1)).succAbove i)) = 0
      := by rw [this, Arta.Almanac.FiniteSums.sum_zero Finset.univ]
    By singleton, (∑ i, a i • w i) = a 0 • w 0
      := by rw [singleton, this, VectorSpace.additive_identity]
    We have a 0 • w 0 = 0
      := by rw [← this]; exact ‹(∑ i, a i • w i) = 0 ∧ ¬ (∀ i, a i = 0)›.1
    We have w 0 ≠ 0
      := (‹Function.Injective ν ∧ (∀ i, eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.2.1 0).1
    By scalar_times_nonzero, a 0 = 0
      := scalar_times_nonzero (a := a 0) (v := w 0) this ‹a 0 • w 0 = 0›
    But a 0 ≠ 0, a contradiction
      := coefficients 0
  Define p = Fin.last n
  Define S = T - ν p • I (V := V)
  We have S = T - ν p • I (V := V)
    := rfl
  We claim that (∀ i, S (w i) = (ν i - ν p) • w i)
    Let i ∈ Fin (n + 1)
    We have T (w i) = ν i • w i
      := (‹Function.Injective ν ∧ (∀ i, eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.2.1 i).2
    We have (ν p • I) (w i) = ν p • I (w i)
        using map_smul
      := map_smul_spec (ν p) I (w i)
    Hence (ν p • I) (w i) = ν p • w i using I
      := by rw [this, map_id_spec (w i)]
    Then S (w i) = (ν i - ν p) • w i using operator_difference_apply and scalar_sub_smul
      := by
        rw [‹S = T - ν p • I›, operator_difference_apply, this, ‹T (w i) = ν i • w i›, scalar_sub_smul]
  We have S (∑ i, a i • w i) = 0 using 3.10
    := by
      rw [‹(∑ i, a i • w i) = 0 ∧ ¬ (∀ i, a i = 0)›.1]; exact linear_map_zero S
  We have (∑ i, a i • S (w i)) = 0 using operator_combination
    := by rw [operator_combination] at this; exact this
  We claim that ∀ i : Fin (n + 1), a i • S (w i) = (a i ⋅ (ν i - ν p)) • w i
    Let i ∈ Fin (n + 1)
    Then a i • S (w i) = (a i ⋅ (ν i - ν p)) • w i
      := by rw [‹∀ i, S (w i) = (ν i - ν p) • w i›, ← VectorSpace.scalar_associativity]
  We have (∑ i, (a i ⋅ (ν i - ν p)) • w i) = 0 using sum_equal
    := by rw [← sum_equal (S := Finset.univ) (fun i _ ↦ this i)]; exact ‹(∑ i, a i • S (w i)) = 0›
  We have a p ⋅ (ν p - ν p) = 0
    := by
      ring
  We have (∑ i, (a i ⋅ (ν i - ν p)) • w i) =
      (a p ⋅ (ν p - ν p)) • w p + ∑ i : Fin n, (a (p.succAbove i) ⋅ (ν (p.succAbove i) - ν p)) • w (p.succAbove i)
      using sum_remove_index
    := sum_remove_index _ p
  We have (∑ i : Fin n, (a (p.succAbove i) ⋅ (ν (p.succAbove i) - ν p)) • w (p.succAbove i)) = 0 using 1.30
    := by
      rw [‹a p ⋅ (ν p - ν p) = 0›, zero_smul, VectorSpace.commutativity (0 : V),
      VectorSpace.additive_identity] at this; rw [← this]
      exact ‹(∑ i, (a i ⋅ (ν i - ν p)) • w i) = 0›
  Define b = fun i : Fin n ↦ a (p.succAbove i) ⋅ (ν (p.succAbove i) - ν p)
  By removed, ∀ i : Fin n, a (p.succAbove i) ⋅ (ν (p.succAbove i) - ν p) = 0
    := removed p b this
  Define i = (⟨0, ‹0 < n›⟩ : Fin n)
  We claim that ν (p.succAbove i) ≠ ν p
    Suppose ν (p.succAbove i) = ν p
    We have p.succAbove i = p
      := ‹Function.Injective ν ∧ (∀ i, eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.1 this
    But p.succAbove i ≠ p, a contradiction
      := skip_index_ne p i
  By coefficients, a (p.succAbove i) ≠ 0
    := coefficients (p.succAbove i)
  We have a (p.succAbove i) ⋅ (ν (p.succAbove i) - ν p) = 0
    := ‹∀ i : Fin n, a (p.succAbove i) ⋅ (ν (p.succAbove i) - ν p) = 0› i
  We have ν (p.succAbove i) - ν p ≠ 0 using scalar_difference_nonzero
    := scalar_difference_nonzero ‹ν (p.succAbove i) ≠ ν p›
  We have a (p.succAbove i) ⋅ (ν (p.succAbove i) - ν p) ≠ 0 using scalar_product_nonzero
    := scalar_product_nonzero ‹a (p.succAbove i) ≠ 0› this
  This is a contradiction

Theorem 5.12 eigenvalues_le_dim (operator cannot have more eigenvalues than dimension of vector space)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let m ∈ ℕ and μ : Fin m → F.
  Suppose μ is injective.
  Suppose ∀ k, (μ k) is an eigenvalue of T.
  Then m ≤ dim V.
Proof
  Choose v ∈ Fin m → V such that ∀ k, (v k) is an eigenvector of T with eigenvalue (μ k)
    := ⟨fun k ↦ (‹∀ k, eigenvalue (μ k) T› k).choose,
      fun k ↦ (‹∀ k, eigenvalue (μ k) T› k).choose_spec⟩
  By 5.11, v is linearly independent
    := eigenvectors_linIndep ‹Function.Injective μ› this
  Choose n ∈ ℕ such that ∃ w : Fin n → V, w is a basis of V using 2.31
    := exists_basis ‹IsFiniteDimensional V›
  Choose w ∈ Fin n → V such that w is a basis of V
    := ‹∃ w : Fin n → V, IsBasis w Set.univ›
  By 2.22, m ≤ n
    := length_le_length (u := v) ‹IsFiniteDimensional V›
      ‹LinIndep v› ‹IsBasis w Set.univ›.2
  By dim_eq_length, m ≤ dim V, as desired
    := by
      rw [dim_eq_length (U := Set.univ) (v := w) ‹IsBasis w Set.univ›]; exact ‹m ≤ n›

end

Definition 5.13 operatorPower (powers of an operator)
  Let T be a linear map from V to V.
  Let m ∈ ℕ.
  Define operatorPower T m = T ^ m.

Theorem opPower_zero
  Let T be a linear map from V to V.
  Then T ^ 0 = I.
Proof
  Then T ^ 0 = I, as desired
    := rfl

Theorem opPower_successor
  Let T be a linear map from V to V.
  Let n ∈ ℕ.
  Then T ^ (n + 1) = T ⋅ T ^ n.
Proof
  We use induction on n
  Case 0
    Then T ^ (0 + 1) = T ⋅ T ^ 0, as desired
      := rfl
  Case n + 1
    By the induction hypothesis, T ^ (n + 1) ⋅ T = (T ⋅ T ^ n) ⋅ T
      := congrArg (fun R ↦ R ⋅ T) ‹T ^ (n + 1) = T ⋅ T ^ n›
    Then T ^ ((n + 1) + 1) = T ⋅ T ^ (n + 1), as desired
      := this

Theorem opPower_add
  Let T be a linear map from V to V.
  Let m, n ∈ ℕ.
  Then (T ^ m) ⋅ (T ^ n) = T ^ (m + n).
Proof
  We use induction on m
  Case 0
    By 3.8, I ⋅ (T ^ n) = T ^ n
      := ((map_product_laws (U := V) (W := V) (X := V)).2.1
        (T ^ n)).2
    Then (T ^ 0) ⋅ (T ^ n) = T ^ (0 + n), as desired
      := by
        rw [opPower_zero, Nat.zero_add]; exact this
  Case m + 1
    We have (T ^ (m + 1)) ⋅ (T ^ n) =
        (T ⋅ (T ^ m)) ⋅ (T ^ n), and call this successorExpansion
      := by
        rw [opPower_successor]
    By 3.8, (T ⋅ (T ^ m)) ⋅ (T ^ n) =
        T ⋅ ((T ^ m) ⋅ (T ^ n))
      := (map_product_laws (U := V) (W := V) (X := V)).1
        T (T ^ m) (T ^ n)
    By the induction hypothesis, T ⋅ ((T ^ m) ⋅ (T ^ n)) =
        T ⋅ (T ^ (m + n))
      := by
        rw [‹(T ^ m) ⋅ (T ^ n) = T ^ (m + n)›]
    Then (T ^ (m + 1)) ⋅ (T ^ n) = T ^ ((m + 1) + n), as desired using successorExpansion
      := by
        rw [successorExpansion,
          ‹(T ⋅ (T ^ m)) ⋅ (T ^ n) =
          T ⋅ ((T ^ m) ⋅ (T ^ n))›,
          ‹T ⋅ ((T ^ m) ⋅ (T ^ n)) =
          T ⋅ (T ^ (m + n))›, ← opPower_successor,
          Nat.add_right_comm m 1 n]

Theorem opPower_one
  Let T be a linear map from V to V.
  Then T ^ 1 = T.
Proof
  Then T ^ 1 = T, as desired
    := rfl

Theorem opPower_commutes
  Let T be a linear map from V to V.
  Let n ∈ ℕ.
  Then T ⋅ (T ^ n) = (T ^ n) ⋅ T.
Proof
  By opPower_add, (T ^ 1) ⋅ (T ^ n) = T ^ (1 + n)
    := opPower_add T 1 n
  We have T ⋅ (T ^ n) = T ^ (1 + n)
    := by rw [opPower_one] at this; exact this
  By opPower_add, (T ^ n) ⋅ (T ^ 1) = T ^ (n + 1)
    := opPower_add T n 1
  We have (T ^ n) ⋅ T = T ^ (n + 1)
    := by rw [opPower_one] at this; exact this
  Then T ⋅ (T ^ n) = (T ^ n) ⋅ T, as desired
    := by rw [this, ‹T ⋅ (T ^ n) = T ^ (1 + n)›, Nat.add_comm]

Theorem monoid_power_successor
  Let T be a linear map from V to V.
  Let n ∈ ℕ.
  Then T ^ (n + 1) = T ^ n ⋅ T.
Proof
  Then T ^ (n + 1) = T ^ n ⋅ T, as desired
    := rfl

Theorem opPower_commutes_apply
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v ∈ V.
  Then T ((T ^ n) v) = (T ^ n) (T v).
Proof
  By opPower_commutes, T ⋅ (T ^ n) = (T ^ n) ⋅ T
    := opPower_commutes T n
  Then T ((T ^ n) v) = (T ^ n) (T v), as desired
    := by
      rw [← operator_composition_apply T (T ^ n) v,
        ← operator_composition_apply (T ^ n) T v, this]

Theorem opPower_eigenvector
  Let T be a linear map from V to V.
  Let v ∈ V and μ ∈ F.
  Suppose T v = μ • v.
  Let n ∈ ℕ.
  Then (T ^ n) v = μ ^ n • v.
Proof
  We use induction on n
  Case 0
    We have (T ^ 0) v = v
      := by
        rw [opPower_zero, map_id_spec]
    Then (T ^ 0) v = μ ^ 0 • v, as desired
      := by
        rw [this, scalar_power_zero, VectorSpace.multiplicative_identity]
  Case n + 1
    We have (T ^ (n + 1)) v = T ((T ^ n) v)
      := by
        rw [opPower_successor, operator_composition_apply]
    By the induction hypothesis, T ((T ^ n) v) = T (μ ^ n • v)
      := by
        rw [‹(T ^ n) v = μ ^ n • v›]
    Then T (μ ^ n • v) = μ ^ n • (μ • v)
      := by
        rw [LinearMap.homogeneity, ‹T v = μ • v›]
    Thus (T ^ (n + 1)) v = μ ^ (n + 1) • v, as desired
      := by
        rw [‹(T ^ (n + 1)) v = T ((T ^ n) v)›,
          ‹T ((T ^ n) v) = T (μ ^ n • v)›,
          ‹T (μ ^ n • v) = μ ^ n • (μ • v)›,
          ← VectorSpace.scalar_associativity, ← scalar_power_successor]

Definition 5.13(c) negativePower (negative powers of an invertible operator)
  Let T be a linear map from V to V.
  Let m ∈ ℕ.
  Define negativePower T m = ((inverse T) ^ m).

Theorem operator_polynomial_representation_unique
  Let T be a linear map from V to V.
  Let m, n ∈ ℕ and a : Fin (m + 1) → F and b : Fin (n + 1) → F.
  Suppose ∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val.
  Then (∑ i, a i • T ^ i.val) = ∑ j, b j • T ^ j.val.
Proof
  By Arta.Almanac.PolynomialFunctions.polynomial_coefficients_unique, (∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
      (∀ j : Fin (n + 1), m < j.val → b j = 0) ∧
      (∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j)
    := Arta.Almanac.PolynomialFunctions.polynomial_coefficients_unique this
  Define f = fun i : Fin (m + 1) ↦ a i • T ^ i.val
  Define g = fun j : Fin (n + 1) ↦ b j • T ^ j.val
  We claim that ∀ i : Fin (m + 1), n + 1 ≤ i.val → f i = 0
    Let i ∈ Fin (m + 1)
    Suppose n + 1 ≤ i.val
    We have n < i.val
      := by omega
    We have a i = 0
      := ‹(∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
        (∀ j : Fin (n + 1), m < j.val → b j = 0) ∧
        (∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j)›.1 i this
    By 1.30, f i = 0
      := by simp only [f, this, zero_smul]
  We claim that ∀ j : Fin (n + 1), m + 1 ≤ j.val → g j = 0
    Let j ∈ Fin (n + 1)
    Suppose m + 1 ≤ j.val
    We have m < j.val
      := by omega
    We have b j = 0
      := ‹(∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
        (∀ j : Fin (n + 1), m < j.val → b j = 0) ∧
        (∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j)›.2.1 j this
    By 1.30, g j = 0
      := by simp only [g, this, zero_smul]
  We claim that ∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → f i = g j
    Let i ∈ Fin (m + 1)
    Let j ∈ Fin (n + 1)
    Suppose i.val = j.val
    We have a i = b j
      := ‹(∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
        (∀ j : Fin (n + 1), m < j.val → b j = 0) ∧
        (∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j)›.2.2 i j this
    Then f i = g j
      := by simp only [f, g, this, ‹i.val = j.val›]
  By sum_equal_of_zero_padding, (∑ i, a i • T ^ i.val) = ∑ j, b j • T ^ j.val, as desired
    := sum_equal_of_zero_padding (f := f) (g := g)
      ‹∀ i : Fin (m + 1), n + 1 ≤ i.val → f i = 0›
      ‹∀ j : Fin (n + 1), m + 1 ≤ j.val → g j = 0› this

Definition 5.14 polynomialEvaluation (polynomial applied to an operator)
  Let p : F → F.
  Let T be a linear map from V to V.
  Define polynomialEvaluation p T =
    if p is a polynomial then
      ∑ k : Fin ((coefficientRepresentation p).1 + 1),
        polynomialCoefficient p k.val • T ^ k.val
    else 0.

Theorem polynomialEvaluation_representation
  Let p : F → F.
  Let T be a linear map from V to V.
  Suppose p is a polynomial.
  Then polynomialEvaluation p T = ∑ k, (coefficientRepresentation p).2 k • T ^ k.val.
Proof
  By coefficientRepresentation_spec,
      ∀ z : F, p z = ∑ k, (coefficientRepresentation p).2 k ⋅ z ^ k.val
    := coefficientRepresentation_spec ‹PolynomialFunction p›
  We claim that ∀ k : Fin ((coefficientRepresentation p).1 + 1),
      polynomialCoefficient p k.val • T ^ k.val =
        (coefficientRepresentation p).2 k • T ^ k.val
    Let k ∈ Fin ((coefficientRepresentation p).1 + 1)
    By Arta.Almanac.PolynomialFunctions.represented_polynomial_coefficient,
        polynomialCoefficient p k.val = (coefficientRepresentation p).2 k
      := Arta.Almanac.PolynomialFunctions.represented_polynomial_coefficient
        ‹∀ z : F, p z = ∑ k, (coefficientRepresentation p).2 k ⋅ z ^ k.val› k
    Then polynomialCoefficient p k.val • T ^ k.val =
        (coefficientRepresentation p).2 k • T ^ k.val
      := by rw [this]
  Then polynomialEvaluation p T = ∑ k, (coefficientRepresentation p).2 k • T ^ k.val,
      as desired using polynomialEvaluation and sum_equal
    := by
      rw [polynomialEvaluation, ite_eq_left ‹PolynomialFunction p›]
      exact sum_equal (S := Finset.univ) (fun k _ ↦ this k)

Theorem polynomialEvaluation_spec
  Let p : F → F.
  Let T be a linear map from V to V.
  Then (p is a polynomial) → ∀ m : ℕ, ∀ a : Fin (m + 1) → F,
      (∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val) →
      polynomialEvaluation p T = ∑ k, a k • T ^ k.val.
Proof
  Suppose p is a polynomial
  Let m ∈ ℕ and a : Fin (m + 1) → F
  Suppose ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
  By coefficientRepresentation_spec,
      ∀ z : F, p z = ∑ k, (coefficientRepresentation p).2 k ⋅ z ^ k.val
    := coefficientRepresentation_spec ‹PolynomialFunction p›
  We claim that ∀ z : F, (∑ k, (coefficientRepresentation p).2 k ⋅ z ^ k.val) =
      ∑ k, a k ⋅ z ^ k.val
    Let z ∈ F
    Then (∑ k, (coefficientRepresentation p).2 k ⋅ z ^ k.val) = ∑ k, a k ⋅ z ^ k.val
      := by rw [← ‹∀ z : F, p z = ∑ k, (coefficientRepresentation p).2 k ⋅ z ^ k.val› z,
        ‹∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val› z]
  By operator_polynomial_representation_unique,
      (∑ k, (coefficientRepresentation p).2 k • T ^ k.val) = ∑ k, a k • T ^ k.val
    := operator_polynomial_representation_unique T this
  Then polynomialEvaluation p T = ∑ k, a k • T ^ k.val
      using polynomialEvaluation_representation
    := by rw [polynomialEvaluation_representation T ‹PolynomialFunction p›, this]

attribute [application_domain PolynomialFunction [0]] polynomialEvaluation
arta_application polynomialEvaluation "polynomial functions to operators"

Throughout, we apply polynomial functions to operators.

Theorem polynomialEvaluation_congr
  Let p, q : F → F.
  Let T be a linear map from V to V.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Suppose p = q.
  Then p(T) = q(T).
Proof
  Substituting p for q
    := ‹p = q›
  Then p(T) = p(T), as desired
    := rfl

Theorem operator_sum_apply
  Let n ∈ ℕ and S : Fin n → LinearMap V V.
  Let v ∈ V.
  Then (∑ i, S i) v = ∑ i, S i v.
Proof
  We have (0 : LinearMap V V) v = 0 using map_zero
    := map_zero_spec v
  We claim that ∀ R Q : LinearMap V V, (R + Q) v = R v + Q v
    Let R, Q ∈ LinearMap V V
    Then (R + Q) v = R v + Q v using map_add
      := map_add_spec R Q v
  By sum_map, (∑ i, S i) v = ∑ i, S i v, as desired
    := sum_map Finset.univ (f := fun R : LinearMap V V ↦ R v) S
      ‹(0 : LinearMap V V) v = 0› this

@[junk_condition]
Theorem represented_function_polynomial
  Let p : F → F.
  Let m ∈ ℕ and a : Fin (m + 1) → F.
  Suppose ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val.
  Then p is a polynomial.
Proof
  Then p is a polynomial, as desired
    := ⟨m, a, this⟩

Theorem polyApply_apply
  Let p : F → F.
  Let T be a linear map from V to V.
  Let m ∈ ℕ and a : Fin (m + 1) → F.
  Suppose ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val.
  Let v ∈ V.
  Then p(T) v = ∑ k, a k • (T ^ k.val) v.
Proof
  We have p is a polynomial
    := ⟨m, a, ‹∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val›⟩
  We have p(T) = ∑ k, a k • T ^ k.val using polynomialEvaluation_spec
    := (polynomialEvaluation_spec p T) this m a ‹∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val›
  We have p(T) v = ∑ k, (a k • T ^ k.val) v using operator_sum_apply
    := by rw [this, operator_sum_apply]
  We claim that ∀ k : Fin (m + 1), (a k • T ^ k.val) v = a k • (T ^ k.val) v
    Let k ∈ Fin (m + 1)
    Then (a k • T ^ k.val) v = a k • (T ^ k.val) v using map_smul
      := map_smul_spec (a k) (T ^ k.val) v
  By sum_equal, p(T) v = ∑ k, a k • (T ^ k.val) v, as desired
    := by rw [‹p(T) v = ∑ k, (a k • T ^ k.val) v›,
      sum_equal (S := Finset.univ) (fun k _ ↦ this k)]

end Operators

Throughout, we apply polynomial functions to operators.

Definition 5.16 polynomial_product (product of polynomials)
  Let p, q : F → F.
  Define polynomial_product p q = fun z ↦ p z ⋅ q z.

Theorem vector_convolution
  Let V be a vector space over F.
  Let m, n ∈ ℕ and a : Fin (m + 1) → F and b : Fin (n + 1) → F.
  Let κ : (Fin (m + 1) × Fin (n + 1)) → Fin (m + n + 1).
  Suppose ∀ ij, (κ ij).val = ij.1.val + ij.2.val.
  Let v : ℕ → V.
  Then (∑ k, (∑ ij ∈ Finset.univ.filter (fun ij ↦ κ ij = k), a ij.1 ⋅ b ij.2) • v k.val) =
    ∑ i, ∑ j, (a i ⋅ b j) • v (i.val + j.val).
Proof
  Define d = fun ij : Fin (m + 1) × Fin (n + 1) ↦ a ij.1 ⋅ b ij.2
  Define h = fun k : Fin (m + n + 1) ↦ fun r : F ↦ r • v k.val
  We have ∀ k r, h k r = r • v k.val
    := fun _ _ ↦ rfl
  We claim that (∀ k : Fin (m + n + 1), h k 0 = 0)
    Let k ∈ Fin (m + n + 1)
    Then h k 0 = 0
      := by
        rw [‹∀ k r, h k r = r • v k.val›, zero_smul]
  We claim that (∀ k : Fin (m + n + 1), ∀ r s : F, h k (r + s) = h k r + h k s)
    Let k ∈ Fin (m + n + 1)
    Let r, s ∈ F
    Then h k (r + s) = h k r + h k s
      := by
        simp only [‹∀ k r, h k r = r • v k.val›, VectorSpace.distributivity_over_scalars]
  By sum_mapped_fibers, (∑ k, (∑ ij ∈ Finset.univ.filter (fun ij ↦ κ ij = k), a ij.1 ⋅ b ij.2) • v k.val) =
      ∑ ij : Fin (m + 1) × Fin (n + 1), (a ij.1 ⋅ b ij.2) • v (κ ij).val,
      and call this hfibers
    := sum_mapped_fibers Finset.univ κ d
      ‹∀ k : Fin (m + n + 1), h k 0 = 0› this
  We claim that (∀ ij : Fin (m + 1) × Fin (n + 1),
      (a ij.1 ⋅ b ij.2) • v (κ ij).val = (a ij.1 ⋅ b ij.2) • v (ij.1.val + ij.2.val))
    Let ij ∈ Fin (m + 1) × Fin (n + 1)
    Because (∀ pq, (κ pq).val = pq.1.val + pq.2.val), (a ij.1 ⋅ b ij.2) • v (κ ij).val = (a ij.1 ⋅ b ij.2) • v (ij.1.val + ij.2.val)
      := by
        rw [‹∀ ij, (κ ij).val = ij.1.val + ij.2.val› ij]
  By sum_equal, (∑ ij : Fin (m + 1) × Fin (n + 1), (a ij.1 ⋅ b ij.2) • v (κ ij).val) =
      ∑ ij : Fin (m + 1) × Fin (n + 1), (a ij.1 ⋅ b ij.2) • v (ij.1.val + ij.2.val),
      and call this hequal
    := sum_equal (S := Finset.univ) (fun ij _ ↦ this ij)
  By sum_over_product, (∑ ij : Fin (m + 1) × Fin (n + 1),
      (a ij.1 ⋅ b ij.2) • v (ij.1.val + ij.2.val)) =
      ∑ i, ∑ j, (a i ⋅ b j) • v (i.val + j.val)
    := sum_over_product _
  Then the desired result holds using hfibers and hequal
    := by rw [hfibers, hequal, this]

@[junk_condition]
Theorem polynomial_product_polynomial (5.16 the product of polynomials is a polynomial)
  Let p, q : F → F.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Then (p ⋅ q) is a polynomial.
Proof
  Then (p ⋅ q) is a polynomial
    := Arta.Almanac.PolynomialFunctions.polynomial_product_polynomial
      ‹PolynomialFunction p› ‹PolynomialFunction q›

section PolynomialOperators

Throughout, let V be a vector space over F.

Theorem polynomial_operator_product_expansion
  Let p, q : F → F.
  Let T be a linear map from V to V.
  Let m, n ∈ ℕ and a : Fin (m + 1) → F and b : Fin (n + 1) → F.
  Suppose ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val.
  Suppose ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val.
  Let v ∈ V.
  Then p(T) (q(T) v) = ∑ i, ∑ j, (a i ⋅ b j) • (T ^ (i.val + j.val)) v.
Proof
  By polyApply_apply, p(T) (q(T) v) =
      ∑ i, a i • (T ^ i.val) (q(T) v), and call this houter
    := polyApply_apply (T := T) ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› (v := q(T) v)
  By polyApply_apply, q(T) v = ∑ j, b j • (T ^ j.val) v
    := polyApply_apply (p := q) (T := T) (a := b) ‹∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val› (v := v)
  We claim that (∀ i : Fin (m + 1), a i • (T ^ i.val) (q(T) v) =
      ∑ j, (a i ⋅ b j) • (T ^ (i.val + j.val)) v)
    Let i ∈ Fin (m + 1)
    We have (T ^ i.val) (q(T) v) =
        (T ^ i.val) (∑ j, b j • (T ^ j.val) v)
      := by
        rw [‹q(T) v = ∑ j, b j • (T ^ j.val) v›]
    By operator_combination, (T ^ i.val) (q(T) v) =
        ∑ j, b j • (T ^ i.val) ((T ^ j.val) v), and call this hinner
      := by rw [this]; exact operator_combination (T := T ^ i.val) (a := b) (v := _)
    We claim that (∀ j : Fin (n + 1),
        a i • (b j • (T ^ i.val) ((T ^ j.val) v)) =
        (a i ⋅ b j) • (T ^ (i.val + j.val)) v)
      Let j ∈ Fin (n + 1)
      By opPower_add, (T ^ i.val) ((T ^ j.val) v) = (T ^ (i.val + j.val)) v
        := by
          rw [← operator_composition_apply, opPower_add]
      Then a i • (b j • (T ^ i.val) ((T ^ j.val) v)) =
          (a i ⋅ b j) • (T ^ (i.val + j.val)) v
        := by
          rw [this, ← VectorSpace.scalar_associativity]
    By sum_equal, (∑ j, a i • (b j • (T ^ i.val) ((T ^ j.val) v))) =
        ∑ j, (a i ⋅ b j) • (T ^ (i.val + j.val)) v, and call this hterms
      := sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    Define scaling = fun w : V ↦ a i • w
    By 1.31, a i • (0 : V) = 0
      := smul_zero (a i)
    We have a i • (∑ j, b j • (T ^ i.val) ((T ^ j.val) v)) =
        ∑ j, a i • (b j • (T ^ i.val) ((T ^ j.val) v)) using sum_map
      := sum_map Finset.univ (f := scaling) _ this
        (fun x y ↦ VectorSpace.distributivity_over_vectors (a i) x y)
    Then a i • (T ^ i.val) (q(T) v) =
        ∑ j, (a i ⋅ b j) • (T ^ (i.val + j.val)) v using hinner and hterms
      := by
        rw [hinner, this, hterms]
  Then the desired result holds using houter and sum_equal
    := by rw [houter, sum_equal (S := Finset.univ) (fun i _ ↦ this i)]

Theorem polyApply_product
  Let p, q : F → F.
  Let T be a linear map from V to V.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Then (p ⋅ q)(T) = (p(T)) ⋅ (q(T)).
Proof
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹PolynomialFunction p›
  Choose a ∈ Fin (m + 1) → F such that ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›
  Choose n ∈ ℕ such that ∃ b : Fin (n + 1) → F, ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val
    := ‹PolynomialFunction q›
  Choose b ∈ Fin (n + 1) → F such that ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val
    := ‹∃ b : Fin (n + 1) → F, ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›
  We claim that (∀ ij : Fin (m + 1) × Fin (n + 1), ij.1.val + ij.2.val < m + n + 1)
    Let ij ∈ Fin (m + 1) × Fin (n + 1)
    We have ij.1.val < m + 1 ∧ ij.2.val < n + 1
      := ⟨ij.1.isLt, ij.2.isLt⟩
    Then ij.1.val + ij.2.val < m + n + 1
      := by
        omega
  Choose κ ∈ (Fin (m + 1) × Fin (n + 1)) → Fin (m + n + 1) such that
      ∀ ij, (κ ij).val = ij.1.val + ij.2.val
    := ⟨fun ij ↦ ⟨ij.1.val + ij.2.val, this ij⟩, fun _ ↦ rfl⟩
  Define c = fun k : Fin (m + n + 1) ↦
    ∑ ij ∈ Finset.univ.filter (fun ij ↦ κ ij = k), a ij.1 ⋅ b ij.2
  We claim that (∀ z : F, (p ⋅ q) z = ∑ k, c k ⋅ z ^ k.val)
    Let z ∈ F
    By scalar_convolution, (∑ k, c k ⋅ z ^ k.val) =
        (∑ i, a i ⋅ z ^ i.val) ⋅ (∑ j, b j ⋅ z ^ j.val)
      := scalar_convolution (a := a) (b := b) ‹∀ ij, (κ ij).val = ij.1.val + ij.2.val› (z := z)
    Then (p ⋅ q) z = ∑ k, c k ⋅ z ^ k.val
      := by
        rw [this, ← ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z,
          ← ‹∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val› z]
        exact rfl
  We claim that (∀ v : V, (p ⋅ q)(T) v =
      ((p(T)) ⋅ (q(T))) v)
    Let v ∈ V
    By polyApply_apply, (p ⋅ q)(T) v = ∑ k, c k • (T ^ k.val) v,
        and call this hvalue
      := polyApply_apply (p := p ⋅ q) (T := T) (a := c) ‹∀ z : F, (p ⋅ q) z = ∑ k, c k ⋅ z ^ k.val› (v := v)
    Define powers = fun k : ℕ ↦ (T ^ k) v
    By vector_convolution, (∑ k, c k • (T ^ k.val) v) =
        ∑ i, ∑ j, (a i ⋅ b j) • (T ^ (i.val + j.val)) v, and call this hconvolution
      := vector_convolution (a := a) (b := b) ‹∀ ij, (κ ij).val = ij.1.val + ij.2.val› (v := powers)
    By polynomial_operator_product_expansion, p(T) (q(T) v) =
        ∑ i, ∑ j, (a i ⋅ b j) • (T ^ (i.val + j.val)) v, and call this hproduct
      := polynomial_operator_product_expansion (T := T)
        ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› ‹∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val› v
    Then (p ⋅ q)(T) v =
        ((p(T)) ⋅ (q(T))) v using hvalue, hconvolution and hproduct
      := by
        rw [operator_composition_apply, hvalue, hconvolution, hproduct]
  By linear_map_ext, the desired result holds
    := linear_map_ext this

Theorem 5.17 polyApply_mul (multiplicative properties)
  Let p, q : F → F.
  Let T be a linear map from V to V.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Then the following hold:
    (a) (p ⋅ q)(T) = p(T) ⋅ q(T);
    (b) p(T) ⋅ q(T) = q(T) ⋅ p(T).
Proof
  We claim that p ⋅ q = q ⋅ p
    We claim that (∀ z : F, (p ⋅ q) z = (q ⋅ p) z)
      Let z ∈ F
      Then (p ⋅ q) z = (q ⋅ p) z
        := ScalarField.multiplicative_commutativity (p z) (q z)
    Then p ⋅ q = q ⋅ p
      := funext this
  By polyApply_product, (p ⋅ q)(T) = p(T) ⋅ q(T)
    := polyApply_product (T := T) ‹PolynomialFunction p› ‹PolynomialFunction q›
  We have p(T) ⋅ q(T) = (p ⋅ q)(T)
    := this.symm
  By polynomial_product_polynomial, (p ⋅ q) is a polynomial
    := polynomial_product_polynomial ‹PolynomialFunction p› ‹PolynomialFunction q›
  By polynomial_product_polynomial, (q ⋅ p) is a polynomial
    := polynomial_product_polynomial ‹PolynomialFunction q› ‹PolynomialFunction p›
  By polynomialEvaluation_congr, (p ⋅ q)(T) = (q ⋅ p)(T)
    := polynomialEvaluation_congr T ‹PolynomialFunction (p ⋅ q)›
      ‹PolynomialFunction (q ⋅ p)› ‹p ⋅ q = q ⋅ p›
  Then p(T) ⋅ q(T) = (q ⋅ p)(T)
    := by rw [‹p(T) ⋅ q(T) = (p ⋅ q)(T)›, this]
  By polyApply_product, p(T) ⋅ q(T) = q(T) ⋅ p(T), as desired
    := by rw [this, polyApply_product (p := q) (q := p) (T := T) ‹PolynomialFunction q› ‹PolynomialFunction p›]

Theorem polyApply_commutes_apply
  Let T be a linear map from V to V.
  Let p : F → F.
  Suppose p is a polynomial.
  Let v ∈ V.
  Then T (p(T) v) = p(T) (T v).
Proof
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := ‹PolynomialFunction p›
  Choose a ∈ Fin (m + 1) → F such that ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := this
  By polyApply_apply, p(T) (T v) = ∑ k, a k • (T ^ k.val) (T v)
    := polyApply_apply T this (T v)
  We have T (p(T) v) = ∑ k, a k • T ((T ^ k.val) v)
      using polyApply_apply and operator_combination
    := by
      rw [polyApply_apply T ‹∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val› v, operator_combination]
  We claim that ∀ k : Fin (m + 1), a k • T ((T ^ k.val) v) = a k • (T ^ k.val) (T v)
    Let k ∈ Fin (m + 1)
    By opPower_commutes_apply, a k • T ((T ^ k.val) v) = a k • (T ^ k.val) (T v)
      := by rw [opPower_commutes_apply T k.val v]
  By sum_equal, T (p(T) v) = p(T) (T v), as desired
    := by rw [‹T (p(T) v) = ∑ k, a k • T ((T ^ k.val) v)›,
      sum_equal (S := Finset.univ) (fun k _ ↦ this k),
      ‹p(T) (T v) = ∑ k, a k • (T ^ k.val) (T v)›]

Theorem 5.18 null_range_invariant (null space and range of p(T) are invariant under T)
  Let T be a linear map from V to V.
  Let p : F → F.
  Suppose p is a polynomial.
  Then (null (p(T))) is invariant under T ∧ (range (p(T))) is invariant under T.
Proof
  We claim that (null (p(T))) is invariant under T
    By 3.13, (null (p(T))) is a subspace of V
      := null_subspace (p(T))
    We claim that ∀ u ∈ null (p(T)), T u ∈ null (p(T))
      Let u ∈ V
      Suppose u ∈ null (p(T))
      We have p(T) u = 0
        := this
      By polyApply_commutes_apply, p(T) (T u) = T (p(T) u)
        := (polyApply_commutes_apply T ‹PolynomialFunction p› u).symm
      By 3.10, p(T) (T u) = 0
        := by
          rw [this, ‹p(T) u = 0›]; exact linear_map_zero T
      Then T u ∈ null (p(T))
        := this
    Then (null (p(T))) is invariant under T
      := ⟨‹Subspace (null (p(T)))›, this⟩
  It suffices to show (range (p(T))) is invariant under T
    := fun h ↦ ⟨‹invariant_subspace (null (p(T))) T›, h⟩
  By 3.18, (range (p(T))) is a subspace of V
    := range_subspace (p(T))
  We claim that ∀ u ∈ range (p(T)), T u ∈ range (p(T))
    Let u ∈ V
    Suppose u ∈ range (p(T))
    Choose w ∈ V such that p(T) w = u
      := this
    By polyApply_commutes_apply, p(T) (T w) = T u
      := by
        rw [← polyApply_commutes_apply T ‹PolynomialFunction p› w, this]
    Then T u ∈ range (p(T))
      := ⟨T w, this⟩
  Then (range (p(T))) is invariant under T, as desired
    := ⟨‹Subspace (range (p(T)))›, this⟩

Theorem opPower_restrict_apply
  Let T be a linear map from V to V.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is invariant under T.
  Let n ∈ ℕ and u : U.
  Then ((T|_U) ^ n) u = (T ^ n) u.
Proof
  We use induction on n
  Case 0
    Then ((T|_U) ^ 0) u = (T ^ 0) u, as desired
      := by rw [opPower_zero, opPower_zero, map_id_spec, map_id_spec]
  Case n + 1
    We have ((T|_U) ^ (n + 1)) u =
        ((T|_U) (((T|_U) ^ n) u) : V),
        and call this successorExpansion
      := by rw [opPower_successor, operator_composition_apply]
    By restrictOp_spec, (T|_U) (((T|_U) ^ n) u) =
        T (((T|_U) ^ n) u)
      := restrictOp_spec T U ‹Subspace U› ‹invariant_subspace U T› (((T|_U) ^ n) u)
    By the induction hypothesis, T (((T|_U) ^ n) u) = T ((T ^ n) u)
      := congrArg T ‹(((T|_U) ^ n) u : V) = (T ^ n) u›
    Then ((T|_U) ^ (n + 1)) u = (T ^ (n + 1)) u, as desired using successorExpansion
      := by
        rw [successorExpansion,
          ‹(T|_U) (((T|_U) ^ n) u) =
          T (((T|_U) ^ n) u)›, this, opPower_successor, operator_composition_apply]

Theorem polyApply_restrict_apply
  Let T be a linear map from V to V.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is invariant under T.
  Let p : F → F.
  Suppose p is a polynomial.
  Let u : U.
  Then p(T|_U) u = p(T) u.
Proof
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := ‹PolynomialFunction p›
  Choose a ∈ Fin (m + 1) → F such that ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := this
  By polyApply_apply, p(T|_U) u = ∑ k, a k • ((T|_U) ^ k.val) u
    := polyApply_apply (T|_U) this u
  We have (p(T|_U) u : V) =
      (∑ k, a k • ((T|_U) ^ k.val) u : U).val
    := congrArg Subtype.val this
  We have (p(T|_U) u : V) =
      ∑ k, a k • (((T|_U) ^ k.val) u : V) using subspace_combination_coe
    := by rw [this]; exact subspace_combination_coe ‹Subspace U› _ a
  We claim that ∀ k : Fin (m + 1), a k • ((T|_U) ^ k.val) u = a k • (T ^ k.val) u
    Let k ∈ Fin (m + 1)
    By opPower_restrict_apply, a k • ((T|_U) ^ k.val) u = a k • (T ^ k.val) u
      := by rw [opPower_restrict_apply ‹Subspace U› ‹invariant_subspace U T› k.val u]
  By sum_equal, p(T|_U) u = ∑ k, a k • (T ^ k.val) u
    := by rw [‹p(T|_U) u =
      ∑ k, a k • (((T|_U) ^ k.val) u : V)›,
      sum_equal (S := Finset.univ) (fun k _ ↦ this k)]
  By polyApply_apply, p(T|_U) u = p(T) u, as desired
    := by rw [this, polyApply_apply T ‹∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val› u]

end PolynomialOperators

end Corpus.Axler
