import Corpus.Axler.Lists
import Corpus.Axler.Identifications
import ArtaReader.Almanac.IntegerArithmetic
import ArtaReader.Almanac.PolynomialFunctions.FromRootBound


open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open Arta.Almanac.FiniteSets
open Arta.Almanac.Sets
open scoped BigOperators Classical Arta.Almanac.PolynomialFunctions

open scoped Arta.Almanac.Degrees

open Arta.Almanac.Identifications
open Arta.Almanac.PolynomialFunctions (zero_polynomial_coefficients_of_root_bound
  polynomial_coefficients_unique_of_zero_coefficients hasDegree_ne_zero_of_zero_coefficients
  hasDegree_unique_of_coefficients_unique)

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.
section Vectors

Throughout, let V be a vector space over F.

Definition 2.2 LinearCombination (linear combination)
  Let u ∈ V and m ∈ ℕ and v : Fin m → V.
  u is a linear combination of v iff
    ∃ a : Fin m → F, u = ∑ k, a k • v k.

Definition 2.4 span (span)
  Let m ∈ ℕ and v : Fin m → V.
  Define span v = {u : V | u is a linear combination of v}.

Theorem 2.6 span_smallest (span is the smallest containing subspace)
  Let m ∈ ℕ and v : Fin m → V.
  Then (span v) is a subspace of V ∧ (∀ k, v k ∈ span v) ∧
    (for all U ⊆ V such that U is a subspace of V,
      (∀ k, v k ∈ U) → span v ⊆ U).
Proof
  We claim that 0 ∈ span v
    We claim that for all k ∈ Fin m, 0 • v k = 0
      Let k ∈ Fin m
      By 1.30, 0 • v k = 0
        := zero_smul (v k)
    We have 0 = ∑ k, 0 • v k using sum_zero and sum_equal
      := by rw [sum_equal (S := Finset.univ) (f := fun k ↦ (0 : F) • v k)
        (g := fun _ ↦ (0 : V)) (fun k _ ↦ this k), sum_zero (A := V) Finset.univ]
    Then 0 ∈ span v
      := ⟨fun _ ↦ 0, this⟩
  We claim that for all u, w ∈ span v, u + w ∈ span v
    Let u, w ∈ span v
    Choose a : Fin m → F such that u = ∑ k, a k • v k
      := ‹u ∈ span v›
    Choose c : Fin m → F such that w = ∑ k, c k • v k
      := ‹w ∈ span v›
    We claim that for all k ∈ Fin m,
        (a k + c k) • v k = a k • v k + c k • v k
      Let k ∈ Fin m
      Then (a k + c k) • v k = a k • v k + c k • v k
        := VectorSpace.distributivity_over_scalars (a k) (c k) (v k)
    We have u + w = ∑ k, (a k + c k) • v k using sum_add_distrib and sum_equal
      := by
        rw [‹u = ∑ k, a k • v k›, ‹w = ∑ k, c k • v k›, ← sum_add_distrib]
        exact sum_equal (S := Finset.univ) (fun k _ ↦
          (this k).symm)
    Then u + w ∈ span v
      := ⟨fun k ↦ a k + c k, this⟩
  We claim that (∀ b : F, ∀ u ∈ span v, b • u ∈ span v)
    Let b ∈ F
    Let u ∈ span v
    Choose a : Fin m → F such that u = ∑ k, a k • v k
      := ‹u ∈ span v›
    By 1.31, b • (0 : V) = 0
      := smul_zero b
    We claim that for all k ∈ Fin m, b • (a k • v k) = (b ⋅ a k) • v k
      Let k ∈ Fin m
      Then b • (a k • v k) = (b ⋅ a k) • v k
        := (VectorSpace.scalar_associativity b (a k) (v k)).symm
    We have b • u = ∑ k, (b ⋅ a k) • v k using sum_map and sum_equal
      := by
        rw [‹u = ∑ k, a k • v k›,
          sum_map Finset.univ (f := fun u ↦ b • u) _ ‹b • (0 : V) = 0›
            (fun x y ↦ VectorSpace.distributivity_over_vectors b x y)]
        exact sum_equal (S := Finset.univ) (fun k _ ↦
          this k)
    Then b • u ∈ span v
      := ⟨fun k ↦ b ⋅ a k, this⟩
  Thus (span v) is a subspace of V using 1.34
    := (subspace_iff (span v)).mpr ⟨‹0 ∈ span v›,
      ‹∀ u ∈ span v, ∀ w ∈ span v, u + w ∈ span v›, this⟩
  We claim that for all k ∈ Fin m, v k ∈ span v
    Let k ∈ Fin m
    Define a = fun j : Fin m ↦ if j = k then (1 : F) else 0
    We claim that for all j ∈ Fin m,
        a j • v j = if j = k then v k else 0
      Let j ∈ Fin m
      We consider the cases of j = k
      Case j = k
        Then a j • v j = v k
          := by simp only [a, this, ite_true, VectorSpace.multiplicative_identity]
      Case j ≠ k
        Then a j • v j = 0 using zero_smul
          := by simp only [a, ite_eq_right this, zero_smul]
    We have v k = ∑ j, a j • v j using sum_single and sum_equal
      := by rw [sum_equal (S := Finset.univ) (fun j _ ↦ this j), sum_single k (v k)]
    Then v k ∈ span v
      := ⟨a, this⟩
  We claim that for all U ⊆ V such that U is a subspace of V,
      (∀ k, v k ∈ U) → span v ⊆ U
    Let U : Set V
    Suppose U is a subspace of V
    Suppose ∀ k, v k ∈ U
    Let u ∈ span v
    Choose a : Fin m → F such that u = ∑ k, a k • v k
      := ‹u ∈ span v›
    We claim that for all k ∈ Fin m, a k • v k ∈ U
      Let k ∈ Fin m
      We have v k ∈ U
        := ‹∀ k, v k ∈ U› k
      By 1.34, for all t ∈ F and y ∈ U, t • y ∈ U
        := ((subspace_iff U).mp ‹Subspace U›).2.2
      Hence a k • v k ∈ U
        := this (a k) (v k) ‹v k ∈ U›
    By subspace_sum, ∑ k, a k • v k ∈ U
      := subspace_sum (w := fun k ↦ a k • v k) ‹Subspace U› this
    Hence u ∈ U
      := by rw [‹u = ∑ k, a k • v k›]; exact this
  Thus (span v) is a subspace of V ∧ (∀ k, v k ∈ span v) ∧
    (for all U ⊆ V such that U is a subspace of V,
      (∀ k, v k ∈ U) → span v ⊆ U), as desired
    := ⟨‹Subspace (span v)›, ‹∀ k, v k ∈ span v›, this⟩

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

Theorem scalar_sub_smul
  Let a, b ∈ F and x ∈ V.
  Then (a - b) • x = a • x - b • x.
Proof
  We have a - b = a + (-b)
    := by ring
  Hence (a - b) • x = a • x + (-b) • x
    := by rw [this]; exact VectorSpace.distributivity_over_scalars a (-b) x
  By scalar_neg_smul, (a - b) • x = a • x - b • x, as desired
    := by rw [this, scalar_neg_smul]; exact rfl

Theorem combination_neg
  Let n ∈ ℕ and v : Fin n → V and a : Fin n → F.
  Then ∑ k, (-a k) • v k = -(∑ k, a k • v k).
Proof
  We claim that for all k ∈ Fin n,
      (-a k) • v k = (-1) • (a k • v k)
    Let k ∈ Fin n
    We have -a k = (-1) ⋅ a k
      := by ring
    Hence (-a k) • v k = ((-1) ⋅ a k) • v k
      := congrArg (fun b : F ↦ b • v k) this
    Hence (-a k) • v k = (-1) • (a k • v k)
      := by rw [this]; exact VectorSpace.scalar_associativity (-1) (a k) (v k)
  We have ∑ k, (-a k) • v k = ∑ k, (-1) • (a k • v k) using sum_equal
    := sum_equal (S := Finset.univ) (fun k _ ↦ this k)
  By 1.31, (-1) • (0 : V) = 0
    := smul_zero (-1)
  We have (-1) • (∑ k, a k • v k) = ∑ k, (-1) • (a k • v k) using sum_map
    := sum_map Finset.univ (f := fun x ↦ (-1 : F) • x) (fun k ↦ a k • v k)
      this (fun x y ↦ VectorSpace.distributivity_over_vectors (-1) x y)
  By 1.32, ∑ k, (-a k) • v k = -(∑ k, a k • v k), as desired
    := by rw [‹∑ k, (-a k) • v k = ∑ k, (-1) • (a k • v k)›, ← this,
      neg_one_smul]

Definition 2.7 Spans (spans)
  Let m ∈ ℕ and v : Fin m → V and U ⊆ V.
  v spans U iff span v = U.

Definition 2.9 IsFiniteDimensional (finite-dimensional vector space)
  Let U ⊆ V.
  U is finite-dimensional iff
    ∃ m : ℕ, ∃ v : Fin m → V, v spans U.

end Vectors

Definition 2.10 PolynomialFunction (polynomial)
  Let p : F → F.
  p is a polynomial iff
    ∃ m : ℕ, ∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val.

Definition 2.10(b) polynomials (𝒫(𝐅))
  Define polynomials = {p : F → F | p is a polynomial}.

-- LADR 2.11, lines 1952 and 1955: "degree −∞" and "−∞ < 𝑚".
Throughout, we think of ℕ as an ordered submonoid of ℕ ∪ {-∞}.

Definition 2.11 HasDegree (degree of a polynomial)
  Let p : F → F and m ∈ ℕ.
  p has degree m iff
    ∃ a : Fin (m + 1) → F,
      a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val.

section Degree

Theorem 4.8 Deferred.polynomial_zeros_bound (degree m implies at most m zeros) (cited: Axler2024, Theorem 4.8)
  Let K be ℝ or ℂ.
  Let m ∈ ℕ.
  Suppose 0 < m.
  Let p ∈ polynomials (F := K).
  Suppose p has degree m.
  Then ∃ S : Finset K, (∀ z : K, z ∈ S ↔ p z = 0) ∧ S.card ≤ m.

open Deferred

Theorem zero_polynomial_coefficients (a consequence of 4.8: an identically zero polynomial has zero coefficients)
  Let m ∈ ℕ and a : Fin (m + 1) → F.
  Suppose ∀ z : F, (∑ j, a j ⋅ z ^ j.val) = 0.
  Then ∀ j, a j = 0.
Proof
  We claim that ∀ k : ℕ, 0 < k → ∀ p : F → F, p has degree k →
      ∃ S : Finset F, (∀ z : F, z ∈ S ↔ p z = 0) ∧ S.card ≤ k
    Let k ∈ ℕ
    Suppose 0 < k
    Let p : F → F
    Suppose p has degree k
    Choose b : Fin (k + 1) → F such that
        b (Fin.last k) ≠ 0 ∧ ∀ z : F, p z = ∑ j, b j ⋅ z ^ j.val
      := this
    We have p is a polynomial
      := ⟨k, b, ‹b (Fin.last k) ≠ 0 ∧ ∀ z : F, p z = ∑ j, b j ⋅ z ^ j.val›.2⟩
    By 4.8, ∃ S : Finset F, (∀ z : F, z ∈ S ↔ p z = 0) ∧ S.card ≤ k
      := Deferred.polynomial_zeros_bound (K := F) (m := k)
        ‹0 < k› ‹PolynomialFunction p› ‹HasDegree p k›
  By zero_polynomial_coefficients_of_root_bound, the desired result holds
    := zero_polynomial_coefficients_of_root_bound
       this ‹∀ z : F, (∑ j, a j ⋅ z ^ j.val) = 0›

Theorem polynomial_coefficients_unique (the consequence of 4.8 used here: polynomial coefficients are unique)
  Let m, n ∈ ℕ and a : Fin (m + 1) → F and b : Fin (n + 1) → F.
  Suppose ∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val.
  Then (∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
    (∀ j : Fin (n + 1), m < j.val → b j = 0) ∧
    (∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j).
Proof
  We claim that ∀ k : ℕ, ∀ c : Fin (k + 1) → F,
      (∀ z : F, (∑ j, c j ⋅ z ^ j.val) = 0) → ∀ j, c j = 0
    Let k ∈ ℕ and c : Fin (k + 1) → F
    Suppose ∀ z : F, (∑ j, c j ⋅ z ^ j.val) = 0
    By zero_polynomial_coefficients, ∀ j, c j = 0
      := zero_polynomial_coefficients (m := k) (a := c) this
  By polynomial_coefficients_unique_of_zero_coefficients, the desired result holds
    := polynomial_coefficients_unique_of_zero_coefficients
       this
      ‹∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val›

Theorem hasDegree_ne_zero
  Let p : F → F and m ∈ ℕ.
  Suppose p has degree m.
  Then p ≠ 0.
Proof
  We claim that ∀ k : ℕ, ∀ c : Fin (k + 1) → F,
      (∀ z : F, (∑ j, c j ⋅ z ^ j.val) = 0) → ∀ j, c j = 0
    Let k ∈ ℕ and c : Fin (k + 1) → F
    Suppose ∀ z : F, (∑ j, c j ⋅ z ^ j.val) = 0
    By zero_polynomial_coefficients, ∀ j, c j = 0
      := zero_polynomial_coefficients (m := k) (a := c) this
  By hasDegree_ne_zero_of_zero_coefficients, the desired result holds
    := hasDegree_ne_zero_of_zero_coefficients
       this ‹HasDegree p m›

Theorem hasDegree_unique
  Let p : F → F and m, n ∈ ℕ.
  Suppose p has degree m and p has degree n.
  Then m = n.
Proof
  We claim that ∀ j k : ℕ, ∀ a : Fin (j + 1) → F, ∀ b : Fin (k + 1) → F,
      (∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ i, b i ⋅ z ^ i.val) →
        (∀ i : Fin (j + 1), k < i.val → a i = 0) ∧
        (∀ i : Fin (k + 1), j < i.val → b i = 0) ∧
        (∀ i : Fin (j + 1), ∀ l : Fin (k + 1), i.val = l.val → a i = b l)
    Let j, k ∈ ℕ and a : Fin (j + 1) → F and b : Fin (k + 1) → F
    Suppose ∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ i, b i ⋅ z ^ i.val
    By polynomial_coefficients_unique, the desired result holds
      := polynomial_coefficients_unique (m := j) (n := k) this
  By hasDegree_unique_of_coefficients_unique, the desired result holds
    := hasDegree_unique_of_coefficients_unique
       this ‹HasDegree p m› ‹HasDegree p n›

Definition 2.11(c) degree (deg p)
  Let p : F → F.
  Define degree p to be the unique d ∈ ℕ ∪ {-∞} such that
    (p = 0 → d = -∞) ∧
    (∀ m : ℕ, p has degree m ↔ d = m) ∧
    (¬ (p is a polynomial) → d = -∞).
Proof of existence and uniqueness
  We consider the cases of ∃ m : ℕ, p has degree m
  Case ∃ m : ℕ, p has degree m
    Choose m ∈ ℕ such that p has degree m
      := this
    Take m
    We claim that p = 0 → m = -∞
      Suppose p = 0
      By hasDegree_ne_zero, p ≠ 0
        := hasDegree_ne_zero ‹HasDegree p m›
      Thus m = -∞
        := (this ‹p = 0›).elim
    We claim that ∀ n : ℕ, p has degree n ↔ (m : ℕ ∪ {-∞}) = n
      Let n ∈ ℕ
      First suppose p has degree n
        By hasDegree_unique, m = n
          := hasDegree_unique ‹HasDegree p m› this
        Thus (m : ℕ ∪ {-∞}) = (n : ℕ ∪ {-∞})
          := congrArg (fun k : ℕ ↦ (k : ℕ ∪ {-∞})) this
      Conversely, suppose (m : ℕ ∪ {-∞}) = n
        By withBot_coe_injective, m = n
          := withBot_coe_injective this
        Thus p has degree n
          := by rw [← this]; exact ‹HasDegree p m›
    We claim that ¬ (p is a polynomial) → m = -∞
      Suppose ¬ (p is a polynomial)
      Choose a : Fin (m + 1) → F such that
          a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
        := ‹HasDegree p m›
      We have p is a polynomial
        := ⟨m, a, ‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val›.2⟩
      Thus m = -∞
        := (‹¬ PolynomialFunction p› this).elim
    Then (p = 0 → m = -∞) ∧
        (∀ n : ℕ, p has degree n ↔ (m : ℕ ∪ {-∞}) = n) ∧
        (¬ (p is a polynomial) → m = -∞), as desired
      := ⟨‹p = 0 → m = -∞›,
        ‹∀ n : ℕ, HasDegree p n ↔ (m : ℕ ∪ {-∞}) = n›, this⟩
    Let d ∈ ℕ ∪ {-∞}
      Suppose (p = 0 → d = -∞) ∧
        (∀ n : ℕ, p has degree n ↔ d = n) ∧
        (¬ (p is a polynomial) → d = -∞)
      Thus d = m, as desired
        := (this.2.1 m).mp ‹HasDegree p m›
  Case ¬ ∃ m : ℕ, p has degree m
    Take -∞
    We claim that ∀ n : ℕ, p has degree n ↔ -∞ = n
      Let n ∈ ℕ
      First suppose p has degree n
        We have ∃ m : ℕ, p has degree m
          := ⟨n, this⟩
        Thus -∞ = n
          := (‹¬ ∃ m : ℕ, HasDegree p m› this).elim
      Conversely, suppose -∞ = n
        By withBot_coe_ne_bot, n ≠ -∞
          := withBot_coe_ne_bot n
        Thus p has degree n
          := (this ‹-∞ = n›.symm).elim
    Then (p = 0 → -∞ = -∞) ∧
        (∀ n : ℕ, p has degree n ↔ -∞ = n) ∧
        (¬ (p is a polynomial) → -∞ = -∞), as desired
      := ⟨fun _ ↦ rfl, this, fun _ ↦ rfl⟩
    Let d ∈ ℕ ∪ {-∞}
      Suppose (p = 0 → d = -∞) ∧
        (∀ n : ℕ, p has degree n ↔ d = n) ∧
        (¬ (p is a polynomial) → d = -∞)
      We consider the cases d = -∞ and ∃ n : ℕ, d = n using withBot_cases
        := withBot_cases d
      Case d = -∞
        Thus d = -∞, as desired
          := this
      Case ∃ n : ℕ, d = n
        Choose n ∈ ℕ such that d = n
          := this
        We have p has degree n
          := (‹(p = 0 → d = -∞) ∧
            (∀ n : ℕ, HasDegree p n ↔ d = n) ∧
            (¬ PolynomialFunction p → d = -∞)›.2.1 n).mpr ‹d = n›
        We have ∃ m : ℕ, p has degree m
          := ⟨n, this⟩
        Thus d = -∞, as desired
          := (‹¬ ∃ m : ℕ, HasDegree p m› this).elim

Definition 2.12 polyLE (𝒫ₘ(𝐅))
  Let m ∈ ℕ.
  Define polyLE m = {p : F → F | p is a polynomial ∧ degree p ≤ m}.

end Degree

section Independence

Throughout, let V be a vector space over F.

Definition 2.13 IsInfiniteDimensional (infinite-dimensional vector space)
  Let U ⊆ V.
  U is infinite-dimensional iff ¬ (U is finite-dimensional).

Definition 2.15 LinIndep (linearly independent)
  Let m ∈ ℕ and v : Fin m → V.
  v is linearly independent iff
    ∀ a : Fin m → F, (∑ k, a k • v k) = 0 → ∀ k, a k = 0.

Definition 2.17 LinDep (linearly dependent)
  Let m ∈ ℕ and v : Fin m → V.
  v is linearly dependent iff ¬ (v is linearly independent).

Definition before (vectors before a position)
  Let m ∈ ℕ and v : Fin m → V and k ∈ Fin m.
  Define before v k = List.get ((List.ofFn v).take k.val).

Definition removeAt (list with one term removed)
  Let m ∈ ℕ and v : Fin m → V and k ∈ Fin m.
  Define removeAt v k = List.get ((List.ofFn v).eraseIdx k.val).

Theorem before_index
  Let m ∈ ℕ and v : Fin m → V and k ∈ Fin m.
  Let i ∈ Fin ((List.ofFn v).take k.val).length.
  Then ∃ q : Fin m, q < k ∧ before v k i = v q.
Proof
  By Arta.Almanac.FiniteSets.ofFn_take_length, ((List.ofFn v).take k.val).length = k.val
    := Arta.Almanac.FiniteSets.ofFn_take_length v k
  Hence i.val < k.val
    := Nat.lt_of_lt_of_eq i.isLt this
  Choose q ∈ Fin m such that q.val = i.val
    := ⟨⟨i.val, by omega⟩, rfl⟩
  We have q < k
    := by omega
  We have before v k i = v q using Arta.Almanac.FiniteSets.get_ofFn_take
    := Arta.Almanac.FiniteSets.get_ofFn_take (j := q) ‹q.val = i.val›.symm
  Then ∃ q : Fin m, q < k ∧ before v k i = v q, as desired
    := ⟨q, ‹q < k›, this⟩

Theorem before_position
  Let m ∈ ℕ and v : Fin m → V and i, k ∈ Fin m.
  Suppose i < k.
  Then ∃ q : Fin ((List.ofFn v).take k.val).length, before v k q = v i.
Proof
  We have i.val < ((List.ofFn v).take k.val).length
      using Arta.Almanac.FiniteSets.ofFn_take_length
    := by rw [Arta.Almanac.FiniteSets.ofFn_take_length v k]; exact ‹i < k›
  Choose q ∈ Fin ((List.ofFn v).take k.val).length such that q.val = i.val
    := ⟨⟨i.val, this⟩, rfl⟩
  We have before v k q = v i using Arta.Almanac.FiniteSets.get_ofFn_take
    := Arta.Almanac.FiniteSets.get_ofFn_take (i := q) (j := i) ‹q.val = i.val›
  Then ∃ q : Fin ((List.ofFn v).take k.val).length, before v k q = v i, as desired
    := ⟨q, this⟩

Theorem 2.19 linear_dependence_lemma (linear dependence lemma)
  Let m ∈ ℕ and v : Fin m → V.
  Suppose v is linearly dependent.
  Then (∃ k : Fin m, v k ∈ span (before v k)) ∧
    (∀ k : Fin m, v k ∈ span (before v k) →
      span (removeAt v k) = span v).
Proof
  We claim that ∃ k : Fin m, v k ∈ span (before v k)
    Choose a : Fin m → F such that ¬ ((∑ j, a j • v j) = 0 → ∀ j, a j = 0)
      := Classical.not_forall.mp ‹LinDep v›
    We have (∑ j, a j • v j) = 0 ∧ ¬ (∀ j, a j = 0)
      := Classical.not_imp.mp ‹¬ ((∑ j, a j • v j) = 0 → ∀ j, a j = 0)›
    We have ∃ j : Fin m, a j ≠ 0
      := Classical.not_forall.mp ‹(∑ j, a j • v j) = 0 ∧ ¬ (∀ j, a j = 0)›.2
    Define P = fun j : Fin m ↦ a j ≠ 0
    Choose k ∈ Fin m such that a k ≠ 0 ∧ ∀ j, a j ≠ 0 → j ≤ k
        using greatest_finite_index
      := greatest_finite_index (P := P) this
    We claim that for all j ∈ Fin m, k < j → a j • v j = 0
      Let j ∈ Fin m
      Suppose k < j
      We claim that a j = 0
        Suppose for a contradiction that a j ≠ 0
        We have j ≤ k
          := ‹a k ≠ 0 ∧ ∀ j, a j ≠ 0 → j ≤ k›.2 j this
        Because k < j, ¬ (j ≤ k), a contradiction
          := by omega
      By 1.30, a j • v j = 0
        := by rw [this, zero_smul]
    We have (∑ i, a (takeIndex v k i) • v (takeIndex v k i)) + a k • v k = 0
        using sum_take_add
      := by
        rw [← sum_take_add (f := fun j ↦ a j • v j) (v := v) this]
        exact ‹(∑ j, a j • v j) = 0 ∧ ¬ (∀ j, a j = 0)›.1
    Define c = -(a k)⁻¹
    We have a k ⋅ (a k)⁻¹ = 1
      := Arta.Almanac.Field.ScalarField.multiplicative_inverse (a k)
        ‹a k ≠ 0 ∧ ∀ j, a j ≠ 0 → j ≤ k›.1
    We have c ⋅ a k = -(a k ⋅ (a k)⁻¹)
      := by simp only [c]; ring
    Hence c ⋅ a k = -1
      := by rw [this, ‹a k ⋅ (a k)⁻¹ = 1›]
    We have c • (a k • v k) = -v k using 1.32
      := by rw [← VectorSpace.scalar_associativity, this, neg_one_smul]
    We have c • (∑ i, a (takeIndex v k i) • v (takeIndex v k i)) + -(v k) = 0
      := by
        rw [← ‹c • (a k • v k) = -v k›,
          ← VectorSpace.distributivity_over_vectors,
          ‹(∑ i, a (takeIndex v k i) • v (takeIndex v k i)) + a k • v k = 0›,
          smul_zero]
    Hence c • (∑ i, a (takeIndex v k i) • v (takeIndex v k i)) = v k using sub_eq_zero
      := (sub_eq_zero _ _).mp this
    Define b = fun i : Fin ((List.ofFn v).take k.val).length ↦ c ⋅ a (takeIndex v k i)
    By 1.31, c • (0 : V) = 0
      := smul_zero c
    We claim that for all i ∈ Fin ((List.ofFn v).take k.val).length,
        b i • before v k i = c • (a (takeIndex v k i) • v (takeIndex v k i))
      Let i ∈ Fin ((List.ofFn v).take k.val).length
      We have before v k i = v (takeIndex v k i) using get_takeIndex
        := get_takeIndex i
      Then b i • before v k i = c • (a (takeIndex v k i) • v (takeIndex v k i))
        := by rw [this]; exact VectorSpace.scalar_associativity c (a (takeIndex v k i)) _
    We have v k = ∑ i, b i • before v k i using sum_equal and sum_map
      := by
        rw [sum_equal (S := Finset.univ) (fun i _ ↦ this i),
          ← sum_map Finset.univ (f := fun x ↦ c • x) _ ‹c • (0 : V) = 0›
            (fun x y ↦ VectorSpace.distributivity_over_vectors c x y)]
        exact ‹c • (∑ i, a (takeIndex v k i) • v (takeIndex v k i)) = v k›.symm
    Then ∃ k : Fin m, v k ∈ span (before v k), as desired
      := ⟨k, b, this⟩
  We claim that for all k ∈ Fin m, v k ∈ span (before v k) →
      span (removeAt v k) = span v
    Let k ∈ Fin m
    Suppose v k ∈ span (before v k)
    We claim that for all i ∈ Fin ((List.ofFn v).take k.val).length,
        before v k i ∈ span (removeAt v k)
      Let i ∈ Fin ((List.ofFn v).take k.val).length
      Choose j ∈ Fin m such that j < k ∧ before v k i = v j using before_index
        := before_index i
      We have j ≠ k
        := by omega
      Choose q ∈ Fin ((List.ofFn v).eraseIdx k.val).length such that
          removeAt v k q = v j using ofFn_eraseIdx_position
        := ofFn_eraseIdx_position (v := v) this
      By 2.6, v j ∈ span (removeAt v k)
        := by rw [← ‹removeAt v k q = v j›]; exact (span_smallest (removeAt v k)).2.1 q
      Hence before v k i ∈ span (removeAt v k)
        := by rw [‹j < k ∧ before v k i = v j›.2]; exact this
    By 2.6, (span (removeAt v k)) is a subspace of V
      := (span_smallest (removeAt v k)).1
    By 2.6, span (before v k) ⊆ span (removeAt v k)
      := (span_smallest (before v k)).2.2 (span (removeAt v k)) this
        ‹∀ i, before v k i ∈ span (removeAt v k)›
    Hence v k ∈ span (removeAt v k)
      := this ‹v k ∈ span (before v k)›
    We claim that for all j ∈ Fin m, v j ∈ span (removeAt v k)
      Let j ∈ Fin m
      We consider the cases of j = k
      Case j = k
        Then v j ∈ span (removeAt v k)
          := by rw [this]; exact ‹v k ∈ span (removeAt v k)›
      Case j ≠ k
        Choose q ∈ Fin ((List.ofFn v).eraseIdx k.val).length such that
            removeAt v k q = v j using ofFn_eraseIdx_position
          := ofFn_eraseIdx_position (v := v) this
        By 2.6, v j ∈ span (removeAt v k)
          := by rw [← ‹removeAt v k q = v j›]; exact (span_smallest (removeAt v k)).2.1 q
    By 2.6, span v ⊆ span (removeAt v k)
      := (span_smallest v).2.2 (span (removeAt v k))
        ‹Subspace (span (removeAt v k))› this
    We claim that for all i ∈ Fin ((List.ofFn v).eraseIdx k.val).length,
        removeAt v k i ∈ span v
      Let i ∈ Fin ((List.ofFn v).eraseIdx k.val).length
      Choose j ∈ Fin m such that j ≠ k ∧ removeAt v k i = v j using ofFn_eraseIdx_index
        := ofFn_eraseIdx_index i
      By 2.6, removeAt v k i ∈ span v
        := by rw [‹j ≠ k ∧ removeAt v k i = v j›.2]; exact (span_smallest v).2.1 j
    By 2.6, (span v) is a subspace of V
      := (span_smallest v).1
    By 2.6, span (removeAt v k) ⊆ span v
      := (span_smallest (removeAt v k)).2.2 (span v) this
        ‹∀ i, removeAt v k i ∈ span v›
    Thus span (removeAt v k) = span v
      := Arta.Almanac.Sets.subset_antisymm this ‹span v ⊆ span (removeAt v k)›
  Thus (∃ k : Fin m, v k ∈ span (before v k)) ∧
    (∀ k : Fin m, v k ∈ span (before v k) →
      span (removeAt v k) = span v), as desired
    := ⟨‹∃ k : Fin m, v k ∈ span (before v k)›, this⟩

Theorem independent_not_mem_before
  Let m ∈ ℕ and u : Fin m → V and k ∈ Fin m.
  Suppose u is linearly independent.
  Then u k ∉ span (before u k).
Proof
  Suppose for a contradiction that u k ∈ span (before u k)
  Choose b ∈ Fin ((List.ofFn u).take k.val).length → F such that
      u k = ∑ i, b i • before u k i
    := this
  Define c = fun j : Fin m ↦ extendTakeCoeff u k b j + if j = k then (-1) else 0
  We claim that (for all j ∈ Fin m, k < j → c j • u j = 0)
    Let j ∈ Fin m
    Suppose k < j
    We have j ≠ k
      := by omega
    We have c j = 0 using extendTakeCoeff_after
      := by simp only [c, extendTakeCoeff_after (v := u) b ‹k < j›, ite_eq_right this]; ring
    By 1.30, c j • u j = 0
      := by rw [this]; exact zero_smul (u j)
  We have (∑ j, c j • u j) =
      (∑ i, c (takeIndex u k i) • u (takeIndex u k i)) + c k • u k using sum_take_add
    := sum_take_add (f := fun j ↦ c j • u j) (v := u) this
  We claim that (for all i ∈ Fin ((List.ofFn u).take k.val).length,
      c (takeIndex u k i) • u (takeIndex u k i) = b i • before u k i)
    Let i ∈ Fin ((List.ofFn u).take k.val).length
    We have takeIndex u k i < k using takeIndex_lt
      := takeIndex_lt (v := u) (i := i)
    We have takeIndex u k i ≠ k
      := by omega
    We have c (takeIndex u k i) = b i using extendTakeCoeff_at_takeIndex
      := by simp only [c, extendTakeCoeff_at_takeIndex (v := u) (b := b), ite_eq_right this]; ring
    We have before u k i = u (takeIndex u k i) using get_takeIndex
      := get_takeIndex (v := u) (i := i)
    Then c (takeIndex u k i) • u (takeIndex u k i) = b i • before u k i
      := by rw [‹c (takeIndex u k i) = b i›, this]
  We have c k = -1 using extendTakeCoeff_at_boundary
    := by simp only [c, extendTakeCoeff_at_boundary (v := u) b, ite_true]; ring
  We have (∑ j, c j • u j) = 0 using sum_equal and 1.32
    := by
      rw [‹(∑ j, c j • u j) =
        (∑ i, c (takeIndex u k i) • u (takeIndex u k i)) + c k • u k›,
        sum_equal (S := Finset.univ)
          (f := fun i ↦ c (takeIndex u k i) • u (takeIndex u k i))
          (g := fun i ↦ b i • before u k i)
          (fun i _ ↦ ‹∀ i, c (takeIndex u k i) • u (takeIndex u k i) = b i • before u k i› i),
        ← ‹u k = ∑ i, b i • before u k i›, ‹c k = -1›, neg_one_smul]
      exact inverse_equation (u k)
  We have c k = 0
    := ‹LinIndep u› c this k
  We have (-1 : F) ≠ 0
    := by norm_num
  Hence (-1 : F) = 0, a contradiction
    := (‹c k = -1›).symm.trans ‹c k = 0›

Theorem independent_not_mem_before_append
  Let m, n ∈ ℕ and u : Fin m → V and w : Fin n → V.
  Suppose u is linearly independent.
  Let j ∈ Fin (m + n).
  Suppose j.val < m.
  Then Fin.append u w j ∉ span (before (Fin.append u w) j).
Proof
  Choose i ∈ Fin m such that i.val = j.val
    := ⟨⟨j.val, ‹j.val < m›⟩, rfl⟩
  We have Fin.castAdd n i = j
    := Fin.ext ‹i.val = j.val›
  We have Fin.append u w j = u i
    := by rw [← ‹Fin.castAdd n i = j›, append_left]
  We claim that (for all k ∈ Fin ((List.ofFn (Fin.append u w)).take j.val).length,
      before (Fin.append u w) j k ∈ span (before u i))
    Let k ∈ Fin ((List.ofFn (Fin.append u w)).take j.val).length
    Choose q ∈ Fin (m + n) such that q < j ∧
        before (Fin.append u w) j k = Fin.append u w q using before_index
      := before_index (v := Fin.append u w) (k := j) (i := k)
    Choose p ∈ Fin m such that p.val = q.val
      := ⟨⟨q.val, by omega⟩, rfl⟩
    We have Fin.castAdd n p = q
      := Fin.ext ‹p.val = q.val›
    We have p < i
      := by omega
    Choose t ∈ Fin ((List.ofFn u).take i.val).length such that before u i t = u p
        using before_position
      := before_position (v := u) (i := p) (k := i) this
    By 2.6, before u i t ∈ span (before u i)
      := (span_smallest (before u i)).2.1 t
    Hence before (Fin.append u w) j k ∈ span (before u i)
      := by rw [‹q < j ∧ before (Fin.append u w) j k = Fin.append u w q›.2,
        ← ‹Fin.castAdd n p = q›, append_left, ← ‹before u i t = u p›]; exact this
  By 2.6, (span (before u i)) is a subspace of V
    := (span_smallest (before u i)).1
  By 2.6, span (before (Fin.append u w) j) ⊆ span (before u i)
    := (span_smallest (before (Fin.append u w) j)).2.2 (span (before u i)) this
      ‹∀ k, before (Fin.append u w) j k ∈ span (before u i)›
  Suppose Fin.append u w j ∈ span (before (Fin.append u w) j)
  Then u i ∈ span (before u i)
    := by rw [← ‹Fin.append u w j = u i›]; exact
      ‹span (before (Fin.append u w) j) ⊆ span (before u i)› this
  By independent_not_mem_before, u i ∉ span (before u i), a contradiction
    := independent_not_mem_before (k := i) ‹LinIndep u›

Theorem dependent_prefix_lower_bound
  Let m, n, k ∈ ℕ and u : Fin m → V and B : Fin n → V.
  Suppose u is linearly independent.
  Suppose k ≤ m.
  Suppose ∀ a : Fin n, ∀ b : Fin m,
    a.val = b.val → a.val < k → B a = u b.
  Let q ∈ Fin n.
  Suppose B q ∈ span (before B q).
  Then k ≤ q.val.
Proof
  Suppose for a contradiction that ¬ k ≤ q.val
  We have q.val < k
    := by omega
  Choose j ∈ Fin m such that j.val = q.val
    := ⟨⟨q.val, by omega⟩, rfl⟩
  We have B q = u j
    := ‹∀ a : Fin n, ∀ b : Fin m, a.val = b.val → a.val < k → B a = u b›
      q j ‹j.val = q.val›.symm ‹q.val < k›
  We claim that (∀ a, before B q a ∈ span (before u j))
    Let a ∈ Fin ((List.ofFn B).take q.val).length
    Choose p ∈ Fin n such that p < q ∧ before B q a = B p using before_index
      := before_index (v := B) (k := q) a
    Choose b ∈ Fin m such that b.val = p.val
      := ⟨⟨p.val, by omega⟩, rfl⟩
    We have b < j
      := by omega
    Choose c ∈ Fin ((List.ofFn u).take j.val).length such that before u j c = u b
        using before_position
      := before_position (v := u) (i := b) (k := j) this
    We have B p = u b
      := ‹∀ a : Fin n, ∀ b : Fin m, a.val = b.val → a.val < k → B a = u b›
        p b ‹b.val = p.val›.symm (by omega)
    By 2.6, before u j c ∈ span (before u j)
      := (span_smallest (before u j)).2.1 c
    Hence before B q a ∈ span (before u j)
      := by rw [‹p < q ∧ before B q a = B p›.2, ‹B p = u b›,
        ← ‹before u j c = u b›]; exact this
  By 2.6, (span (before u j)) is a subspace of V
    := (span_smallest (before u j)).1
  By 2.6, span (before B q) ⊆ span (before u j)
    := (span_smallest (before B q)).2.2 (span (before u j)) this
      ‹∀ a, before B q a ∈ span (before u j)›
  Hence u j ∈ span (before u j)
    := by rw [← ‹B q = u j›]; exact this ‹B q ∈ span (before B q)›
  By independent_not_mem_before, u j ∉ span (before u j), a contradiction
    := independent_not_mem_before (k := j) ‹LinIndep u›

Theorem independent_snoc
  Let n ∈ ℕ and u : Fin n → V and x ∈ V.
  Suppose u is linearly independent.
  Suppose x ∉ span u.
  Then (Fin.snoc u x) is linearly independent.
Proof
  Suppose not
  Choose i ∈ Fin (n + 1) such that
      Fin.snoc (α := fun _ ↦ V) u x i ∈ span (before (Fin.snoc u x) i) using 2.19
    := (linear_dependence_lemma (v := Fin.snoc (α := fun _ ↦ V) u x) this).1
  We claim that (∀ a : Fin (n + 1), ∀ b : Fin n,
      a.val = b.val → a.val < n → Fin.snoc (α := fun _ ↦ V) u x a = u b)
    Let a ∈ Fin (n + 1)
    Let b ∈ Fin n
    Suppose a.val = b.val
    Suppose a.val < n
    We have a = b.castSucc
      := Fin.ext ‹a.val = b.val›
    Then Fin.snoc (α := fun _ ↦ V) u x a = u b
      := by rw [this, snoc_castSucc]
  By dependent_prefix_lower_bound, n ≤ i.val
    := dependent_prefix_lower_bound (B := Fin.snoc (α := fun _ ↦ V) u x) (k := n)
      ‹LinIndep u› (by omega) this (q := i)
      ‹Fin.snoc (α := fun _ ↦ V) u x i ∈ span (before (Fin.snoc u x) i)›
  We have i.val < n + 1
    := i.isLt
  Hence i.val = n
    := Nat.eq_of_le_of_lt_succ ‹n ≤ i.val› this
  Hence i = Fin.last n
    := Fin.ext this
  We claim that (∀ a, before (Fin.snoc u x) i a ∈ span u)
    Let a ∈ Fin ((List.ofFn (Fin.snoc u x)).take i.val).length
    Choose p ∈ Fin (n + 1) such that p < i ∧
        before (Fin.snoc u x) i a = Fin.snoc (α := fun _ ↦ V) u x p using before_index
      := before_index (v := Fin.snoc (α := fun _ ↦ V) u x) (k := i) a
    We have p.val < n
      := Nat.lt_of_lt_of_eq
        ‹p < i ∧ before (Fin.snoc u x) i a = Fin.snoc (α := fun _ ↦ V) u x p›.1
        ‹i.val = n›
    Choose j ∈ Fin n such that j.val = p.val
      := ⟨⟨p.val, this⟩, rfl⟩
    We have p = j.castSucc
      := Fin.ext ‹j.val = p.val›.symm
    By 2.6, u j ∈ span u
      := (span_smallest u).2.1 j
    Hence before (Fin.snoc u x) i a ∈ span u
      := by rw [‹p < i ∧ before (Fin.snoc u x) i a = Fin.snoc (α := fun _ ↦ V) u x p›.2,
        ‹p = j.castSucc›, snoc_castSucc]; exact this
  By 2.6, (span u) is a subspace of V
    := (span_smallest u).1
  By 2.6, span (before (Fin.snoc u x) i) ⊆ span u
    := (span_smallest (before (Fin.snoc u x) i)).2.2 (span u) this
      ‹∀ a, before (Fin.snoc u x) i a ∈ span u›
  Hence Fin.snoc (α := fun _ ↦ V) u x i ∈ span u
    := this ‹Fin.snoc (α := fun _ ↦ V) u x i ∈ span (before (Fin.snoc u x) i)›
  Hence x ∈ span u using snoc_last_value
    := by rw [‹i = Fin.last n›, snoc_last_value] at this; exact this
  This is a contradiction

Theorem dependent_insert
  Let n ∈ ℕ and B : Fin n → V and x ∈ V and p ∈ Fin (n + 1).
  Suppose x ∈ span B.
  Then (Fin.insertNth p x B) is linearly dependent.
Proof
  Choose a ∈ Fin n → F such that x = ∑ j, a j • B j
    := ‹x ∈ span B›
  Define c = Fin.insertNth (α := fun _ ↦ F) p 1 (fun j ↦ -a j)
  We have ∑ j, c j • Fin.insertNth (α := fun _ ↦ V) p x B j = x + ∑ j, (-a j) • B j
      using sum_insertNth_smul
    := by rw [sum_insertNth_smul, VectorSpace.multiplicative_identity]
  We have ∑ j, c j • Fin.insertNth (α := fun _ ↦ V) p x B j = 0 using combination_neg
    := by rw [this, combination_neg, ← ‹x = ∑ j, a j • B j›, inverse_equation]
  Suppose (Fin.insertNth p x B) is linearly independent
  Hence ∀ j, c j = 0
    := ‹LinIndep (Fin.insertNth p x B)› c
      ‹∑ j, c j • Fin.insertNth (α := fun _ ↦ V) p x B j = 0›
  We have c p = 1
    := insertNth_apply_same p 1 (fun j ↦ -a j)
  Hence (1 : F) = 0
    := by rw [← this]; exact ‹∀ j, c j = 0› p
  But (1 : F) ≠ 0, a contradiction
    := by norm_num

Theorem span_insert
  Let n ∈ ℕ and B : Fin n → V and x ∈ V and p ∈ Fin (n + 1).
  Suppose x ∈ span B.
  Then span (Fin.insertNth p x B) = span B.
Proof
  We claim that (∀ i, Fin.insertNth (α := fun _ ↦ V) p x B i ∈ span B)
    Let i ∈ Fin (n + 1)
    We consider the cases i = p and ∃ j : Fin n, i = p.succAbove j
      := index_eq_or_succAbove (p := p) (i := i)
    Case i = p
      Then Fin.insertNth (α := fun _ ↦ V) p x B i ∈ span B
        := by rw [this, insertNth_apply_same]; exact ‹x ∈ span B›
    Case ∃ j : Fin n, i = p.succAbove j
      Choose j ∈ Fin n such that i = p.succAbove j
        := this
      By 2.6, B j ∈ span B
        := (span_smallest B).2.1 j
      Then Fin.insertNth (α := fun _ ↦ V) p x B i ∈ span B
        := by rw [‹i = p.succAbove j›, insertNth_apply_succAbove]; exact this
  By 2.6, (span B) is a subspace of V
    := (span_smallest B).1
  By 2.6, span (Fin.insertNth p x B) ⊆ span B
    := (span_smallest (Fin.insertNth (α := fun _ ↦ V) p x B)).2.2 (span B) this
      ‹∀ i, Fin.insertNth (α := fun _ ↦ V) p x B i ∈ span B›
  We claim that (∀ j, B j ∈ span (Fin.insertNth p x B))
    Let j ∈ Fin n
    By 2.6, Fin.insertNth (α := fun _ ↦ V) p x B (p.succAbove j) ∈ span (Fin.insertNth p x B)
      := (span_smallest (Fin.insertNth (α := fun _ ↦ V) p x B)).2.1 (p.succAbove j)
    Then B j ∈ span (Fin.insertNth p x B)
      := by rw [insertNth_apply_succAbove] at this; exact this
  By 2.6, (span (Fin.insertNth p x B)) is a subspace of V
    := (span_smallest (Fin.insertNth (α := fun _ ↦ V) p x B)).1
  By 2.6, span B ⊆ span (Fin.insertNth p x B)
    := (span_smallest B).2.2 (span (Fin.insertNth p x B)) this
      ‹∀ j, B j ∈ span (Fin.insertNth p x B)›
  Thus span (Fin.insertNth p x B) = span B, as desired
    := Arta.Almanac.Sets.subset_antisymm ‹span (Fin.insertNth p x B) ⊆ span B› this

Theorem remove_dependent_span
  Let n ∈ ℕ and B : Fin (n + 1) → V and i ∈ Fin (n + 1).
  Suppose B i ∈ span (before B i).
  Then span (Fin.removeNth i B) = span B.
Proof
  We claim that (∀ a, before B i a ∈ span (Fin.removeNth i B))
    Let a ∈ Fin ((List.ofFn B).take i.val).length
    Choose p ∈ Fin (n + 1) such that p < i ∧ before B i a = B p using before_index
      := before_index (v := B) (k := i) a
    We have p ≠ i
      := by omega
    Choose q ∈ Fin n such that i.succAbove q = p
      := exists_succAbove (p := i) (i := p) this
    By 2.6, Fin.removeNth i B q ∈ span (Fin.removeNth i B)
      := (span_smallest (Fin.removeNth i B)).2.1 q
    Then before B i a ∈ span (Fin.removeNth i B)
      := by rw [‹p < i ∧ before B i a = B p›.2, ← ‹i.succAbove q = p›]; exact this
  By 2.6, (span (Fin.removeNth i B)) is a subspace of V
    := (span_smallest (Fin.removeNth i B)).1
  By 2.6, span (before B i) ⊆ span (Fin.removeNth i B)
    := (span_smallest (before B i)).2.2 (span (Fin.removeNth i B)) this
      ‹∀ a, before B i a ∈ span (Fin.removeNth i B)›
  Hence B i ∈ span (Fin.removeNth i B)
    := this ‹B i ∈ span (before B i)›
  We claim that (∀ p, B p ∈ span (Fin.removeNth i B))
    Let p ∈ Fin (n + 1)
    We consider the cases p = i and ∃ q : Fin n, p = i.succAbove q
      := index_eq_or_succAbove (p := i) (i := p)
    Case p = i
      Then B p ∈ span (Fin.removeNth i B)
        := by rw [this]; exact ‹B i ∈ span (Fin.removeNth i B)›
    Case ∃ q : Fin n, p = i.succAbove q
      Choose q ∈ Fin n such that p = i.succAbove q
        := this
      By 2.6, Fin.removeNth i B q ∈ span (Fin.removeNth i B)
        := (span_smallest (Fin.removeNth i B)).2.1 q
      Then B p ∈ span (Fin.removeNth i B)
        := by rw [‹p = i.succAbove q›]; exact this
  By 2.6, span B ⊆ span (Fin.removeNth i B)
    := (span_smallest B).2.2 (span (Fin.removeNth i B))
      ‹Subspace (span (Fin.removeNth i B))› this
  We claim that (∀ q, Fin.removeNth i B q ∈ span B)
    Let q ∈ Fin n
    By 2.6, B (i.succAbove q) ∈ span B
      := (span_smallest B).2.1 (i.succAbove q)
    Then Fin.removeNth i B q ∈ span B
      := this
  By 2.6, (span B) is a subspace of V
    := (span_smallest B).1
  By 2.6, span (Fin.removeNth i B) ⊆ span B
    := (span_smallest (Fin.removeNth i B)).2.2 (span B) this
      ‹∀ q, Fin.removeNth i B q ∈ span B›
  Thus span (Fin.removeNth i B) = span B, as desired
    := Arta.Almanac.Sets.subset_antisymm this ‹span B ⊆ span (Fin.removeNth i B)›
Theorem independent_length_le_span
  Let m, n ∈ ℕ and u : Fin m → V and w : Fin n → V.
  Suppose u is linearly independent.
  Suppose ∀ i, u i ∈ span w.
  Then m ≤ n.
Proof
  We claim that (∀ k : ℕ, k ≤ m → ∃ B : Fin n → V,
      k ≤ n ∧ span B = span w ∧
      ∀ i : Fin n, ∀ j : Fin m, i.val = j.val → i.val < k → B i = u j)
    Let k ∈ ℕ
    We use induction on k
    Case 0
      Suppose 0 ≤ m
      Take w
      We claim that (∀ i : Fin n, ∀ j : Fin m,
          i.val = j.val → i.val < 0 → w i = u j)
        Let i ∈ Fin n
        Let j ∈ Fin m
        Suppose i.val = j.val
        Suppose i.val < 0
        Then w i = u j
          := by omega
      Then 0 ≤ n ∧ span w = span w ∧
          ∀ i : Fin n, ∀ j : Fin m, i.val = j.val → i.val < 0 → w i = u j
        := ⟨Nat.zero_le n, rfl, this⟩
    Case k + 1
      Suppose k + 1 ≤ m
      Choose B ∈ Fin n → V such that k ≤ n ∧ span B = span w ∧
          ∀ i : Fin n, ∀ j : Fin m, i.val = j.val → i.val < k → B i = u j
        := ihk (by omega)
      Choose q ∈ Fin m such that q.val = k
        := ⟨⟨k, by omega⟩, rfl⟩
      Choose p ∈ Fin (n + 1) such that p.val = k
        := ⟨⟨k, by omega⟩, rfl⟩
      We have u q ∈ span B
        := by
          rw [‹k ≤ n ∧ span B = span w ∧ _›.2.1]
          exact ‹∀ i, u i ∈ span w› q
      Define B' = Fin.insertNth (α := fun _ ↦ V) p (u q) B
      By dependent_insert, B' is linearly dependent
        := dependent_insert (x := u q) (p := p) this
      Choose i ∈ Fin (n + 1) such that B' i ∈ span (before B' i) using 2.19
        := (linear_dependence_lemma (v := B') this).1
      We have ∀ a : Fin (n + 1), ∀ b : Fin m,
          a.val = b.val → a.val < k + 1 → B' a = u b using insertion_prefix
        := insertion_prefix ‹q.val = k› ‹p.val = k›
          ‹k ≤ n ∧ span B = span w ∧ _›.2.2
      By dependent_prefix_lower_bound, k + 1 ≤ i.val
        := dependent_prefix_lower_bound (B := B') (k := k + 1) ‹LinIndep u›
          ‹k + 1 ≤ m› this (q := i) ‹B' i ∈ span (before B' i)›
      We have i.val < n + 1
        := i.isLt
      Hence k + 1 ≤ n
        := by rw [← Nat.lt_add_one_iff]; exact Nat.lt_of_le_of_lt ‹k + 1 ≤ i.val› this
      Define B'' = Fin.removeNth i B'
      By remove_dependent_span, span B'' = span B'
        := remove_dependent_span (B := B') ‹B' i ∈ span (before B' i)›
      By span_insert, span B' = span B
        := span_insert (x := u q) (p := p) ‹u q ∈ span B›
      Hence span B'' = span B
        := ‹span B'' = span B'›.trans this
      Hence span B'' = span w
        := this.trans ‹k ≤ n ∧ span B = span w ∧ _›.2.1
      We have ∀ a : Fin n, ∀ b : Fin m,
          a.val = b.val → a.val < k + 1 → B'' a = u b using preservation_prefix_insert_remove
        := preservation_prefix_insert_remove ‹q.val = k› ‹p.val = k›
          (by omega) ‹k ≤ n ∧ span B = span w ∧ _›.2.2
      Then ∃ B : Fin n → V, k + 1 ≤ n ∧ span B = span w ∧
          ∀ a : Fin n, ∀ b : Fin m, a.val = b.val → a.val < k + 1 → B a = u b
        := ⟨B'', ‹k + 1 ≤ n›, ‹span B'' = span w›, this⟩
  Choose B ∈ Fin n → V such that m ≤ n ∧ span B = span w ∧
      ∀ i : Fin n, ∀ j : Fin m, i.val = j.val → i.val < m → B i = u j
    := this m (by omega)
  Thus m ≤ n, as desired
    := ‹m ≤ n ∧ span B = span w ∧ _›.1

Theorem 2.22 length_le_length (length of linearly independent list ≤ length of spanning list)
  Suppose V is finite-dimensional.
  Let m, n ∈ ℕ and u : Fin m → V and w : Fin n → V.
  Suppose u is linearly independent and w spans V.
  Then m ≤ n.
Proof
  We claim that (∀ i, u i ∈ span w)
    Let i ∈ Fin m
    Then u i ∈ span w
      := by rw [‹Spans w V›]; exact True.intro
  By independent_length_le_span, m ≤ n, as desired
    := independent_length_le_span ‹LinIndep u› this

Theorem 2.25 subspace_finite_dimensional (finite-dimensional subspaces)
  Suppose V is finite-dimensional.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Then U is finite-dimensional.
Proof
  Choose N ∈ ℕ such that ∃ w : Fin N → V, w spans V
    := ‹IsFiniteDimensional V›
  Choose w ∈ Fin N → V such that w spans V
    := ‹∃ w : Fin N → V, Spans w V›
  Suppose for a contradiction that ¬ (U is finite-dimensional)
  We claim that (∀ k : ℕ, ∃ u : Fin k → V,
      (∀ i, u i ∈ U) ∧ u is linearly independent)
    Let k ∈ ℕ
    We use induction on k
    Case 0
      Define u = (Fin.elim0 : Fin 0 → V)
      Take u
      We have ∀ i, u i ∈ U
        := fun i ↦ Fin.elim0 i
      We claim that (u is linearly independent)
        Let a ∈ Fin 0 → F
        Suppose ∑ i, a i • u i = 0
        Then ∀ i, a i = 0
          := fun i ↦ Fin.elim0 i
      Then (∀ i, u i ∈ U) ∧ u is linearly independent
        := ⟨‹∀ i, u i ∈ U›, this⟩
    Case k + 1
      Choose u ∈ Fin k → V such that (∀ i, u i ∈ U) ∧ u is linearly independent
        := ihk
      By 2.6, span u ⊆ U
        := (span_smallest u).2.2 U ‹Subspace U› ‹(∀ i, u i ∈ U) ∧ LinIndep u›.1
      We claim that (∃ x ∈ U, x ∉ span u)
        Suppose not
        We have U ⊆ span u
          := by inspection
        Hence span u = U
          := Arta.Almanac.Sets.subset_antisymm ‹span u ⊆ U› this
        Thus U is finite-dimensional, a contradiction
          := ⟨k, u, this⟩
      Choose x ∈ U such that x ∉ span u
        := this
      By independent_snoc, (Fin.snoc u x) is linearly independent
        := independent_snoc ‹(∀ i, u i ∈ U) ∧ LinIndep u›.2
          ‹x ∈ U ∧ x ∉ span u›.2
      We have ∀ i, Fin.snoc (α := fun _ ↦ V) u x i ∈ U using snoc_forall
        := snoc_forall (P := fun y ↦ y ∈ U)
          ‹(∀ i, u i ∈ U) ∧ LinIndep u›.1 ‹x ∈ U ∧ x ∉ span u›.1
      Then ∃ v : Fin (k + 1) → V, (∀ i, v i ∈ U) ∧ v is linearly independent
        := ⟨Fin.snoc u x, this, ‹LinIndep (Fin.snoc u x)›⟩
  Choose u ∈ Fin (N + 1) → V such that (∀ i, u i ∈ U) ∧ u is linearly independent
    := this (N + 1)
  By 2.22, N + 1 ≤ N
    := length_le_length ‹IsFiniteDimensional V›
      ‹(∀ i, u i ∈ U) ∧ LinIndep u›.2 ‹Spans w V›
  This is a contradiction

end Independence

end Corpus.Axler
