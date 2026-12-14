import Corpus.Axler.Ch3E
import Corpus.Axler.Ch3F
import Corpus.Axler.Ch4
import Compass.Almanac.Reals
import Compass.Almanac.OrderedArithmetic
import Compass.Almanac.RangeNotation
open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums Arta.Almanac.Sets
open scoped BigOperators Classical Arta.Almanac.RangeLists

open Arta.Almanac.Identifications

open RCLike (re im)

namespace Corpus.Axler

compass_book source Axler2024

Throughout, let F be ℝ or ℂ.
-- LADR 1.1, lines 626–627: "we think of 𝐑 as a subset of 𝐂";
-- with 1.6, line 731: "Throughout this book, 𝐅 stands for either 𝐑 or 𝐂."
Throughout, we think of ℝ as a subfield of F.

Definition 6.1 realDotProduct (dot product)
  Let n ∈ ℕ and x, y : {1, …, n} → ℝ.
  Define realDotProduct x y = ∑_{k=1}^{n} xₖ ⋅ yₖ.

section InnerProducts

Throughout, let V be a vector space over F.

Definition 6.2 IsInnerProduct (inner product)
  Let p : V → V → F.
  p is an inner product on V iff
    (∀ v : V, im (p v v) = 0 ∧ 0 ≤ re (p v v)) ∧
    (∀ v : V, p v v = 0 ↔ v = 0) ∧
    (∀ u v w : V, p (u + v) w = p u w + p v w) ∧
    (∀ a : F, ∀ u v : V, p (a • u) v = a ⋅ p u v) ∧
    ∀ u v : V, p u v = star (p v u).

Example 6.3 euclidean_isInnerProduct (Euclidean inner product)
  Let n ∈ ℕ.
  Then (fun x y : {1, …, n} → F ↦ ∑ k, x k ⋅ star (y k)) is an inner product on ({1, …, n} → F).
Proof
  We claim that ∀ x : {1, …, n} → F,
      im (∑ k, x k ⋅ star (x k)) = 0 ∧ 0 ≤ re (∑ k, x k ⋅ star (x k))
    Let x : {1, …, n} → F
    We claim that ∀ k, im (x k ⋅ star (x k)) = 0
      Let k : {1, …, n}
      Then im (x k ⋅ star (x k)) = 0, as desired
        := imaginary_part_product_self (x k)
    Hence im (∑ k, x k ⋅ star (x k)) = 0
      := by rw [imaginary_part_sum, sum_equal (S := Finset.univ) (fun k _ ↦ this k), sum_zero]
    We claim that ∀ k, re (x k ⋅ star (x k)) = ‖x k‖ ^ 2
      Let k : {1, …, n}
      Then re (x k ⋅ star (x k)) = ‖x k‖ ^ 2, as desired
        := real_part_product_self (x k)
    Hence re (∑ k, x k ⋅ star (x k)) = ∑ k, ‖x k‖ ^ 2
      := by rw [real_part_sum, sum_equal (S := Finset.univ) (fun k _ ↦ this k)]
    We claim that ∀ k, 0 ≤ ‖x k‖ ^ 2
      Let k : {1, …, n}
      Then 0 ≤ ‖x k‖ ^ 2, as desired
        := by positivity
    Hence 0 ≤ re (∑ k, x k ⋅ star (x k))
      := by
        rw [‹RCLike.re (∑ k, x k ⋅ star (x k)) = ∑ k, ‖x k‖ ^ 2›]
        exact sum_nonnegative_real this
    Then im (∑ k, x k ⋅ star (x k)) = 0 ∧
        0 ≤ re (∑ k, x k ⋅ star (x k)), as desired
      := ⟨‹RCLike.im (∑ k, x k ⋅ star (x k)) = 0›, this⟩
  We have ∀ x : {1, …, n} → F,
      im (∑ k, x k ⋅ star (x k)) = 0 ∧ 0 ≤ re (∑ k, x k ⋅ star (x k)),
      and call this positive
    := this
  We claim that ∀ x : {1, …, n} → F, (∑ k, x k ⋅ star (x k)) = 0 ↔ x = 0
    Let x : {1, …, n} → F
    First suppose (∑ k, x k ⋅ star (x k)) = 0
      We have re (∑ k, x k ⋅ star (x k)) = 0
        := by rw [this, real_part_zero]
      We claim that ∀ k, re (x k ⋅ star (x k)) = ‖x k‖ ^ 2
        Let k : {1, …, n}
        Then re (x k ⋅ star (x k)) = ‖x k‖ ^ 2, as desired
          := real_part_product_self (x k)
      Hence (∑ k, ‖x k‖ ^ 2) = 0
        := by
          rw [← sum_equal (S := Finset.univ) (fun k _ ↦ this k), ← real_part_sum]
          exact ‹RCLike.re (∑ k, x k ⋅ star (x k)) = 0›
      We claim that ∀ k, 0 ≤ ‖x k‖ ^ 2
        Let k : {1, …, n}
        Then 0 ≤ ‖x k‖ ^ 2, as desired
          := by positivity
      Hence ∀ k, ‖x k‖ ^ 2 = 0
        := (sum_zero_iff_real this).mp ‹(∑ k, ‖x k‖ ^ 2) = 0›
      We claim that ∀ k, x k = 0
        Let k : {1, …, n}
        We have ‖x k‖ = 0
          := by nlinarith [‹∀ k, ‖x k‖ ^ 2 = 0› k]
        Hence x k = 0, as desired
          := (scalar_norm_zero _).mp this
      Thus x = 0, as desired
        := funext this
    Conversely, suppose x = 0
      We claim that ∀ k, x k ⋅ star (x k) = 0
        Let k : {1, …, n}
        Then x k ⋅ star (x k) = 0, as desired
          := by rw [congrFun ‹x = 0› k]; exact Arta.Almanac.RealOrComplex.zero_mul _
      Then (∑ k, x k ⋅ star (x k)) = 0, as desired
        := by rw [sum_equal (S := Finset.univ) (fun k _ ↦ this k), sum_zero]
  We have ∀ x : {1, …, n} → F, (∑ k, x k ⋅ star (x k)) = 0 ↔ x = 0,
      and call this definite
    := this
  We claim that ∀ u v w : {1, …, n} → F,
      (∑ k, (u + v) k ⋅ star (w k)) = (∑ k, u k ⋅ star (w k)) + ∑ k, v k ⋅ star (w k)
    Let u, v, w : {1, …, n} → F
    We claim that ∀ k, (u + v) k ⋅ star (w k) = u k ⋅ star (w k) + v k ⋅ star (w k)
      Let k : {1, …, n}
      Then (u + v) k ⋅ star (w k) = u k ⋅ star (w k) + v k ⋅ star (w k), as desired
        := show (u k + v k) ⋅ star (w k) = u k ⋅ star (w k) + v k ⋅ star (w k) from by ring
    Then (∑ k, (u + v) k ⋅ star (w k)) =
        (∑ k, u k ⋅ star (w k)) + ∑ k, v k ⋅ star (w k), as desired
      := by rw [sum_equal (S := Finset.univ) (fun k _ ↦ this k), sum_add_distrib]
  We have ∀ u v w : {1, …, n} → F,
      (∑ k, (u + v) k ⋅ star (w k)) = (∑ k, u k ⋅ star (w k)) + ∑ k, v k ⋅ star (w k),
      and call this additive
    := this
  We claim that ∀ a : F, ∀ u v : {1, …, n} → F,
      (∑ k, (a • u) k ⋅ star (v k)) = a ⋅ ∑ k, u k ⋅ star (v k)
    Let a ∈ F
    Let u, v : {1, …, n} → F
    We claim that ∀ k, (a • u) k ⋅ star (v k) = a ⋅ (u k ⋅ star (v k))
      Let k : {1, …, n}
      Then (a • u) k ⋅ star (v k) = a ⋅ (u k ⋅ star (v k)), as desired
        := show (a ⋅ u k) ⋅ star (v k) = a ⋅ (u k ⋅ star (v k)) from by ring
    Then (∑ k, (a • u) k ⋅ star (v k)) = a ⋅ ∑ k, u k ⋅ star (v k), as desired
      := by rw [sum_equal (S := Finset.univ) (fun k _ ↦ this k), mul_sum]
  We have ∀ a : F, ∀ u v : {1, …, n} → F,
      (∑ k, (a • u) k ⋅ star (v k)) = a ⋅ ∑ k, u k ⋅ star (v k),
      and call this homogeneous
    := this
  We claim that ∀ u v : {1, …, n} → F,
      (∑ k, u k ⋅ star (v k)) = star (∑ k, v k ⋅ star (u k))
    Let u, v : {1, …, n} → F
    We claim that ∀ k, u k ⋅ star (v k) = star (v k ⋅ star (u k))
      Let k : {1, …, n}
      Then u k ⋅ star (v k) = star (v k ⋅ star (u k)), as desired
        := by rw [conjugate_mul, conjugate_involution]; ring
    Then (∑ k, u k ⋅ star (v k)) = star (∑ k, v k ⋅ star (u k)), as desired
      := by rw [conjugate_sum]; exact sum_equal (S := Finset.univ) (fun k _ ↦ this k)
  By positive, definite, additive and homogeneous,
      (fun x y : {1, …, n} → F ↦ ∑ k, x k ⋅ star (y k)) is an inner product on ({1, …, n} → F), as desired
    := ⟨positive, definite, additive, homogeneous, this⟩

Example 6.3(b) weighted_isInnerProduct (weighted Euclidean inner product)
  Let n ∈ ℕ and c : {1, …, n} → ℝ.
  Suppose ∀ k, 0 < c k.
  Then (fun x y : {1, …, n} → F ↦ ∑ k, c k ⋅ x k ⋅ star (y k)) is an inner product on ({1, …, n} → F).
Proof
  We claim that ∀ k, 0 ≤ c k
    Let k : {1, …, n}
    Because ∀ j, 0 < c j, 0 ≤ c k, as desired
      := by linarith [‹∀ k, 0 < c k› k]
  We have ∀ k, 0 ≤ c k, and call this nonnegative
    := this
  Define D = fun (x : {1, …, n} → F) k ↦ Real.sqrt (c k) ⋅ x k
  We claim that ∀ k, (Real.sqrt (c k) : F) ≠ 0
    Let k : {1, …, n}
    Because ∀ j, 0 < c j, 0 < c k
      := ‹∀ k, 0 < c k› k
    Hence 0 < Real.sqrt (c k)
      := Arta.Almanac.Reals.sqrt_positive this
    Hence (Real.sqrt (c k) : F) ≠ 0, as desired
      := real_cast_ne_zero (by linarith)
  We have ∀ k, (Real.sqrt (c k) : F) ≠ 0, and call this nonzero
    := this
  We claim that ∀ x : {1, …, n} → F, D x = 0 ↔ x = 0
    Let x : {1, …, n} → F
    First suppose D x = 0
      We claim that ∀ k, x k = 0
        Let k : {1, …, n}
        We have Real.sqrt (c k) ⋅ x k = 0, and call this product
          := congrFun ‹D x = 0› k
        By nonzero, (Real.sqrt (c k) : F) ≠ 0
          := nonzero k
        By product, x k = 0, as desired
          := (scalar_zero_product product).resolve_left this
      Thus x = 0, as desired
        := funext this
    Conversely, suppose x = 0
      We claim that ∀ k, D x k = 0
        Let k : {1, …, n}
        We have x k = 0
          := congrFun ‹x = 0› k
        Then D x k = 0, as desired
          := show Real.sqrt (c k) ⋅ x k = 0 from
            by rw [this]; ring
      Then D x = 0, as desired
        := funext this
  We have ∀ x : {1, …, n} → F, D x = 0 ↔ x = 0, and call this definite
    := this
  We claim that ∀ x y : {1, …, n} → F, D (x + y) = D x + D y
    Let x, y : {1, …, n} → F
    We claim that ∀ k, D (x + y) k = (D x + D y) k
      Let k : {1, …, n}
      Then D (x + y) k = (D x + D y) k, as desired
        := show Real.sqrt (c k) ⋅ (x k + y k) =
          Real.sqrt (c k) ⋅ x k + Real.sqrt (c k) ⋅ y k from by ring
    Then D (x + y) = D x + D y, as desired
      := funext this
  We have ∀ x y : {1, …, n} → F, D (x + y) = D x + D y, and call this additive
    := this
  We claim that ∀ a : F, ∀ x : {1, …, n} → F, D (a • x) = a • D x
    Let a ∈ F and x : {1, …, n} → F
    We claim that ∀ k, D (a • x) k = (a • D x) k
      Let k : {1, …, n}
      Then D (a • x) k = (a • D x) k, as desired
        := show Real.sqrt (c k) ⋅ (a ⋅ x k) =
          a ⋅ (Real.sqrt (c k) ⋅ x k) from by ring
    Then D (a • x) = a • D x, as desired
      := funext this
  We have ∀ a : F, ∀ x : {1, …, n} → F, D (a • x) = a • D x, and call this homogeneous
    := this
  By 6.3, (fun x y : {1, …, n} → F ↦ ∑ k, x k ⋅ star (y k)) is an inner product on ({1, …, n} → F),
      and call this euclidean
    := euclidean_isInnerProduct n
  We claim that ∀ x : {1, …, n} → F,
      im (∑ k, D x k ⋅ star (D x k)) = 0 ∧
        0 ≤ re (∑ k, D x k ⋅ star (D x k))
    Let x : {1, …, n} → F
    By euclidean, im (∑ k, D x k ⋅ star (D x k)) = 0 ∧
        0 ≤ re (∑ k, D x k ⋅ star (D x k)), as desired
      := euclidean.1 (D x)
  We have ∀ x : {1, …, n} → F,
      im (∑ k, D x k ⋅ star (D x k)) = 0 ∧
        0 ≤ re (∑ k, D x k ⋅ star (D x k)), and call this scaledPositive
    := this
  We claim that ∀ x : {1, …, n} → F,
      (∑ k, D x k ⋅ star (D x k)) = 0 ↔ x = 0
    Let x : {1, …, n} → F
    By euclidean and definite, (∑ k, D x k ⋅ star (D x k)) = 0 ↔ x = 0, as desired
      := by rw [euclidean.2.1 (D x)]; exact definite x
  We have ∀ x : {1, …, n} → F, (∑ k, D x k ⋅ star (D x k)) = 0 ↔ x = 0,
      and call this scaledDefinite
    := this
  We claim that ∀ u v w : {1, …, n} → F,
      (∑ k, D (u + v) k ⋅ star (D w k)) =
        (∑ k, D u k ⋅ star (D w k)) + ∑ k, D v k ⋅ star (D w k)
    Let u, v, w : {1, …, n} → F
    By euclidean and additive, (∑ k, D (u + v) k ⋅ star (D w k)) =
        (∑ k, D u k ⋅ star (D w k)) + ∑ k, D v k ⋅ star (D w k), as desired
      := by rw [additive]; exact euclidean.2.2.1 (D u) (D v) (D w)
  We have ∀ u v w : {1, …, n} → F, (∑ k, D (u + v) k ⋅ star (D w k)) =
      (∑ k, D u k ⋅ star (D w k)) + ∑ k, D v k ⋅ star (D w k), and call this scaledAdditive
    := this
  We claim that ∀ a : F, ∀ u v : {1, …, n} → F,
      (∑ k, D (a • u) k ⋅ star (D v k)) = a ⋅ ∑ k, D u k ⋅ star (D v k)
    Let a ∈ F and u, v : {1, …, n} → F
    By euclidean and homogeneous, (∑ k, D (a • u) k ⋅ star (D v k)) =
        a ⋅ ∑ k, D u k ⋅ star (D v k), as desired
      := by rw [homogeneous]; exact euclidean.2.2.2.1 a (D u) (D v)
  We have ∀ a : F, ∀ u v : {1, …, n} → F,
      (∑ k, D (a • u) k ⋅ star (D v k)) = a ⋅ ∑ k, D u k ⋅ star (D v k),
      and call this scaledHomogeneous
    := this
  We claim that ∀ u v : {1, …, n} → F,
      (∑ k, D u k ⋅ star (D v k)) = star (∑ k, D v k ⋅ star (D u k))
    Let u, v : {1, …, n} → F
    By euclidean, (∑ k, D u k ⋅ star (D v k)) = star (∑ k, D v k ⋅ star (D u k)),
        as desired
      := euclidean.2.2.2.2 (D u) (D v)
  By scaledPositive, scaledDefinite, scaledAdditive and scaledHomogeneous,
      (fun x y : {1, …, n} → F ↦ ∑ k, D x k ⋅ star (D y k)) is an inner product on ({1, …, n} → F), and call this scaled
    := ⟨scaledPositive, scaledDefinite, scaledAdditive, scaledHomogeneous, this⟩
  We claim that ∀ x y : {1, …, n} → F,
      (∑ k, D x k ⋅ star (D y k)) = ∑ k, c k ⋅ x k ⋅ star (y k)
    Let x, y : {1, …, n} → F
    We claim that ∀ k, D x k ⋅ star (D y k) = c k ⋅ x k ⋅ star (y k)
      Let k : {1, …, n}
      By nonnegative, 0 ≤ c k
        := nonnegative k
      Hence Real.sqrt (c k) ^ 2 = c k
        := Arta.Almanac.Reals.sqrt_square this
      Hence (Real.sqrt (c k) : F) ^ 2 = (c k : F)
        := by rw [← real_cast_power (Real.sqrt (c k)) 2, this]
      Then D x k ⋅ star (D y k) = c k ⋅ x k ⋅ star (y k), as desired
        := show (Real.sqrt (c k) ⋅ x k) ⋅ star (Real.sqrt (c k) ⋅ y k) =
          c k ⋅ x k ⋅ star (y k) from
            by rw [conjugate_mul, conjugate_real, ← this]; ring
    Then (∑ k, D x k ⋅ star (D y k)) = ∑ k, c k ⋅ x k ⋅ star (y k), as desired
      := sum_equal (S := Finset.univ) (fun k _ ↦ this k)
  We have ∀ x y : {1, …, n} → F,
      (∑ k, D x k ⋅ star (D y k)) = ∑ k, c k ⋅ x k ⋅ star (y k),
      and call this formula
    := this
  We claim that ∀ x : {1, …, n} → F,
      (fun y ↦ ∑ k, D x k ⋅ star (D y k)) = fun y ↦ ∑ k, c k ⋅ x k ⋅ star (y k)
    Let x : {1, …, n} → F
    By formula, (fun y ↦ ∑ k, D x k ⋅ star (D y k)) =
        (fun y ↦ ∑ k, c k ⋅ x k ⋅ star (y k)), as desired
      := funext (fun y ↦ formula x y)
  Hence (fun x y : {1, …, n} → F ↦ ∑ k, D x k ⋅ star (D y k)) =
      (fun x y : {1, …, n} → F ↦ ∑ k, c k ⋅ x k ⋅ star (y k))
    := funext this
  By scaled, (fun x y : {1, …, n} → F ↦ ∑ k, c k ⋅ x k ⋅ star (y k)) is an inner product on ({1, …, n} → F),
      as desired
    := by rw [← this]; exact scaled

end InnerProducts

Definition 6.4 InnerProductSpace (inner product space)
  Let F : outParam RealOrComplex.
  An inner product space over F is a vector space V over F together with
    an inner product, written ⟪u, v⟫ ∈ F, for u, v ∈ V,
  such that
    (inner product laws) (fun u v ↦ ⟪u, v⟫) is an inner product on V.

Throughout, let V be an inner product space over F.

@[junk_condition]
theorem inner_self_nonnegative (v : V) : 0 ≤ re ⟪v, v⟫ := by
  Then 0 ≤ re ⟪v, v⟫, as desired
    := (InnerProductSpace.inner_product_laws.1 v).2

Theorem inner_definite
  Let v ∈ V.
  Then ⟪v, v⟫ = 0 ↔ v = 0.
Proof
  Then ⟪v, v⟫ = 0 ↔ v = 0, as desired
    := InnerProductSpace.inner_product_laws.2.1 v

Theorem inner_add_first
  Let u, v, w ∈ V.
  Then ⟪u + v, w⟫ = ⟪u, w⟫ + ⟪v, w⟫.
Proof
  Then ⟪u + v, w⟫ = ⟪u, w⟫ + ⟪v, w⟫, as desired
    := InnerProductSpace.inner_product_laws.2.2.1 u v w

Theorem inner_smul_first
  Let a ∈ F and u, v ∈ V.
  Then ⟪a • u, v⟫ = a ⋅ ⟪u, v⟫.
Proof
  Then ⟪a • u, v⟫ = a ⋅ ⟪u, v⟫, as desired
    := InnerProductSpace.inner_product_laws.2.2.2.1 a u v

Theorem inner_conjugate_symmetry
  Let u, v ∈ V.
  Then ⟪u, v⟫ = star ⟪v, u⟫.
Proof
  Then ⟪u, v⟫ = star ⟪v, u⟫, as desired
    := InnerProductSpace.inner_product_laws.2.2.2.2 u v

Theorem 6.6 inner_basic (basic properties of an inner product)
  the following hold:
    (a) ∀ v : V, ∃ T : LinearMap V F, ∀ u : V, T u = ⟪u, v⟫;
    (b) ∀ v : V, ⟪0, v⟫ = 0;
    (c) ∀ v : V, ⟪v, 0⟫ = 0;
    (d) ∀ u v w : V, ⟪u, v + w⟫ = ⟪u, v⟫ + ⟪u, w⟫;
    (e) ∀ a : F, ∀ u v : V, ⟪u, a • v⟫ = star a ⋅ ⟪u, v⟫.
Proof of (a)
  Let v ∈ V
  Choose T : LinearMap V F such that ∀ u : V, T u = ⟪u, v⟫
    := ⟨⟨fun u ↦ ⟪u, v⟫, fun u w ↦ inner_add_first u w v,
      fun a u ↦ inner_smul_first a u v⟩, fun u ↦ rfl⟩
  Take T
  Then ∀ u : V, T u = ⟪u, v⟫, as desired
    := this
Proof of (b)
  Let v ∈ V
  By (a), choose T : LinearMap V F such that ∀ u : V, T u = ⟪u, v⟫
    := (‹∀ v : V, ∃ T : LinearMap V F, ∀ u : V, T u = ⟪u, v⟫› v)
  By 3.10, ⟪0, v⟫ = 0, as desired
    := by rw [← this 0, linear_map_zero T]
Proof of (c)
  Let v ∈ V
  We have ⟪v, 0⟫ = star ⟪0, v⟫
    := inner_conjugate_symmetry v 0
  By (b), ⟪v, 0⟫ = 0, as desired
    := by rw [this, ‹∀ v : V, ⟪0, v⟫ = 0› v, Arta.Almanac.RealOrComplex.conjugate_zero]
Proof of (d)
  Let u, v, w ∈ V
  We have ⟪u, v + w⟫ = star ⟪v + w, u⟫
                       := inner_conjugate_symmetry u (v + w)
                     = star (⟪v, u⟫ + ⟪w, u⟫)
                       := by rw [inner_add_first]
                     = star ⟪v, u⟫ + star ⟪w, u⟫
                       := conjugate_add _ _
                     = ⟪u, v⟫ + ⟪u, w⟫, as desired
                       := by rw [← inner_conjugate_symmetry, ← inner_conjugate_symmetry]
Proof of (e)
  Let a ∈ F
  Let u, v ∈ V
  We have ⟪u, a • v⟫ = star ⟪a • v, u⟫
                       := inner_conjugate_symmetry u (a • v)
                     = star (a ⋅ ⟪v, u⟫)
                       := by rw [inner_smul_first]
                     = star a ⋅ star ⟪v, u⟫
                       := Arta.Almanac.RealOrComplex.conjugate_mul a _
                     = star a ⋅ ⟪u, v⟫, as desired
                       := by rw [← inner_conjugate_symmetry]

Theorem inner_subtract_first
  Let u, w, v ∈ V.
  Then ⟪u - w, v⟫ = ⟪u, v⟫ - ⟪w, v⟫.
Proof
  We have u - w = u + -w
    := rfl
  Then ⟪u - w, v⟫ = ⟪u, v⟫ - ⟪w, v⟫, as desired
    := by rw [this, inner_add_first, ← neg_one_smul w, inner_smul_first]; ring

Theorem inner_subtract_second
  Let u, v, w ∈ V.
  Then ⟪u, v - w⟫ = ⟪u, v⟫ - ⟪u, w⟫.
Proof
  We have v - w = v + -w
    := rfl
  Then ⟪u, v - w⟫ = ⟪u, v⟫ - ⟪u, w⟫, as desired
    := by rw [this, inner_basic.2.2.2.1, ← neg_one_smul w,
      inner_basic.2.2.2.2, conjugate_neg_one]; ring

Theorem inner_sum_first
  Let X be a set.
  Let S : Finset X and u : X → V and v ∈ V.
  Then ⟪∑ k ∈ S, u k, v⟫ = ∑ k ∈ S, ⟪u k, v⟫.
Proof
  By 6.6, ⟪0, v⟫ = 0
    := inner_basic.2.1 v
  Hence ⟪∑ k ∈ S, u k, v⟫ = ∑ k ∈ S, ⟪u k, v⟫, as desired using sum_map
    := sum_map (f := fun w : V ↦ ⟪w, v⟫) S u this
      (fun x y ↦ inner_add_first x y v)

Theorem inner_sum_second
  Let X be a set.
  Let S : Finset X and v ∈ V and u : X → V.
  Then ⟪v, ∑ k ∈ S, u k⟫ = ∑ k ∈ S, ⟪v, u k⟫.
Proof
  By 6.6, ⟪v, 0⟫ = 0
    := inner_basic.2.2.1 v
  By 6.6, ⟪v, ∑ k ∈ S, u k⟫ = ∑ k ∈ S, ⟪v, u k⟫, as desired
    := sum_map (f := fun w : V ↦ ⟪v, w⟫) S u this
      (fun x y ↦ inner_basic.2.2.2.1 v x y)

Definition 6.7 vectorNorm (norm)
  Let v ∈ V.
  Define vectorNorm v = √(re ⟪v, v⟫).

noncomputable instance (priority := 1100) innerSpaceNorm {F : RealOrComplex} {V : Type*}
    [Arta.Standing.Scalars V F] [InnerProductSpace V F] : Norm V :=
  ⟨vectorNorm⟩

Theorem norm_nonnegative
  Let v ∈ V.
  Then 0 ≤ ‖v‖.
Proof
  We have 0 ≤ re ⟪v, v⟫
    := inner_self_nonnegative v
  Then 0 ≤ ‖v‖, as desired
    := Arta.Almanac.Reals.square_root_nonnegative this

Theorem norm_sq_real
  Let v ∈ V.
  Then ‖v‖ ^ 2 = re ⟪v, v⟫.
Proof
  We have 0 ≤ re ⟪v, v⟫
    := inner_self_nonnegative v
  Then ‖v‖ ^ 2 = re ⟪v, v⟫, as desired
    := Arta.Almanac.Reals.square_root_squared this

Theorem norm_sq_eq_inner
  Let v ∈ V.
  Then ‖v‖ ^ 2 = ⟪v, v⟫.
Proof
  We have im ⟪v, v⟫ = 0
    := (InnerProductSpace.inner_product_laws.1 v).1
  Hence re ⟪v, v⟫ = ⟪v, v⟫
    := cast_real_part this
  Then ‖v‖ ^ 2 = ⟪v, v⟫, as desired
    := by rw [← real_cast_power, norm_sq_real]; exact this

Theorem 6.9 norm_basic (basic properties of the norm)
  Let v ∈ V.
  Then the following hold:
    (a) ‖v‖ = 0 ↔ v = 0;
    (b) ∀ a : F, ‖a • v‖ = ‖a‖ ⋅ ‖v‖.
Proof of (a)
  We have 0 ≤ re ⟪v, v⟫
    := inner_self_nonnegative v
  We have ‖v‖ = 0 ↔ re ⟪v, v⟫ = 0
    := Arta.Almanac.Reals.square_root_zero this
  We have im ⟪v, v⟫ = 0
    := (InnerProductSpace.inner_product_laws.1 v).1
  Hence re ⟪v, v⟫ = ⟪v, v⟫
    := cast_real_part this
  Then ‖v‖ = 0 ↔ v = 0, as desired
    := by rw [‹‖v‖ = 0 ↔ RCLike.re ⟪v, v⟫ = 0›,
      ← real_cast_eq_zero (F := F), this, inner_definite]
Proof of (b)
  Let a ∈ F
  We have ‖a • v‖ ^ 2 = ⟪a • v, a • v⟫
                        := norm_sq_eq_inner _
                      = a ⋅ ⟪v, a • v⟫
                        := inner_smul_first _ _ _
                      = a ⋅ star a ⋅ ⟪v, v⟫
                        := by rw [inner_basic.2.2.2.2]; ring
                      = ‖a‖ ^ 2 ⋅ ‖v‖ ^ 2
                        := by rw [multiply_conjugate, norm_sq_eq_inner]
  Hence ‖a • v‖ ^ 2 = ‖a‖ ^ 2 ⋅ ‖v‖ ^ 2
    := (real_cast_injective (F := F) _ _).mp
      (by rw [real_cast_power, real_cast_product, real_cast_power, real_cast_power]; exact this)
  We have 0 ≤ ‖a • v‖
    := norm_nonnegative (a • v)
  We have 0 ≤ ‖a‖ ⋅ ‖v‖
    := by nlinarith [scalar_norm_nonnegative a, norm_nonnegative v]
  Then ‖a • v‖ = ‖a‖ ⋅ ‖v‖, as desired
    := (Arta.Almanac.Reals.nonnegative_square_equality ‹0 ≤ ‖a • v‖› this).mp
      (by rw [‹‖a • v‖ ^ 2 = ‖a‖ ^ 2 ⋅ ‖v‖ ^ 2›]; ring)

@[junk_condition]
theorem norm_coe_ne_zero (v : V) (hv : v ≠ 0) : (‖v‖ : F) ≠ 0 := by
  We claim that ‖v‖ ≠ 0
    Suppose for a contradiction that ‖v‖ = 0
    By 6.9, v = 0, a contradiction
      := (norm_basic (v := v)).1.mp this
  Then (‖v‖ : F) ≠ 0, as desired
    := real_cast_ne_zero this

@[junk_condition]
theorem norm_sq_ne_zero (v : V) (hv : v ≠ 0) : (‖v‖ : F) ^ 2 ≠ 0 := by
  By norm_coe_ne_zero, (‖v‖ : F) ≠ 0
    := norm_coe_ne_zero v hv
  Then (‖v‖ : F) ^ 2 ≠ 0, as desired
    := nonzero_power 2 this

Definition 6.10 IsOrthogonal (orthogonal)
  Let u, v ∈ V.
  u is orthogonal to v iff ⟪u, v⟫ = 0.

Theorem 6.11 orthogonality_zero (orthogonality and zero)
  the following hold:
    (a) ∀ v : V, 0 is orthogonal to v;
    (b) ∀ v : V, v is orthogonal to v ↔ v = 0.
Proof of (a)
  Let v ∈ V
  By 6.6, 0 is orthogonal to v, as desired
    := inner_basic.2.1 v
Proof of (b)
  Let v ∈ V
  By inner_definite, v is orthogonal to v ↔ v = 0, as desired
    := inner_definite v

Theorem 6.12 pythagoras (Pythagorean theorem)
  Let u, v ∈ V.
  Suppose u is orthogonal to v.
  Then ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2.
Proof
  We have ⟪u, v⟫ = 0
    := ‹IsOrthogonal u v›
  We have ⟪v, u⟫ = 0
    := by rw [inner_conjugate_symmetry, this, conjugate_zero]
  We have ‖u + v‖ ^ 2 = ⟪u + v, u + v⟫
                        := norm_sq_eq_inner _
                      = (⟪u, u⟫ + ⟪u, v⟫) + (⟪v, u⟫ + ⟪v, v⟫)
                        := by rw [inner_add_first, inner_basic.2.2.2.1, inner_basic.2.2.2.1]
                      = ‖u‖ ^ 2 + ‖v‖ ^ 2
                        := by rw [‹⟪u, v⟫ = 0›, ‹⟪v, u⟫ = 0›, ← norm_sq_eq_inner, ← norm_sq_eq_inner]; ring
  Hence ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2, as desired
    := (real_cast_injective (F := F) _ _).mp
      (by rw [real_cast_power, real_cast_sum, real_cast_power, real_cast_power]; exact this)

Theorem 6.13 orthogonal_decomposition (an orthogonal decomposition)
  Let u, v ∈ V.
  Suppose v ≠ 0.
  Let c ∈ F and w ∈ V.
  Suppose c = ⟪u, v⟫ / ‖v‖ ^ 2 and w = u - c • v.
  Then u = c • v + w ∧ w is orthogonal to v.
Proof
  By 6.9, ‖v‖ = 0 ↔ v = 0
    := (norm_basic v).1
  We have ‖v‖ ≠ 0
    := mt this.mp ‹v ≠ 0›
  Hence (‖v‖ : F) ≠ 0
    := real_cast_ne_zero this
  We have u = c • v + w
    := by rw [‹w = u - c • v›]; exact (add_difference u (c • v)).symm
  We have ⟪w, v⟫ = ⟪u, v⟫ - c ⋅ ⟪v, v⟫
                   := by rw [‹w = u - c • v›, inner_subtract_first, inner_smul_first]
                 = ⟪u, v⟫ - (⟪u, v⟫ / ‖v‖ ^ 2) ⋅ ‖v‖ ^ 2
                   := by rw [‹c = ⟪u, v⟫ / ‖v‖ ^ 2›, norm_sq_eq_inner]
                 = 0
                   := by rw [quotient_multiply_square _ ‹(‖v‖ : F) ≠ 0›]; ring
  Thus u = c • v + w ∧ w is orthogonal to v, as desired
    := ⟨‹u = c • v + w›, this⟩

Theorem inner_norm_symmetry
  Let u, v ∈ V.
  Then ‖⟪u, v⟫‖ = ‖⟪v, u⟫‖.
Proof
  Then ‖⟪u, v⟫‖ = ‖⟪v, u⟫‖, as desired
    := by rw [inner_conjugate_symmetry u v, scalar_norm_conjugate]

Theorem inner_multiple_norm
  Let a ∈ F and v ∈ V.
  Then ‖⟪a • v, v⟫‖ = ‖a • v‖ ⋅ ‖v‖.
Proof
  We have 0 ≤ ‖v‖
    := norm_nonnegative v
  We have ‖⟪a • v, v⟫‖ = ‖a ⋅ ⟪v, v⟫‖
                         := by rw [inner_smul_first]
                       = ‖a‖ ⋅ ‖(‖v‖ : F) ^ 2‖
                         := by rw [scalar_norm_product, norm_sq_eq_inner]
                       = ‖a‖ ⋅ ‖v‖ ^ 2
                         := by rw [scalar_norm_power, scalar_norm_real ‹0 ≤ ‖v‖›]
                       = ‖a • v‖ ⋅ ‖v‖, as desired
                         := by rw [(norm_basic v).2 a]; ring

Theorem 6.14 cauchy_schwarz (Cauchy–Schwarz inequality)
  Let u, v ∈ V.
  Then ‖⟪u, v⟫‖ ≤ ‖u‖ ⋅ ‖v‖ ∧
    (‖⟪u, v⟫‖ = ‖u‖ ⋅ ‖v‖ ↔
      (∃ a : F, u = a • v) ∨ ∃ a : F, v = a • u).
Proof
  We consider the cases of v = 0
  Case v = 0
    We have ‖v‖ = 0
      := ((norm_basic v).1).mpr this
    We have ‖⟪u, v⟫‖ = 0
      := by rw [‹v = 0›, inner_basic.2.2.1]; exact (scalar_norm_zero _).mpr rfl
    Hence ‖⟪u, v⟫‖ = ‖u‖ ⋅ ‖v‖
      := by rw [‹‖v‖ = 0›]; nlinarith
    We have v = 0 • u
      := by rw [zero_smul]; exact ‹v = 0›
    Then ‖⟪u, v⟫‖ ≤ ‖u‖ ⋅ ‖v‖ ∧
        (‖⟪u, v⟫‖ = ‖u‖ ⋅ ‖v‖ ↔
          (∃ a : F, u = a • v) ∨ ∃ a : F, v = a • u), as desired
      := ⟨by linarith [‹‖⟪u, v⟫‖ = ‖u‖ ⋅ ‖v‖›],
        ⟨fun _ ↦ Or.inr ⟨0, this⟩, fun _ ↦ ‹‖⟪u, v⟫‖ = ‖u‖ ⋅ ‖v‖›⟩⟩
  Case v ≠ 0
    By 6.9, ‖v‖ = 0 ↔ v = 0
      := (norm_basic v).1
    We have ‖v‖ ≠ 0
      := mt this.mp ‹v ≠ 0›
    We have (‖v‖ : F) ≠ 0
      := real_cast_ne_zero ‹‖v‖ ≠ 0›
    We have (‖v‖ : F) ^ 2 ≠ 0
      := nonzero_power 2 this
    Define c = ⟪u, v⟫ / ‖v‖ ^ 2
    Define w = u - c • v
    By 6.13, u = c • v + w ∧ w is orthogonal to v
      := orthogonal_decomposition ‹v ≠ 0› rfl rfl
    We have ⟪c • v, w⟫ = 0
      := by rw [inner_smul_first, inner_conjugate_symmetry v w, this.2, conjugate_zero]; ring
    By 6.12, ‖u‖ ^ 2 = ‖c • v‖ ^ 2 + ‖w‖ ^ 2
      := by rw [‹u = c • v + w ∧ IsOrthogonal w v›.1]; exact pythagoras this
    We have ‖u‖ ^ 2 ⋅ ‖v‖ ^ 2 = (‖c • v‖ ^ 2 + ‖w‖ ^ 2) ⋅ ‖v‖ ^ 2
      := congrArg (fun r : ℝ ↦ r ⋅ ‖v‖ ^ 2) this
    We have 0 ≤ ‖v‖
      := norm_nonnegative v
    We have ‖c‖ = ‖⟪u, v⟫‖ / ‖v‖ ^ 2
      := by simp only [c]; rw [scalar_norm_quotient _ ‹(‖v‖ : F) ^ 2 ≠ 0›,
        scalar_norm_power, scalar_norm_real ‹0 ≤ ‖v‖›]
    Hence ‖c • v‖ ⋅ ‖v‖ = ‖⟪u, v⟫‖
      := by
        rw [(norm_basic v).2 c, this]
        exact Arta.Almanac.Reals.divide_square_twice _ ‹‖v‖ ≠ 0›
    We have (‖c • v‖ ⋅ ‖v‖) ^ 2 = ‖⟪u, v⟫‖ ^ 2
      := congrArg (fun r : ℝ ↦ r ^ 2) this
    Hence ‖u‖ ^ 2 ⋅ ‖v‖ ^ 2 = ‖⟪u, v⟫‖ ^ 2 + ‖w‖ ^ 2 ⋅ ‖v‖ ^ 2,
        and call this decomposition
      := by nlinarith [‹‖u‖ ^ 2 ⋅ ‖v‖ ^ 2 = (‖c • v‖ ^ 2 + ‖w‖ ^ 2) ⋅ ‖v‖ ^ 2›]
    We have 0 ≤ ‖w‖ ^ 2 ⋅ ‖v‖ ^ 2
      := by positivity
    We have 0 ≤ ‖⟪u, v⟫‖
      := scalar_norm_nonnegative _
    We have 0 ≤ ‖u‖ ⋅ ‖v‖
      := by nlinarith [norm_nonnegative u, norm_nonnegative v]
    By decomposition, ‖⟪u, v⟫‖ ^ 2 ≤ (‖u‖ ⋅ ‖v‖) ^ 2
      := by nlinarith only [decomposition, ‹0 ≤ ‖w‖ ^ 2 ⋅ ‖v‖ ^ 2›]
    Hence ‖⟪u, v⟫‖ ≤ ‖u‖ ⋅ ‖v‖, and call this inequality
      := (Arta.Almanac.Reals.nonnegative_square_comparison ‹0 ≤ ‖⟪u, v⟫‖›
        ‹0 ≤ ‖u‖ ⋅ ‖v‖›).mp this
    We claim that ‖⟪u, v⟫‖ = ‖u‖ ⋅ ‖v‖ ↔
        (∃ a : F, u = a • v) ∨ ∃ a : F, v = a • u
      First suppose ‖⟪u, v⟫‖ = ‖u‖ ⋅ ‖v‖
        We have ‖⟪u, v⟫‖ ^ 2 = (‖u‖ ⋅ ‖v‖) ^ 2
          := congrArg (fun r : ℝ ↦ r ^ 2) this
        By decomposition, ‖w‖ ^ 2 ⋅ ‖v‖ ^ 2 = 0
          := by nlinarith only [decomposition, this]
        Hence ‖w‖ = 0
          := Arta.Almanac.Reals.square_product_zero ‹‖v‖ ≠ 0› this
        By 6.9, w = 0
          := ((norm_basic w).1).mp this
        We have u = c • v
          := by rw [‹u = c • v + w ∧ IsOrthogonal w v›.1, this,
            VectorSpace.additive_identity]
        Thus (∃ a : F, u = a • v) ∨ ∃ a : F, v = a • u, as desired
          := Or.inl ⟨c, this⟩
      Conversely, suppose (∃ a : F, u = a • v) ∨ ∃ a : F, v = a • u
        We consider the cases of ∃ a : F, u = a • v
        Case ∃ a : F, u = a • v
          Choose a ∈ F such that u = a • v
            := this
          Then ‖⟪u, v⟫‖ = ‖u‖ ⋅ ‖v‖, as desired
            := by rw [this]; exact inner_multiple_norm a v
        Case ¬ ∃ a : F, u = a • v
          Choose a ∈ F such that v = a • u
            := Or.resolve_left ‹(∃ a : F, u = a • v) ∨ ∃ a : F, v = a • u› this
          We have ‖⟪v, u⟫‖ = ‖v‖ ⋅ ‖u‖
            := by rw [this]; exact inner_multiple_norm a u
          Then ‖⟪u, v⟫‖ = ‖u‖ ⋅ ‖v‖, as desired
            := by rw [inner_norm_symmetry, this]; ring
    By inequality, ‖⟪u, v⟫‖ ≤ ‖u‖ ⋅ ‖v‖ ∧
        (‖⟪u, v⟫‖ = ‖u‖ ⋅ ‖v‖ ↔
          (∃ a : F, u = a • v) ∨ ∃ a : F, v = a • u), as desired
      := ⟨inequality, this⟩

Theorem real_multiple_of_real_inner
  Let u, v ∈ V and a ∈ F.
  Suppose u = a • v.
  Suppose re ⟪u, v⟫ = ‖u‖ ⋅ ‖v‖.
  Then ∃ r : ℝ, 0 ≤ r ∧ u = (r : F) • v.
Proof
  We consider the cases of v = 0
  Case v = 0
    Take 0
      := by norm_num
    We have u = 0
      := by rw [‹u = a • v›, this, smul_zero]
    Then 0 ≤ (0 : ℝ) ∧ u = ((0 : ℝ) : F) • v, as desired
      := ⟨by norm_num, by rw [real_cast_zero, zero_smul]; exact this⟩
  Case v ≠ 0
    By 6.9, ‖v‖ = 0 ↔ v = 0
      := (norm_basic v).1
    We have ‖v‖ ≠ 0
      := mt this.mp ‹v ≠ 0›
    We have re ⟪u, v⟫ = re a ⋅ ‖v‖ ^ 2
      := by rw [‹u = a • v›, inner_smul_first, ← norm_sq_eq_inner,
        ← real_cast_power, real_part_multiply_real]
    We have ‖u‖ ⋅ ‖v‖ = ‖a‖ ⋅ ‖v‖ ^ 2
      := by rw [‹u = a • v›, (norm_basic v).2 a]; ring
    Hence re a ⋅ ‖v‖ ^ 2 = ‖a‖ ⋅ ‖v‖ ^ 2
      := by rw [← ‹RCLike.re ⟪u, v⟫ = RCLike.re a ⋅ ‖v‖ ^ 2›,
        ‹RCLike.re ⟪u, v⟫ = ‖u‖ ⋅ ‖v‖›, this]
    Hence re a = ‖a‖
      := Arta.Almanac.Reals.cancel_square_factor ‹‖v‖ ≠ 0› this
    We have re a = a
      := real_of_real_part_equals_norm this
    Take ‖a‖
      := scalar_norm_nonnegative a
    Then 0 ≤ ‖a‖ ∧ u = (‖a‖ : F) • v, as desired
      := ⟨scalar_norm_nonnegative a,
        by rw [‹u = a • v›, ← ‹RCLike.re a = ‖a‖›, ‹RCLike.re a = a›]⟩

Theorem norm_add_real_multiple
  Let r ∈ ℝ and v ∈ V.
  Suppose 0 ≤ r.
  Then ‖(r : F) • v + v‖ = ‖(r : F) • v‖ + ‖v‖.
Proof
  We have (r : F) • v + v = ((r + 1 : ℝ) : F) • v
    := by rw [real_cast_sum, real_cast_one, VectorSpace.distributivity_over_scalars,
      VectorSpace.multiplicative_identity]
  We have 0 ≤ r + 1
    := by linarith
  Then ‖(r : F) • v + v‖ = ‖(r : F) • v‖ + ‖v‖, as desired
    := by rw [‹(r : F) • v + v = ((r + 1 : ℝ) : F) • v›,
      (norm_basic v).2, (norm_basic v).2,
      scalar_norm_real ‹0 ≤ r + 1›, scalar_norm_real ‹0 ≤ r›]; ring

Theorem 6.17 triangle_inequality (triangle inequality)
  Let u, v ∈ V.
  Then ‖u + v‖ ≤ ‖u‖ + ‖v‖ ∧
    (‖u + v‖ = ‖u‖ + ‖v‖ ↔
      (∃ a : ℝ, 0 ≤ a ∧ u = (a : F) • v) ∨
      ∃ a : ℝ, 0 ≤ a ∧ v = (a : F) • u).
Proof
  We have ‖u + v‖ ^ 2 = re ⟪u + v, u + v⟫
                        := norm_sq_real _
                      = re ⟪u, u⟫ + re ⟪v, v⟫ + 2 ⋅ re ⟪u, v⟫
                        := by rw [inner_add_first, inner_basic.2.2.2.1, inner_basic.2.2.2.1,
                          real_part_add, real_part_add, real_part_add, inner_conjugate_symmetry v u,
                          real_part_conjugate]; ring
                      = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 ⋅ re ⟪u, v⟫
                        := by rw [norm_sq_real, norm_sq_real]
  We have ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 ⋅ re ⟪u, v⟫,
      and call this expansion
    := this
  We have 0 ≤ ‖u + v‖
    := norm_nonnegative (u + v)
  We have 0 ≤ ‖u‖ + ‖v‖
    := by linarith [norm_nonnegative u, norm_nonnegative v]
  We have re ⟪u, v⟫ ≤ ‖⟪u, v⟫‖
    := real_part_le_norm _
  By 6.14, ‖⟪u, v⟫‖ ≤ ‖u‖ ⋅ ‖v‖
    := (cauchy_schwarz u v).1
  By expansion, ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2
    := by nlinarith only [expansion, ‹RCLike.re ⟪u, v⟫ ≤ ‖⟪u, v⟫‖›, this]
  Hence ‖u + v‖ ≤ ‖u‖ + ‖v‖, and call this inequality
    := (Arta.Almanac.Reals.nonnegative_square_comparison ‹0 ≤ ‖u + v‖› ‹0 ≤ ‖u‖ + ‖v‖›).mp this
  We claim that ‖u + v‖ = ‖u‖ + ‖v‖ ↔
      (∃ a : ℝ, 0 ≤ a ∧ u = (a : F) • v) ∨
        ∃ a : ℝ, 0 ≤ a ∧ v = (a : F) • u
    First suppose ‖u + v‖ = ‖u‖ + ‖v‖
      We have ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2
        := congrArg (fun r : ℝ ↦ r ^ 2) this
      By expansion, re ⟪u, v⟫ = ‖u‖ ⋅ ‖v‖
        := by nlinarith only [expansion, this]
      We have ‖⟪u, v⟫‖ = ‖u‖ ⋅ ‖v‖
        := by linarith only [this, ‹RCLike.re ⟪u, v⟫ ≤ ‖⟪u, v⟫‖›,
          ‹‖⟪u, v⟫‖ ≤ ‖u‖ ⋅ ‖v‖›]
      By 6.14, (∃ a : F, u = a • v) ∨ ∃ a : F, v = a • u
        := (cauchy_schwarz u v).2.mp this
      We consider the cases of ∃ a : F, u = a • v
      Case ∃ a : F, u = a • v
        Choose a ∈ F such that u = a • v
          := this
        Then (∃ r : ℝ, 0 ≤ r ∧ u = (r : F) • v) ∨
            ∃ r : ℝ, 0 ≤ r ∧ v = (r : F) • u, as desired
          := Or.inl (real_multiple_of_real_inner this ‹RCLike.re ⟪u, v⟫ = ‖u‖ ⋅ ‖v‖›)
      Case ¬ ∃ a : F, u = a • v
        Choose a ∈ F such that v = a • u
          := Or.resolve_left ‹(∃ a : F, u = a • v) ∨ ∃ a : F, v = a • u› this
        We have re ⟪v, u⟫ = ‖v‖ ⋅ ‖u‖
          := by rw [inner_conjugate_symmetry v u, real_part_conjugate,
            ‹RCLike.re ⟪u, v⟫ = ‖u‖ ⋅ ‖v‖›]; ring
        Then (∃ r : ℝ, 0 ≤ r ∧ u = (r : F) • v) ∨
            ∃ r : ℝ, 0 ≤ r ∧ v = (r : F) • u, as desired
          := Or.inr (real_multiple_of_real_inner ‹v = a • u› this)
    Conversely, suppose (∃ a : ℝ, 0 ≤ a ∧ u = (a : F) • v) ∨
        ∃ a : ℝ, 0 ≤ a ∧ v = (a : F) • u
      We consider the cases of ∃ a : ℝ, 0 ≤ a ∧ u = (a : F) • v
      Case ∃ a : ℝ, 0 ≤ a ∧ u = (a : F) • v
        Choose a ∈ ℝ such that 0 ≤ a ∧ u = (a : F) • v
          := this
        Then ‖u + v‖ = ‖u‖ + ‖v‖, as desired
          := by rw [this.2]; exact norm_add_real_multiple v this.1
      Case ¬ ∃ a : ℝ, 0 ≤ a ∧ u = (a : F) • v
        Choose a ∈ ℝ such that 0 ≤ a ∧ v = (a : F) • u
          := Or.resolve_left ‹(∃ a : ℝ, 0 ≤ a ∧ u = (a : F) • v) ∨
            ∃ a : ℝ, 0 ≤ a ∧ v = (a : F) • u› this
        We have ‖v + u‖ = ‖v‖ + ‖u‖
          := by rw [this.2]; exact norm_add_real_multiple u this.1
        Then ‖u + v‖ = ‖u‖ + ‖v‖, as desired
          := by rw [VectorSpace.commutativity u v, this]; ring
  By inequality, ‖u + v‖ ≤ ‖u‖ + ‖v‖ ∧
      (‖u + v‖ = ‖u‖ + ‖v‖ ↔
        (∃ a : ℝ, 0 ≤ a ∧ u = (a : F) • v) ∨
          ∃ a : ℝ, 0 ≤ a ∧ v = (a : F) • u), as desired
    := ⟨inequality, this⟩

Theorem 6.21 parallelogram (parallelogram equality)
  Let u, v ∈ V.
  Then ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2).
Proof
  We have ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 =
                                      ⟪u + v, u + v⟫ + ⟪u - v, u - v⟫
                                      := by rw [norm_sq_eq_inner, norm_sq_eq_inner]
                                    = (⟪u, u⟫ + ⟪u, v⟫ + (⟪v, u⟫ + ⟪v, v⟫)) +
                                        ((⟪u, u⟫ - ⟪u, v⟫) - (⟪v, u⟫ - ⟪v, v⟫))
                                      := by rw [inner_add_first, inner_basic.2.2.2.1, inner_basic.2.2.2.1,
                                        inner_subtract_first, inner_subtract_second, inner_subtract_second]
                                    = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2)
                                      := by rw [norm_sq_eq_inner, norm_sq_eq_inner]; ring
  Hence ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2), as desired
    := (real_cast_injective (F := F) _ _).mp
      (by rw [real_cast_sum, real_cast_power, real_cast_power, real_cast_product,
        real_cast_sum, real_cast_power, real_cast_power, real_cast_two]; exact this)

end Corpus.Axler
