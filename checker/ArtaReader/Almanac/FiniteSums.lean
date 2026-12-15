import ArtaReader.Almanac.FiniteSets
import ArtaReader.Almanac.Reals
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.List

open Arta.Almanac.Sets

namespace Arta.Almanac.FiniteSums

open HAdd renaming hAdd → addition
open Zero (zero)
open Finsupp renaming prod → product

open Arta.Almanac.Functions

open Arta.Almanac.Sets

arta_chunk


attribute [local phrase "M is a commutative monoid"] CommMonoid
attribute [local phrase "α is a Mathlib commutative ring"] CommRing

attribute [local phrase "G is a commutative group"] CommGroup

attribute [local phrase "K is a field"] Field

attribute [local phrase "M is an additive commutative monoid"] AddCommMonoid
attribute [local phrase "α is partially ordered"] PartialOrder
attribute [local phrase "α is an ordered additive monoid"] IsOrderedAddMonoid
attribute [local phrase "α is a semiring"] Semiring
attribute [local phrase "G is an additive commutative group"] AddCommGroup
attribute [local phrase "A is an additive group"] AddGroup
attribute [local phrase "K is a division ring"] DivisionRing
attribute [local phrase "M acts on α"] SMul

open scoped BigOperators
open Finset

section Additive

variable {X Y A : Type*}
Throughout, suppose A is an additive commutative monoid.

Theorem sum_add_distrib
  Let S : Finset X and f, g : X → A.
  Then ∑ i ∈ S, (f i + g i) = (∑ i ∈ S, f i) + ∑ i ∈ S, g i.
Proof
  Then ∑ i ∈ S, (f i + g i) = (∑ i ∈ S, f i) + ∑ i ∈ S, g i, as desired
    := Finset.sum_add_distrib

Theorem sum_zero
  Let S : Finset X.
  Then ∑ _i ∈ S, (0 : A) = 0.
Proof
  Then ∑ _i ∈ S, (0 : A) = 0, as desired
    := Finset.sum_const_zero

Theorem sum_single
  Let n ∈ ℕ and j : Fin n and a ∈ A.
  Then ∑ i : Fin n, (if i = j then a else 0) = a.
Proof
  Then ∑ i : Fin n, (if i = j then a else 0) = a, as desired
    := Fintype.sum_ite_eq' j (fun _ ↦ a)



Theorem sum_one
  Let A be a set.
  Suppose A is an additive commutative monoid.
  Let f : Fin 1 → A.
  Then (∑ i, f i) = f 0.
Proof
  Then (∑ i, f i) = f 0, as desired
    := Fin.sum_univ_one f

Theorem sum_remove_index
  Let A be a set.
  Suppose A is an additive commutative monoid.
  Let n ∈ ℕ and f : Fin (n + 1) → A and p ∈ Fin (n + 1).
  Then (∑ i, f i) = f p + ∑ i : Fin n, f (p.succAbove i).
Proof
  Then (∑ i, f i) = f p + ∑ i : Fin n, f (p.succAbove i), as desired
    := Fin.sum_univ_succAbove f p

Theorem sum_closed
  Let S : Finset X and U ⊆ A and g : X → A.
  Suppose 0 ∈ U.
  Suppose ∀ a ∈ U, ∀ b ∈ U, a + b ∈ U.
  Suppose ∀ i ∈ S, g i ∈ U.
  Then ∑ i ∈ S, g i ∈ U.
Proof
  Because ∀ a ∈ U, ∀ b ∈ U, a + b ∈ U, ∀ a b, a ∈ U → b ∈ U → a + b ∈ U
    := fun a b ha hb ↦ (‹∀ a ∈ U, ∀ b ∈ U, a + b ∈ U›) a ha b hb
  Because 0 ∈ U ∧ (∀ i ∈ S, g i ∈ U), ∑ i ∈ S, g i ∈ U, as desired, since ∀ a b, a ∈ U → b ∈ U → a + b ∈ U
    := Finset.sum_induction g (Membership.mem U) (‹∀ a b, a ∈ U → b ∈ U → a + b ∈ U›)
      (‹0 ∈ U ∧ (∀ i ∈ S, g i ∈ U)›).1 (‹0 ∈ U ∧ (∀ i ∈ S, g i ∈ U)›).2

Theorem sum_filter_nonzero
  Let S : Finset X and g : X → A.
  Suppose DecidablePred (fun i ↦ g i ≠ 0).
  Then ∑ i ∈ S.filter (fun i ↦ g i ≠ 0), g i = ∑ i ∈ S, g i.
Proof
  Then ∑ i ∈ S.filter (fun i ↦ g i ≠ 0), g i = ∑ i ∈ S, g i, as desired
    := Finset.sum_filter_ne_zero S

Theorem sum_subtype
  Let S : Finset X and g : X → A.
  Then ∑ i : S, g i = ∑ i ∈ S, g i.
Proof
  Then ∑ i : S, g i = ∑ i ∈ S, g i, as desired
    := Finset.sum_coe_sort S g

variable [Fintype Y] [DecidableEq Y]

Theorem sum_fiberwise
  Let S : Finset X and κ : X → Y and f : X → A.
  Then ∑ k, ∑ i ∈ S.filter (fun i ↦ κ i = k), f i = ∑ i ∈ S, f i.
Proof
  Then ∑ k, ∑ i ∈ S.filter (fun i ↦ κ i = k), f i = ∑ i ∈ S, f i, as desired
    := Finset.sum_fiberwise S κ f


end Additive

section Multiplicative

variable {A : Type*}
Throughout, suppose A is a commutative monoid.



Theorem product_constant
  Let n ∈ ℕ.
  Let a ∈ A.
  Then (∏ _i : Fin n, a) = a ^ n.
Proof
  Then (∏ _i : Fin n, a) = a ^ n, as desired
    := by simp

Theorem list_product_replicate
  Let n ∈ ℕ.
  Let a ∈ A.
  Then (List.replicate n a).prod = a ^ n.
Proof
  Then (List.replicate n a).prod = a ^ n, as desired
    := List.prod_replicate n a

Theorem product_equal
  Let X be a set.
  Let A be a set.
  Suppose A is a commutative monoid.
  Let S : Finset X and f, g : X → A.
  Suppose ∀ i ∈ S, f i = g i.
  Then (∏ i ∈ S, f i) = ∏ i ∈ S, g i.
Proof
  Then (∏ i ∈ S, f i) = ∏ i ∈ S, g i
    := Finset.prod_congr rfl ‹∀ i ∈ S, f i = g i›

Theorem product_empty
  Let A be a set.
  Suppose A is a commutative monoid.
  Let f ∈ Fin 0 → A.
  Then (∏ i, f i) = 1.
Proof
  Then (∏ i, f i) = 1, as desired
    := Fin.prod_univ_zero f

Theorem product_successor
  Let n ∈ ℕ.
  Let f ∈ Fin (n + 1) → A.
  Then (∏ i, f i) = f 0 ⋅ ∏ i : Fin n, f i.succ.
Proof
  Then (∏ i, f i) = f 0 ⋅ ∏ i : Fin n, f i.succ, as desired
    := Fin.prod_univ_succ f

Theorem product_remove_index
  Let n ∈ ℕ.
  Let f ∈ Fin (n + 1) → A.
  Let k ∈ Fin (n + 1).
  Then (∏ i, f i) = f k ⋅ ∏ i : Fin n, f (k.succAbove i).
Proof
  Then (∏ i, f i) = f k ⋅ ∏ i : Fin n, f (k.succAbove i), as desired
    := Fin.prod_univ_succAbove f k

Theorem product_injective_image
  Let X be a set.
  Let Y be a set.
  Suppose DecidableEq Y.
  Let S ∈ Finset X.
  Let f ∈ X → Y.
  Let g ∈ Y → A.
  Suppose f is injective.
  Then (∏ y ∈ S.image f, g y) = ∏ x ∈ S, g (f x).
Proof
  Because f is injective, (∏ y ∈ S.image f, g y) = ∏ x ∈ S, g (f x), as desired
    := Finset.prod_image (fun _ _ _ _ equal ↦ (‹Function.Injective f›) equal)

end Multiplicative

section MappingSums

variable {X A B : Type*}
Throughout, suppose A is an additive commutative monoid, and B is an additive commutative monoid.

Theorem sum_map
  Let S : Finset X and f : A → B and g : X → A.
  Suppose f 0 = 0.
  Suppose ∀ a b, f (a + b) = f a + f b.
  Then f (∑ i ∈ S, g i) = ∑ i ∈ S, f (g i).
Proof
  Because f 0 = 0, f (∑ i ∈ S, g i) = ∑ i ∈ S, f (g i), as desired,
      since ∀ a b, f (a + b) = f a + f b
    := map_sum (show A →+ B from { toFun := f, map_zero' := (‹f 0 = 0›), map_add' := (‹∀ a b, f (a + b) = f a + f b›) }) g S

end MappingSums

section ReindexingSums

variable {X Y A : Type*} [Fintype X] [Fintype Y]
Throughout, suppose A is an additive commutative monoid.

Theorem sum_reindex
  Let e : X ≃ Y and g : Y → A.
  Then ∑ i, g (e i) = ∑ i, g i.
Proof
  Then ∑ i, g (e i) = ∑ i, g i, as desired
    := e.sum_comp g

end ReindexingSums

section OrderedSums

variable {X A : Type*}
Throughout, suppose A is an additive commutative monoid, A is partially ordered, and A is an ordered additive monoid.

Theorem sum_monotone
  Let S : Finset X and f, g : X → A.
  Suppose ∀ i ∈ S, f i ≤ g i.
  Then ∑ i ∈ S, f i ≤ ∑ i ∈ S, g i.
Proof
  Because ∀ i ∈ S, f i ≤ g i, ∑ i ∈ S, f i ≤ ∑ i ∈ S, g i, as desired
    := Finset.sum_le_sum (‹∀ i ∈ S, f i ≤ g i›)

end OrderedSums

section EqualSums

variable {X A : Type*}
Throughout, suppose A is an additive commutative monoid.

@[congr]
Theorem sum_equal
  Let S : Finset X and f, g : X → A.
  Suppose ∀ i ∈ S, f i = g i.
  Then ∑ i ∈ S, f i = ∑ i ∈ S, g i.
Proof
  Because ∀ i ∈ S, f i = g i, ∑ i ∈ S, f i = ∑ i ∈ S, g i, as desired
    := Finset.sum_congr rfl (‹∀ i ∈ S, f i = g i›)

end EqualSums

section ConstantSums

variable {X R : Type*}
Throughout, suppose R is a semiring.

Theorem sum_constant
  Let S : Finset X and a ∈ R.
  Then ∑ _i ∈ S, a = S.card ⋅ a.
Proof
  Then ∑ _i ∈ S, a = S.card ⋅ a, as desired
    := by simp only [Finset.sum_const, nsmul_eq_mul]

end ConstantSums

section SubtractingSums

variable {X A : Type*}
Throughout, suppose A is an additive commutative group.

Theorem sum_subtract
  Let S : Finset X and f, g : X → A.
  Then ∑ i ∈ S, (f i - g i) = (∑ i ∈ S, f i) - ∑ i ∈ S, g i.
Proof
  Then ∑ i ∈ S, (f i - g i) = (∑ i ∈ S, f i) - ∑ i ∈ S, g i, as desired
    := Finset.sum_sub_distrib f g

end SubtractingSums

section Subtraction

variable {A : Type*}
Throughout, suppose A is an additive group.

@[junk_condition]
Theorem subtraction_ne_zero
  Let a, b ∈ A.
  Suppose a ≠ b.
  Then a - b ≠ 0.
Proof
  Because a ≠ b, a - b ≠ 0, as desired
    := sub_ne_zero.mpr (‹a ≠ b›)

end Subtraction

section Telescoping

variable {A : Type*}
Throughout, suppose A is an additive commutative group.

Theorem telescoping
  Let u : ℕ → A and n ∈ ℕ.
  Then u n = u 0 + ∑ j ∈ range n, (u (j + 1) - u j).
Proof
  Then u n = u 0 + ∑ j ∈ range n, (u (j + 1) - u j), as desired
    := Finset.eq_sum_range_sub u n

end Telescoping

section Multiplicative

variable {X R : Type*}
Throughout, suppose R is a semiring.

Theorem mul_sum
  Let S : Finset X and f : X → R and a ∈ R.
  Then a ⋅ ∑ i ∈ S, f i = ∑ i ∈ S, a ⋅ f i.
Proof
  Then a ⋅ ∑ i ∈ S, f i = ∑ i ∈ S, a ⋅ f i, as desired
    := Finset.mul_sum S f a

end Multiplicative

section Geometric

variable {K : Type*}
Throughout, suppose K is a division ring.

Theorem geometric_sum
  Let r ∈ K and n ∈ ℕ.
  Suppose r ≠ 1.
  Then ∑ j ∈ range n, r ^ j = (r ^ n - 1) / (r - 1).
Proof
  Because r ≠ 1, ∑ j ∈ range n, r ^ j = (r ^ n - 1) / (r - 1), as desired
    := geom_sum_eq (‹r ≠ 1›) n

end Geometric

section Tuples

variable {A : Type*}

Definition concat
  Let n : ℕ and m : Fin n → ℕ and v : (k : Fin n) → Fin (m k) → A.
  Define concat v = fun i : Fin (∑ k, m k) ↦
    v (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2.

Theorem concat_at
  Let n : ℕ and m : Fin n → ℕ and v : (k : Fin n) → Fin (m k) → A.
  Let k : Fin n and j : Fin (m k).
  Then concat v (finSigmaFinEquiv ⟨k, j⟩) = v k j.
Proof
  Then concat v (finSigmaFinEquiv ⟨k, j⟩) = v k j, as desired
    := by
      simp only [concat]
      rw [finSigmaFinEquiv.symm_apply_apply ⟨k, j⟩]

Throughout, suppose A is an additive commutative monoid.

Theorem sum_concat
  Let n : ℕ and m : Fin n → ℕ and v : (k : Fin n) → Fin (m k) → A.
  Then ∑ i, concat v i = ∑ k, ∑ j, v k j.
Proof
  Then ∑ i, concat v i = ∑ k, ∑ j, v k j, as desired
    := by
      rw [Fintype.sum_equiv finSigmaFinEquiv.symm (concat v) (fun i ↦ v i.1 i.2) (fun _ ↦ rfl)]
      exact Fintype.sum_sigma _

variable {R : Type*}
Throughout, suppose R acts on A.

Theorem sum_concat_smul
  Let n : ℕ and m : Fin n → ℕ and v : (k : Fin n) → Fin (m k) → A.
  Let a : Fin (∑ k, m k) → R.
  Then ∑ i, a i • concat v i = ∑ k, ∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • v k j.
Proof
  Then ∀ i, a i • concat v i = a (finSigmaFinEquiv (finSigmaFinEquiv.symm i)) •
      v (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2
    := fun _ ↦ by simp only [concat, Equiv.apply_symm_apply]
  Hence ∑ i, a i • concat v i = ∑ k, ∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • v k j, as desired
    := by
      rw [Fintype.sum_equiv finSigmaFinEquiv.symm (fun i ↦ a i • concat v i)
        (fun i ↦ a (finSigmaFinEquiv i) • v i.1 i.2) this]
      exact Fintype.sum_sigma _

end Tuples



/-- Build the finite-sum interface from the addition laws of a book's own structure. -/
@[instance_reducible]
def addCommGroupOfAxioms {A : Type*} [Add A] [Zero A] [Neg A]
    (assoc : ∀ a b c : A, (a + b) + c = a + (b + c))
    (comm : ∀ a b : A, a + b = b + a)
    (identity : ∀ a : A, a + 0 = a)
    (inverse : ∀ a : A, a + -a = 0)
    (difference : A → A → A)
    (difference_eq : ∀ a b, difference a b = a + -b) : AddCommGroup A :=
  { AddGroup.ofRightAxioms assoc identity inverse with
    add_comm := comm
    sub := difference
    sub_eq_add_neg := difference_eq }

Theorem sum_two
  Let A be a set.
  Suppose A is an additive commutative monoid.
  Let f : Fin 2 → A.
  Then ∑ i, f i = f 0 + f 1.
Proof
  Then ∑ i, f i = f 0 + f 1, as desired
    := Fin.sum_univ_two f

Theorem add_eq_neg
  Let A be a set.
  Suppose A is an additive group.
  Let a, b ∈ A.
  Then a + b = 0 ↔ a = -b.
Proof
  Then a + b = 0 ↔ a = -b, as desired
    := add_eq_zero_iff_eq_neg



section AppendingTuples

variable {A R : Type*}
Throughout, suppose A is an additive commutative monoid, and R acts on A.

Theorem sum_append_smul
  Let m, n ∈ ℕ and u : Fin m → A and w : Fin n → A and a : Fin (m + n) → R.
  Then ∑ k, a k • Fin.append u w k =
    (∑ k, a (Fin.castAdd n k) • u k) + ∑ k, a (Fin.natAdd m k) • w k.
Proof
  Then ∑ k, a k • Fin.append u w k =
      (∑ k, a (Fin.castAdd n k) • u k) + ∑ k, a (Fin.natAdd m k) • w k, as desired
    := by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]

Theorem sum_insertNth_smul
  Let n ∈ ℕ and p ∈ Fin (n + 1).
  Let a : Fin n → R and c ∈ R and B : Fin n → A and x ∈ A.
  Then ∑ j, (Fin.insertNth p c a : Fin (n + 1) → R) j • (Fin.insertNth p x B : Fin (n + 1) → A) j = c • x + ∑ j, a j • B j.
Proof
  Then ∑ j, (Fin.insertNth p c a : Fin (n + 1) → R) j • (Fin.insertNth p x B : Fin (n + 1) → A) j =
      c • x + ∑ j, a j • B j, as desired
    := by
      rw [Fin.sum_univ_succAbove _ p]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]



Theorem sum_append_coefficients
  Let m, n ∈ ℕ and u : Fin m → A and w : Fin n → A.
  Let a : Fin m → R and b : Fin n → R.
  Then (∑ k, (Fin.append a b) k • (Fin.append u w) k) =
    (∑ k, a k • u k) + ∑ k, b k • w k.
Proof
  Then (∑ k, (Fin.append a b) k • (Fin.append u w) k) =
      (∑ k, a k • u k) + ∑ k, b k • w k, as desired
    := by
      rw [sum_append_smul]
      simp only [Fin.append_left, Fin.append_right]

end AppendingTuples

section PrefixSums

variable {A B : Type*}
Throughout, suppose A is an additive commutative monoid.

Theorem sum_fin_zero
  Let f : Fin 0 → A.
  Then ∑ i, f i = 0.
Proof
  Then ∑ i, f i = 0, as desired
    := Fin.sum_univ_zero f

Theorem sum_take_add
  Let m ∈ ℕ and f : Fin m → A and v : Fin m → B and k ∈ Fin m.
  Suppose ∀ j, k < j → f j = 0.
  Then ∑ j, f j =
    (∑ i, f (Arta.Almanac.FiniteSets.takeIndex v k i)) + f k.
Proof
  Define g = fun i : ℕ ↦ if hi : i < m then f ⟨i, hi⟩ else 0
  We claim that ∀ j : Fin m, g j.val = f j
    Let j ∈ Fin m
    Then g j.val = f j
      := dite_eq_left j.isLt
  We have (∑ j, f j) = ∑ i ∈ range m, g i, and call this hwhole
    := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl (fun j _ ↦ (this j).symm)
  We claim that ∀ i : Fin (((List.ofFn v).take k.val).length),
      f (Arta.Almanac.FiniteSets.takeIndex v k i) = g i.val
    Let i ∈ Fin (((List.ofFn v).take k.val).length)
    Then i.val < m
      := (Arta.Almanac.FiniteSets.takeIndex v k i).isLt
    Then f (Arta.Almanac.FiniteSets.takeIndex v k i) = g i.val
      := by
        unfold g
        rw [dite_eq_left ‹i.val < m›]
        exact rfl
  We have (∑ i, f (Arta.Almanac.FiniteSets.takeIndex v k i)) =
      ∑ i : Fin (((List.ofFn v).take k.val).length), g i.val, and call this hterms
    := Finset.sum_congr rfl (fun i _ ↦ this i)
  We have (∑ i : Fin (((List.ofFn v).take k.val).length), g i.val) =
      ∑ i : Fin k.val, g i.val using Arta.Almanac.FiniteSets.ofFn_take_length
    := (_root_.finCongr (Arta.Almanac.FiniteSets.ofFn_take_length (v := v) (k := k))).sum_comp
      (fun i ↦ g i.val)
  Hence (∑ i, f (Arta.Almanac.FiniteSets.takeIndex v k i)) =
      ∑ i ∈ range k.val, g i, and call this hprefix using hterms
    := by rw [hterms, this, Fin.sum_univ_eq_sum_range g k.val]
  We claim that range (k.val + 1) ⊆ range m
    Let i ∈ range (k.val + 1)
    We have i < k.val + 1
      := Finset.mem_range.mp ‹i ∈ range (k.val + 1)›
    Then i ∈ range m
      := Finset.mem_range.mpr (by omega)
  We claim that ∀ i ∈ range m, i ∉ range (k.val + 1) → g i = 0
    Let i ∈ range m
    Suppose i ∉ range (k.val + 1)
    We have ¬ i < k.val + 1
      := by rw [← Finset.mem_range]; exact ‹i ∉ range (k.val + 1)›
    Hence k.val < i ∧ i < m
      := ⟨by omega, Finset.mem_range.mp ‹i ∈ range m›⟩
    Because k.val < i ∧ i < m,
        g i = 0, since ∀ j, k < j → f j = 0
      := by
        unfold g
        rw [dite_eq_left (‹k.val < i ∧ i < m›).2]
        exact (‹∀ j, k < j → f j = 0›) ⟨i, (‹k.val < i ∧ i < m›).2⟩ (‹k.val < i ∧ i < m›).1
  We have (∑ i ∈ range m, g i) = ∑ i ∈ range (k.val + 1), g i
    := (Finset.sum_subset ‹range (k.val + 1) ⊆ range m› this).symm
  Hence (∑ j, f j) = (∑ i ∈ range k.val, g i) + f k using hwhole
    := by rw [hwhole, this, Finset.sum_range_succ, ‹∀ j : Fin m, g j.val = f j› k]
  Hence (∑ j, f j) =
      (∑ i, f (Arta.Almanac.FiniteSets.takeIndex v k i)) + f k, as desired using hprefix
    := by rw [this, hprefix]

end PrefixSums



open Arta.Almanac.Sets

section FiniteGeometricSums

variable {R : Type*}
Throughout, suppose R is a Mathlib commutative ring.

Theorem sum_fin_cutoff
  Let n, N ∈ ℕ and f : ℕ → R.
  Suppose n ≤ N.
  Then (∑ j : Fin N, if j.val < n then f j.val else 0) = ∑ j ∈ range n, f j.
Proof
  Define g = fun j : ℕ ↦ if j < n then f j else 0
  We claim that ∀ j : ℕ, j ∈ (range N).filter (fun i ↦ i < n) ↔ j ∈ range n
    Let j ∈ ℕ
    Because n ≤ N, j ∈ (range N).filter (fun i ↦ i < n) ↔ j ∈ range n
      := by simp only [Finset.mem_filter, Finset.mem_range]; omega
  We have (range N).filter (fun j ↦ j < n) = range n, and call this hset
    := Finset.ext this
  We have (∑ j : Fin N, if j.val < n then f j.val else 0) =
      ∑ j ∈ range N, if j < n then f j else 0
    := Fin.sum_univ_eq_sum_range g N
  Then (∑ j : Fin N, if j.val < n then f j.val else 0) = ∑ j ∈ range n, f j using hset
    := by rw [this, ← Finset.sum_filter, hset]

Theorem power_difference_sum
  Let n, N ∈ ℕ and z, a ∈ R.
  Suppose n ≤ N.
  Then z ^ n - a ^ n = (z - a) ⋅
    ∑ j : Fin N, (if j.val < n then a ^ (n - 1 - j.val) else 0) ⋅ z ^ j.val.
Proof
  We have z ^ n - a ^ n = (∑ j : Fin n, z ^ j.val ⋅ a ^ (n - 1 - j.val)) ⋅ (z - a)
    := by rw [Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j ⋅ a ^ (n - 1 - j)) n]
          exact (geom_sum₂_mul z a n).symm
  Because n ≤ N, z ^ n - a ^ n = (z - a) ⋅
      ∑ j : Fin N, (if j.val < n then a ^ (n - 1 - j.val) else 0) ⋅ z ^ j.val
      using sum_fin_cutoff
    := by
      simp only [ite_mul, zero_mul]
      rw [sum_fin_cutoff (f := fun j ↦ a ^ (n - 1 - j) ⋅ z ^ j) (‹n ≤ N›)]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j ⋅ a ^ (n - 1 - j)) n] at this
      simp only [mul_comm] at this ⊢
      exact this

Theorem weighted_sum_interchange
  Let X be a set.
  Let Y be a set.
  Suppose Fintype X and Fintype Y.
  Let c : X → R and h : X → Y → R and v : Y → R.
  Then (∑ i, c i ⋅ ∑ j, h i j ⋅ v j) = ∑ j, (∑ i, c i ⋅ h i j) ⋅ v j.
Proof
  Then (∑ i, c i ⋅ ∑ j, h i j ⋅ v j) = ∑ j, (∑ i, c i ⋅ h i j) ⋅ v j
    := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

Theorem sum_at_single
  Let X be a set.
  Suppose Fintype X and DecidableEq X.
  Let f : X → R and k ∈ X.
  Suppose ∀ i, i ≠ k → f i = 0.
  Then (∑ i, f i) = f k.
Proof
  Because ∀ i, i ≠ k → f i = 0, (∑ i, f i) = f k
    := Fintype.sum_eq_single k (‹∀ i, i ≠ k → f i = 0›)

Theorem sum_padFinite
  Let m, n ∈ ℕ and a : Fin m → R and f : ℕ → R.
  Suppose m ≤ n.
  Then (∑ i : Fin n, Arta.Almanac.FiniteSets.padFinite a n i ⋅ f i.val) =
    ∑ j : Fin m, a j ⋅ f j.val.
Proof
  Define g = fun j : ℕ ↦ if hj : j < m then a ⟨j, hj⟩ ⋅ f j else 0
  We claim that ∀ j : Fin n, Arta.Almanac.FiniteSets.padFinite a n j ⋅ f j.val = g j.val
    Let j ∈ Fin n
    We consider the cases of j.val < m
    Case j.val < m
      Then Arta.Almanac.FiniteSets.padFinite a n j ⋅ f j.val = g j.val
        := by simp only [Arta.Almanac.FiniteSets.padFinite, g, dite_eq_left ‹j.val < m›]
    Case ¬ j.val < m
      Then Arta.Almanac.FiniteSets.padFinite a n j ⋅ f j.val = g j.val
        := by simp only [Arta.Almanac.FiniteSets.padFinite, g, dite_eq_right ‹¬ j.val < m›, zero_mul]
  We have (∑ j : Fin n, Arta.Almanac.FiniteSets.padFinite a n j ⋅ f j.val) =
      ∑ j ∈ range n, g j, and call this hwhole
    := by rw [← Fin.sum_univ_eq_sum_range g n]; exact Finset.sum_congr rfl (fun j _ ↦ this j)
  We claim that ∀ j ∈ range n, j ∉ range m → g j = 0
    Let j ∈ range n
    Suppose j ∉ range m
    We have ¬ j < m
      := by simp only [Finset.mem_range] at *; exact ‹¬ j < m›
    Then g j = 0
      := dite_eq_right this
  Because m ≤ n, range m ⊆ range n
    := Finset.range_mono (‹m ≤ n›)
  We have (∑ j ∈ range n, g j) = ∑ j ∈ range m, g j, and call this htrim
    := (Finset.sum_subset this ‹∀ j ∈ range n, j ∉ range m → g j = 0›).symm
  We have (∑ j ∈ range m, g j) = ∑ j : Fin m, a j ⋅ f j.val
    := by rw [← Fin.sum_univ_eq_sum_range g m]; exact Finset.sum_congr rfl (fun j _ ↦ dite_eq_left j.isLt)
  Then (∑ j : Fin n, Arta.Almanac.FiniteSets.padFinite a n j ⋅ f j.val) =
      ∑ j : Fin m, a j ⋅ f j.val using hwhole and htrim
    := by rw [hwhole, htrim, this]

Theorem sum_prefix_zero_tail
  Let M ∈ ℕ and a : Fin (M + 1) → R and k ∈ Fin (M + 1) and f : ℕ → R.
  Suppose ∀ j, k.val < j.val → a j = 0.
  Then (∑ j, a j ⋅ f j.val) =
    ∑ i : Fin (k.val + 1), Arta.Almanac.FiniteSets.padFinite a (k.val + 1) i ⋅ f i.val.
Proof
  Define b = Arta.Almanac.FiniteSets.padFinite a (k.val + 1)
  We claim that ∀ j : Fin (M + 1), Arta.Almanac.FiniteSets.padFinite b (M + 1) j = a j
    Let j ∈ Fin (M + 1)
    We consider the cases of j.val < k.val + 1
    Case j.val < k.val + 1
      Choose i ∈ Fin (k.val + 1) such that i.val = j.val
        := ⟨⟨j.val, ‹j.val < k.val + 1›⟩, rfl⟩
      We have Arta.Almanac.FiniteSets.padFinite b (M + 1) j = b i
          using Arta.Almanac.FiniteSets.padFinite_value
        := Arta.Almanac.FiniteSets.padFinite_value (a := b) (i := j) (j := i) ‹i.val = j.val›.symm
      Then Arta.Almanac.FiniteSets.padFinite b (M + 1) j = a j
          using Arta.Almanac.FiniteSets.padFinite_value
        := by rw [this]; exact Arta.Almanac.FiniteSets.padFinite_value (a := a) (j := j) ‹i.val = j.val›
    Case ¬ j.val < k.val + 1
      Because ∀ j, k.val < j.val → a j = 0, a j = 0
        := (‹∀ j, k.val < j.val → a j = 0›) j (by omega)
      Then Arta.Almanac.FiniteSets.padFinite b (M + 1) j = a j
          using Arta.Almanac.FiniteSets.padFinite_zero
        := by rw [this]; exact Arta.Almanac.FiniteSets.padFinite_zero (a := b) (i := j) (by omega)
  We have (∑ j, a j ⋅ f j.val) =
      ∑ j : Fin (M + 1), Arta.Almanac.FiniteSets.padFinite b (M + 1) j ⋅ f j.val
    := by simp only [this]
  Then (∑ j, a j ⋅ f j.val) =
      ∑ i : Fin (k.val + 1), Arta.Almanac.FiniteSets.padFinite a (k.val + 1) i ⋅ f i.val
      using sum_padFinite
    := by rw [this]; exact sum_padFinite (a := b) (f := f) k.isLt

Theorem sum_at_zero_size
  Let n ∈ ℕ and f : Fin (n + 1) → R.
  Suppose n = 0.
  Then (∑ i, f i) = f (Fin.last n).
Proof
  Substituting 0 for n
  Then (∑ i, f i) = f (Fin.last 0) using sum_one
    := sum_one f

end FiniteGeometricSums

section ShiftedCoefficients

variable {R : Type*}
Throughout, suppose R is a semiring.

Theorem power_add
  Let z ∈ R and k, j ∈ ℕ.
  Then z ^ (k + j) = z ^ k ⋅ z ^ j.
Proof
  Then z ^ (k + j) = z ^ k ⋅ z ^ j
    := pow_add z k j

Theorem sum_shifted_coefficients
  Let k, n ∈ ℕ and a ∈ Fin n → R and f ∈ ℕ → R.
  Then (∑ i : Fin (k + n), Fin.append (fun _ : Fin k ↦ 0) a i ⋅ f i.val) =
    ∑ i : Fin n, a i ⋅ f (k + i.val).
Proof
  Then (∑ i : Fin (k + n), Fin.append (fun _ : Fin k ↦ 0) a i ⋅ f i.val) =
      ∑ i : Fin n, a i ⋅ f (k + i.val)
    := by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Fin.val_natAdd, zero_mul,
        Finset.sum_const_zero, zero_add]

end ShiftedCoefficients

section AnalysisSums

variable {R : Type*}
Throughout, suppose R is a Mathlib commutative ring.

Theorem sum_fin_last
  Let n ∈ ℕ and f : Fin (n + 1) → R.
  Then (∑ i, f i) = (∑ i : Fin n, f i.castSucc) + f (Fin.last n).
Proof
  Then (∑ i, f i) = (∑ i : Fin n, f i.castSucc) + f (Fin.last n)
    := Fin.sum_univ_castSucc f

Theorem sum_right_multiply
  Let n ∈ ℕ and f : Fin n → R and c ∈ R.
  Then (∑ i, f i) ⋅ c = ∑ i, f i ⋅ c.
Proof
  Then (∑ i, f i) ⋅ c = ∑ i, f i ⋅ c
    := Finset.sum_mul Finset.univ f c

Theorem sum_separate
  Let n ∈ ℕ and f : Fin n → R and k ∈ Fin n.
  Then (∑ i, f i) = f k + ∑ i, if i = k then 0 else f i.
Proof
  We claim that ∀ i : Fin n, f i =
      (if i = k then f k else 0) + (if i = k then 0 else f i)
    Let i ∈ Fin n
    We consider the cases of i = k
    Case i = k
      Then f i = f k + 0
        := by rw [this, add_zero]
    Case ¬ i = k
      Then f i = 0 + f i
        := (zero_add (f i)).symm
  We have (∑ i, f i) = ∑ i, ((if i = k then f k else 0) + (if i = k then 0 else f i))
    := Finset.sum_congr rfl (fun i _ ↦ this i)
  Then (∑ i, f i) = f k + ∑ i, if i = k then 0 else f i
      using sum_add_distrib and sum_single
    := by rw [this, sum_add_distrib, sum_single]

Theorem sum_leading_tail
  Let n ∈ ℕ and f : Fin (n + 1) → R and k ∈ Fin (n + 1).
  Suppose 0 < k.val.
  Suppose ∀ i, 0 < i.val → i.val < k.val → f i = 0.
  Then (∑ i, f i) = f 0 + f k + ∑ i, if k.val < i.val then f i else 0.
Proof
  Define g = fun i : Fin (n + 1) ↦ if i = 0 then 0 else f i
  By sum_separate, (∑ i, f i) = f 0 + ∑ i, g i
    := sum_separate f 0
  By sum_separate, (∑ i, g i) = g k + ∑ i, if i = k then 0 else g i, and call this second_split
    := sum_separate g k
  We have k ≠ 0
    := Fin.val_ne_iff.mp (by simp only [Fin.val_zero]; omega)
  We have g k = f k
    := ite_eq_right this
  We claim that ∀ i : Fin (n + 1),
      (if i = k then 0 else g i) = if k.val < i.val then f i else 0
    Let i ∈ Fin (n + 1)
    We consider the cases of i = k
    Case i = k
      We have ¬ k.val < i.val
        := by rw [this]; omega
      Then 0 = if k.val < i.val then f i else 0
        := (ite_eq_right this).symm
    Case ¬ i = k
      We consider the cases of i = 0
      Case i = 0
        We have ¬ k.val < i.val
          := by rw [this]; simp only [Fin.val_zero]; omega
        Then g i = if k.val < i.val then f i else 0
          := by rw [ite_eq_right this]; exact ite_eq_left ‹i = 0›
      Case ¬ i = 0
        We consider the cases of k.val < i.val
        Case k.val < i.val
          Then g i = f i
            := ite_eq_right ‹i ≠ 0›
        Case ¬ k.val < i.val
          We have i.val ≠ (0 : Fin (n + 1)).val
            := Fin.val_ne_iff.mpr ‹i ≠ 0›
          We have i.val ≠ 0
            := by simp only [Fin.val_zero] at this; exact this
          We have i.val ≠ k.val
            := Fin.val_ne_iff.mpr ‹i ≠ k›
          We have 0 < i.val
            := by omega
          We have i.val < k.val
            := by omega
          Then f i = 0
            := (‹∀ i, 0 < i.val → i.val < k.val → f i = 0›) i ‹0 < i.val› ‹i.val < k.val›
          Then g i = 0
            := by rw [← this]; exact ite_eq_right ‹i ≠ 0›
  By sum_equal, (∑ i, if i = k then 0 else g i) =
      ∑ i, if k.val < i.val then f i else 0
    := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  Then (∑ i, f i) = f 0 + f k + ∑ i, if k.val < i.val then f i else 0 using second_split
    := by rw [‹(∑ i, f i) = f 0 + ∑ i, g i›,
      second_split, ‹g k = f k›, this, add_assoc]

Theorem sum_cons_powers
  Let n ∈ ℕ and a : Fin (n + 1) → R and z ∈ R.
  Then (∑ i : Fin (n + 2), Fin.cons (α := fun _ : Fin (n + 2) ↦ R) 0 a i ⋅ z ^ i.val) =
    z ⋅ ∑ j, a j ⋅ z ^ j.val.
Proof
  We have (∑ i : Fin (n + 2), Fin.cons (α := fun _ : Fin (n + 2) ↦ R) 0 a i ⋅ z ^ i.val) =
      ∑ j : Fin (n + 1), a j ⋅ z ^ (j.val + 1)
    := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ]
  We claim that ∀ j : Fin (n + 1), a j ⋅ z ^ (j.val + 1) = z ⋅ (a j ⋅ z ^ j.val)
    Let j ∈ Fin (n + 1)
    Then a j ⋅ z ^ (j.val + 1) = z ⋅ (a j ⋅ z ^ j.val)
      := by simp only [pow_succ, mul_comm, mul_left_comm]
  By sum_equal, (∑ j : Fin (n + 1), a j ⋅ z ^ (j.val + 1)) =
      ∑ j : Fin (n + 1), z ⋅ (a j ⋅ z ^ j.val)
    := sum_equal (S := Finset.univ) (fun j _ ↦ this j)
  By mul_sum, (∑ i : Fin (n + 2), Fin.cons (α := fun _ : Fin (n + 2) ↦ R) 0 a i ⋅ z ^ i.val) = z ⋅ ∑ j, a j ⋅ z ^ j.val
    := by rw [‹(∑ i : Fin (n + 2), Fin.cons (α := fun _ : Fin (n + 2) ↦ R) 0 a i ⋅ z ^ i.val) =
      ∑ j : Fin (n + 1), a j ⋅ z ^ (j.val + 1)›, this, ← mul_sum]

end AnalysisSums

section ListProducts

variable {R : Type*}
Throughout, suppose R is a commutative monoid.

Theorem list_product_nil
  ([] : List R).prod = 1.
Proof
  Then ([] : List R).prod = 1
    := List.prod_nil

Theorem list_product_cons
  Let x ∈ R and l : List R.
  Then (x :: l).prod = x ⋅ l.prod.
Proof
  Then (x :: l).prod = x ⋅ l.prod
    := List.prod_cons

Theorem list_product_permutation
  Let l, r : List R.
  Suppose l.Perm r.
  Then l.prod = r.prod.
Proof
  Because l.Perm r, l.prod = r.prod
    := List.Perm.prod_eq (‹l.Perm r›)

end ListProducts

section ListZeroProducts

variable {R : Type*}
Throughout, suppose R is a field.

Theorem list_product_zero
  Let l : List R.
  Then l.prod = 0 ↔ 0 ∈ l.
Proof
  Then l.prod = 0 ↔ 0 ∈ l
    := List.prod_eq_zero_iff

end ListZeroProducts

section ListProductMaps

variable {A B : Type*}
Throughout, suppose A is a commutative monoid, and B is a commutative monoid.

Theorem list_product_map
  Let f : A → B and l : List A.
  Suppose f 1 = 1.
  Suppose ∀ x y, f (x ⋅ y) = f x ⋅ f y.
  Then (l.map f).prod = f l.prod.
Proof
  Because f 1 = 1, (l.map f).prod = f l.prod, since ∀ x y, f (x ⋅ y) = f x ⋅ f y
    := (map_list_prod (show A →* B from
      { toFun := f, map_one' := (‹f 1 = 1›), map_mul' := (‹∀ x y, f (x ⋅ y) = f x ⋅ f y›) }) l).symm

Theorem list_product_append
  Let l, r : List A.
  Then (l ++ r).prod = l.prod ⋅ r.prod.
Proof
  Then (l ++ r).prod = l.prod ⋅ r.prod
    := List.prod_append

end ListProductMaps



section FiniteCounting

noncomputable section
open scoped Classical

Theorem subset_of_card_le
  Let X be a set.
  Let S : Finset X and n ∈ ℕ.
  Suppose n ≤ S.card.
  Then ∃ U ⊆ S, U.card = n.
Proof
  Because n ≤ S.card, ∃ U ⊆ S, U.card = n, as desired
    := Finset.exists_subset_card_eq (‹n ≤ S.card›)

Theorem disjoint_iff
  Let X be a set.
  Let S, U : Finset X.
  Then Disjoint S U ↔ ∀ x ∈ S, x ∉ U.
Proof
  Then Disjoint S U ↔ ∀ x ∈ S, x ∉ U, as desired
    := Finset.disjoint_left

Theorem member_union
  Let X be a set.
  Suppose DecidableEq X.
  Let S, U : Finset X and x ∈ X.
  Then x ∈ S ∪ U ↔ x ∈ S ∨ x ∈ U.
Proof
  Then x ∈ S ∪ U ↔ x ∈ S ∨ x ∈ U, as desired
    := Finset.mem_union

Theorem member_product
  Let X be a set.
  Let Y be a set.
  Let S : Finset X and U : Finset Y and p ∈ X × Y.
  Then p ∈ S ×ˢ U ↔ p.1 ∈ S ∧ p.2 ∈ U.
Proof
  Then p ∈ S ×ˢ U ↔ p.1 ∈ S ∧ p.2 ∈ U, as desired
    := Finset.mem_product

Theorem member_off_diagonal
  Let X be a set.
  Suppose DecidableEq X.
  Let S : Finset X and p ∈ X × X.
  Then p ∈ S.offDiag ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2.
Proof
  Then p ∈ S.offDiag ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2, as desired
    := Finset.mem_offDiag

Theorem finset_ext
  Let X be a set.
  Let S, U : Finset X.
  Suppose ∀ x, x ∈ S ↔ x ∈ U.
  Then S = U.
Proof
  Because ∀ x, x ∈ S ↔ x ∈ U, S = U, as desired
    := Finset.ext (‹∀ x, x ∈ S ↔ x ∈ U›)

Theorem card_disjoint_union
  Let X be a set.
  Suppose DecidableEq X.
  Let S, U : Finset X.
  Suppose Disjoint S U.
  Then (S ∪ U).card = S.card + U.card.
Proof
  Because Disjoint S U, (S ∪ U).card = S.card + U.card, as desired
    := Finset.card_union_of_disjoint (‹Disjoint S U›)

Theorem card_off_diagonal
  Let X be a set.
  Suppose DecidableEq X.
  Let S : Finset X.
  Then S.offDiag.card = S.card ⋅ S.card - S.card.
Proof
  Then S.offDiag.card = S.card ⋅ S.card - S.card, as desired
    := Finset.offDiag_card S

Theorem card_equiv
  Let X be a set.
  Let Y be a set.
  Let S : Finset X and U : Finset Y and e : X ≃ Y.
  Suppose ∀ x, x ∈ S ↔ e x ∈ U.
  Then S.card = U.card.
Proof
  Because ∀ x, x ∈ S ↔ e x ∈ U, S.card = U.card, as desired
    := Finset.card_equiv e (‹∀ x, x ∈ S ↔ e x ∈ U›)

Theorem swap_apply
  Let X be a set.
  Let Y be a set.
  Let p ∈ X × Y.
  Then Equiv.prodComm X Y p = (p.2, p.1).
Proof
  Then Equiv.prodComm X Y p = (p.2, p.1), as desired
    := rfl

Theorem count_product_rows
  Let X be a set.
  Let Y be a set.
  Let S : Finset X and U : Finset Y and R : X → Y → Prop.
  Then ∑ i ∈ S, (U.filter (R i)).card =
    ((S ×ˢ U).filter fun p ↦ R p.1 p.2).card.
Proof
  Then ∑ i ∈ S, (U.filter (R i)).card =
      ((S ×ˢ U).filter fun p ↦ R p.1 p.2).card, as desired
    := by simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

Theorem natural_sum_le
  Let X be a set.
  Let S : Finset X and f, g : X → ℕ.
  Suppose ∀ i ∈ S, f i ≤ g i.
  Then ∑ i ∈ S, f i ≤ ∑ i ∈ S, g i.
Proof
  Because ∀ i ∈ S, f i ≤ g i, ∑ i ∈ S, f i ≤ ∑ i ∈ S, g i, as desired
    := Finset.sum_le_sum (‹∀ i ∈ S, f i ≤ g i›)

Theorem natural_sum_ones
  Let X be a set.
  Let S : Finset X.
  Then ∑ _i ∈ S, (1 : ℕ) = S.card.
Proof
  Then ∑ _i ∈ S, 1 = S.card, as desired
    := by simp only [Finset.sum_const_nat, mul_one]

Theorem fin_value_positive
  Let n ∈ ℕ.
  Suppose NeZero n.
  Let x : Fin n.
  Suppose x ≠ 0.
  Then 0 < x.val.
Proof
  Because x ≠ 0, 0 < x.val, as desired
    := by rw [Fin.val_pos_iff, Fin.pos_iff_ne_zero']; exact (‹x ≠ 0›)

Theorem fin_reverse_difference
  Let n ∈ ℕ.
  Suppose NeZero n.
  Let i, j : Fin n.
  Suppose j - i ≠ 0.
  Then (i - j).val = n - (j - i).val.
Proof
  Because j - i ≠ 0, (i - j).val = n - (j - i).val, as desired
    := by rw [← neg_sub j i, Fin.val_neg, ite_eq_right (‹j - i ≠ 0›)]

/-- The interval `(a, b]` of `Fin n` has `b - a` elements. -/
Theorem fin_interval_card
  Let n ∈ ℕ and a, b : Fin n.
  Suppose a.val ≤ b.val.
  Then (Finset.Ioc a b).card = b.val - a.val.
Proof
  Then (Finset.Ioc a b).card = b.val - a.val, as desired
    := Fin.card_Ioc a b

Theorem member_interval
  Let n ∈ ℕ and a, b, x : Fin n.
  Then x ∈ Finset.Ioc a b ↔ a < x ∧ x ≤ b.
Proof
  Then x ∈ Finset.Ioc a b ↔ a < x ∧ x ≤ b, as desired
    := Finset.mem_Ioc

end
end FiniteCounting

section GroupCancellation

variable {A : Type*}
Throughout, suppose A is an additive group.

Theorem subtract_self
  Let a ∈ A.
  Then a - a = 0.
Proof
  Then a - a = 0, as desired
    := sub_self a

end GroupCancellation

section CommutativeGroupCancellation

variable {A : Type*}
Throughout, suppose A is an additive commutative group.

Theorem translate_difference
  Let a, b ∈ A.
  Then a + b - a = b.
Proof
  Then a + b - a = b, as desired
    := add_sub_cancel_left a b

end CommutativeGroupCancellation



section CoordinateSums

variable {R : Type*}
Throughout, suppose R is a field.

Theorem coordinate_sum
  Let n ∈ ℕ and a : Fin n → R.
  Then (∑ k, a k • (fun j : Fin n ↦ if j = k then 1 else 0)) = a.
Proof
  It suffices to show that ∀ j : Fin n,
      (∑ k, a k • (fun j : Fin n ↦ if j = k then 1 else 0)) j = a j
    := funext
  Let j ∈ Fin n
  Then (∑ k, a k • (fun j : Fin n ↦ if j = k then 1 else 0)) j = a j
    := by simp [Finset.sum_apply, smul_eq_mul, mul_ite]

Theorem sum_coordinate_entry
  Let n ∈ ℕ and a : Fin n → R and k ∈ Fin n.
  Then (∑ i, a i ⋅ (if k = i then 1 else 0)) = a k.
Proof
  Then (∑ i, a i ⋅ (if k = i then 1 else 0)) = a k
    := by simp [mul_ite]

end CoordinateSums

section FunctionSums

variable {X Y A : Type*}
Throughout, suppose A is an additive commutative monoid.

Theorem sum_function_apply
  Let S : Finset X and f : X → Y → A and y ∈ Y.
  Then (∑ i ∈ S, f i) y = ∑ i ∈ S, f i y.
Proof
  Then (∑ i ∈ S, f i) y = ∑ i ∈ S, f i y
    := Finset.sum_apply y S f

Theorem sum_interchange
  Let S : Finset X and T : Finset Y and f : X → Y → A.
  Then (∑ i ∈ S, ∑ j ∈ T, f i j) = ∑ j ∈ T, ∑ i ∈ S, f i j.
Proof
  Then (∑ i ∈ S, ∑ j ∈ T, f i j) = ∑ j ∈ T, ∑ i ∈ S, f i j
    := Finset.sum_comm

end FunctionSums



noncomputable section
open scoped Classical

Theorem count_sensitive_product
  Let X be a set.
  Let Y be a set.
  Suppose Fintype X and Fintype Y.
  Let P : X → Prop and Q : X × Y → Prop.
  Suppose DecidablePred P and DecidablePred Q.
  Then ((Finset.univ : Finset (X × Y)).filter (fun p ↦ Q p ∧ P p.1)).card =
    ∑ i ∈ Finset.univ.filter P, ((Finset.univ : Finset Y).filter (fun j ↦ Q (i, j))).card.
Proof
  We claim that ∀ i ∈ Finset.univ,
      (∑ j : Y, if Q (i, j) ∧ P i then 1 else 0) =
        if P i then (∑ j : Y, if Q (i, j) then 1 else 0) else 0
    Let i ∈ (Finset.univ : Finset X)
    We consider the cases of P i
    Case P i
      Then (∑ j : Y, if Q (i, j) ∧ P i then 1 else 0) =
          ∑ j : Y, if Q (i, j) then 1 else 0, as desired
        := by simp only [‹P i›, and_true]
    Case ¬ P i
      Then (∑ j : Y, if Q (i, j) ∧ P i then 1 else 0) = 0, as desired
        := by simp only [‹¬ P i›, and_false, ↓reduceIte, Finset.sum_const_zero]
  By sum_equal, (∑ i : X, ∑ j : Y, if Q (i, j) ∧ P i then 1 else 0) =
      ∑ i : X, if P i then (∑ j : Y, if Q (i, j) then 1 else 0) else 0
    := sum_equal this
  Then ((Finset.univ).filter (fun p ↦ Q p ∧ P p.1)).card =
      ∑ i ∈ Finset.univ.filter P, ((Finset.univ).filter (fun j ↦ Q (i, j))).card, as desired
    := by simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]; exact this

Theorem sum_subset_naturals
  Let X be a set.
  Let S, T : Finset X and f : X → ℕ.
  Suppose S ⊆ T.
  Then (∑ i ∈ S, f i) ≤ ∑ i ∈ T, f i.
Proof
  Because S ⊆ T, (∑ i ∈ S, f i) ≤ ∑ i ∈ T, f i, as desired
    := Finset.sum_le_sum_of_subset_of_nonneg (‹S ⊆ T›) (fun _ _ _ ↦ Nat.zero_le _)

Theorem sum_singleton
  Let X be a set.
  Let f : X → ℕ and x ∈ X.
  Then (∑ i ∈ ({x} : Finset X), f i) = f x.
Proof
  Then (∑ i ∈ ({x} : Finset X), f i) = f x, as desired
    := Finset.sum_singleton f x

end



section AdditiveEquations

variable {A : Type*}
Throughout, suppose A is an additive commutative group.

Theorem reverse_difference
  Let a, b ∈ A.
  Then b - a = -(a - b).
Proof
  Then b - a = -(a - b)
    := (neg_sub a b).symm

Theorem rearrange_difference
  Let a, b, c ∈ A.
  Then a + c = b + ((a - b) + c).
Proof
  Then a + c = b + ((a - b) + c)
    := by rw [← add_assoc, add_comm b (a - b), sub_add_cancel]

Theorem difference_of_equal_sums
  Let a, b, c, d ∈ A.
  Suppose a + c = b + d.
  Then a - b = d - c.
Proof
  Because a + c = b + d, a - b = d - c
    := by rw [sub_eq_sub_iff_add_eq_add, (‹a + c = b + d›), add_comm b d]

Theorem difference_of_sums
  Let a, b, c, d ∈ A.
  Then (a + b) - (c + d) = (a - c) + (b - d).
Proof
  Then (a + b) - (c + d) = (a - c) + (b - d)
    := by simp only [sub_eq_add_neg, neg_add_rev, add_assoc, add_left_comm, add_comm]

Theorem subtract_zero
  Let a ∈ A.
  Then a - 0 = a.
Proof
  Then a - 0 = a
    := sub_zero a

end AdditiveEquations

section ProductSlotSums

variable {m : ℕ} {R : Type*} {X : Fin m → Type*}

Theorem sum_single_slots
  Suppose ∀ k, (X k) is an additive commutative monoid.
  Suppose ∀ k, R acts on (X k).
  Let d : Fin m → ℕ and b : (k : Fin m) → Fin (d k) → X k.
  Let a : Fin (∑ k, d k) → R and k ∈ Fin m.
  Suppose ∀ j : Fin m, ∀ r : R, r • (0 : X j) = 0.
  Then (∑ i, a i • concat (fun j l ↦ Pi.single j (b j l)) i) k =
    ∑ l, a (finSigmaFinEquiv ⟨k, l⟩) • b k l.
Proof
  We claim that (∀ j : Fin m, j ≠ k →
      (∑ l, a (finSigmaFinEquiv ⟨j, l⟩) • Pi.single j (b j l)) k = 0)
    Let j ∈ Fin m
    Suppose j ≠ k
    Because ∀ j : Fin m, ∀ r : R, r • (0 : X j) = 0, (∑ l, a (finSigmaFinEquiv ⟨j, l⟩) • Pi.single j (b j l)) k = 0
      := by
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne' this, (‹∀ j : Fin m, ∀ r : R, r • (0 : X j) = 0›),
          Finset.sum_const_zero]
  Then (∑ i, a i • concat (fun j l ↦ Pi.single j (b j l)) i) k =
      ∑ l, a (finSigmaFinEquiv ⟨k, l⟩) • b k l
    := by
      rw [sum_concat_smul, Finset.sum_apply, Fintype.sum_eq_single k this]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]

end ProductSlotSums



open Arta.Almanac.Sets

Theorem sum_equal_of_zero_padding
  Let A be a set.
  Suppose A is an additive commutative monoid.
  Let m, n ∈ ℕ and f : Fin m → A and g : Fin n → A.
  Suppose ∀ i : Fin m, n ≤ i.val → f i = 0.
  Suppose ∀ j : Fin n, m ≤ j.val → g j = 0.
  Suppose ∀ i : Fin m, ∀ j : Fin n, i.val = j.val → f i = g j.
  Then (∑ i, f i) = ∑ j, g j.
Proof
  Define F = fun i : ℕ ↦ if hi : i < m then f ⟨i, hi⟩ else 0
  Define G = fun i : ℕ ↦ if hi : i < n then g ⟨i, hi⟩ else 0
  We claim that ∀ i : ℕ, F i = G i
    Let i ∈ ℕ
    We consider the cases i < m ∧ i < n, i < m ∧ ¬ i < n,
        i < n ∧ ¬ i < m and ¬ i < m ∧ ¬ i < n
      := by omega
    Case i < m ∧ i < n
      Because i < m ∧ i < n,
          F i = G i, since ∀ k : Fin m, ∀ j : Fin n, k.val = j.val → f k = g j
        := by
          unfold F G
          rw [dite_eq_left (‹i < m ∧ i < n›).1, dite_eq_left (‹i < m ∧ i < n›).2]
          exact (‹∀ i : Fin m, ∀ j : Fin n, i.val = j.val → f i = g j›)
            ⟨i, (‹i < m ∧ i < n›).1⟩ ⟨i, (‹i < m ∧ i < n›).2⟩ rfl
    Case i < m ∧ ¬ i < n
      We have n ≤ i
        := Nat.le_of_not_gt (‹i < m ∧ ¬ i < n›).2
      Because i < m ∧ ¬ i < n,
          F i = G i, since ∀ k : Fin m, n ≤ k.val → f k = 0
        := by
          unfold F G
          rw [dite_eq_left (‹i < m ∧ ¬ i < n›).1,
            dite_eq_right (‹i < m ∧ ¬ i < n›).2]
          exact (‹∀ i : Fin m, n ≤ i.val → f i = 0›)
            ⟨i, (‹i < m ∧ ¬ i < n›).1⟩ ‹n ≤ i›
    Case i < n ∧ ¬ i < m
      We have m ≤ i
        := Nat.le_of_not_gt (‹i < n ∧ ¬ i < m›).2
      Because i < n ∧ ¬ i < m,
          F i = G i, since ∀ j : Fin n, m ≤ j.val → g j = 0
        := by
          unfold F G
          rw [dite_eq_right (‹i < n ∧ ¬ i < m›).2,
            dite_eq_left (‹i < n ∧ ¬ i < m›).1]
          exact ((‹∀ j : Fin n, m ≤ j.val → g j = 0›)
            ⟨i, (‹i < n ∧ ¬ i < m›).1⟩ ‹m ≤ i›).symm
    Case ¬ i < m ∧ ¬ i < n
      By the definitions of F and G, F i
          = 0
            := by rw [F_def]; exact dite_eq_right (‹¬ i < m ∧ ¬ i < n›).1
          = G i
            := by rw [G_def]; simp only [dite_eq_right (‹¬ i < m ∧ ¬ i < n›).2]
  We have (∑ i ∈ range (max m n), F i) = ∑ i ∈ range (max m n), G i,
      and call this hcommon
    := Finset.sum_congr rfl (fun i _ ↦ this i)
  We claim that ∀ i : Fin m, F i.val = f i
    Let i ∈ Fin m
    Then F i.val = f i
      := dite_eq_left i.isLt
  We have (∑ i, f i) = ∑ i : Fin m, F i.val, and call this hfTerms
    := (Finset.sum_congr rfl (fun i _ ↦ this i)).symm
  We have (∑ i, f i) = ∑ i ∈ range m, F i, and call this hfSum using hfTerms
    := by rw [hfTerms, Fin.sum_univ_eq_sum_range F m]
  We claim that ∀ j : Fin n, G j.val = g j
    Let j ∈ Fin n
    Then G j.val = g j
      := dite_eq_left j.isLt
  We have (∑ j, g j) = ∑ j : Fin n, G j.val, and call this hgTerms
    := (Finset.sum_congr rfl (fun j _ ↦ this j)).symm
  We have (∑ j, g j) = ∑ j ∈ range n, G j, and call this hgSum using hgTerms
    := by rw [hgTerms, Fin.sum_univ_eq_sum_range G n]
  We claim that ∀ i : ℕ, i ∉ range m → F i = 0
    Let i ∈ ℕ
    Suppose i ∉ range m
    We have ¬ i < m
      := mt Finset.mem_range.mpr ‹i ∉ range m›
    Then F i = 0
      := dite_eq_right this
  We have (∑ i ∈ range m, F i) = ∑ i ∈ range (max m n), F i,
      and call this hfExtended
    := Finset.sum_subset (by simp) (fun i _ hi ↦ this i hi)
  We claim that ∀ j : ℕ, j ∉ range n → G j = 0
    Let j ∈ ℕ
    Suppose j ∉ range n
    We have ¬ j < n
      := mt Finset.mem_range.mpr ‹j ∉ range n›
    Then G j = 0
      := dite_eq_right this
  We have (∑ j ∈ range n, G j) = ∑ j ∈ range (max m n), G j,
      and call this hgExtended
    := Finset.sum_subset (by simp) (fun j _ hj ↦ this j hj)
  Then (∑ i, f i) = ∑ j, g j, as desired using hfSum, hfExtended, hcommon, hgExtended and hgSum
    := by rw [hfSum, hfExtended, hcommon, ← hgExtended, ← hgSum]

Theorem sum_over_product
  Let X be a set.
  Let Y be a set.
  Let A be a set.
  Suppose Fintype X.
  Suppose Fintype Y.
  Suppose A is an additive commutative monoid.
  Let f : X × Y → A.
  Then (∑ i, f i) = ∑ x, ∑ y, f (x, y).
Proof
  Then (∑ i, f i) = ∑ x, ∑ y, f (x, y), as desired
    := Fintype.sum_prod_type f

Theorem product_of_sums
  Let X be a set.
  Let Y be a set.
  Let R be a set.
  Suppose Fintype X.
  Suppose Fintype Y.
  Suppose R is a semiring.
  Let a : X → R and b : Y → R.
  Then (∑ i, a i) ⋅ (∑ j, b j) = ∑ i, ∑ j, a i ⋅ b j.
Proof
  Then (∑ i, a i) ⋅ (∑ j, b j) = ∑ i, ∑ j, a i ⋅ b j, as desired
    := Finset.sum_mul_sum Finset.univ Finset.univ a b

Theorem sum_mapped_fibers
  Let X be a set.
  Let Y be a set.
  Let A be a set.
  Let B be a set.
  Suppose Fintype Y.
  Suppose DecidableEq Y.
  Suppose A is an additive commutative monoid.
  Suppose B is an additive commutative monoid.
  Let S : Finset X and κ : X → Y and f : X → A and h : Y → A → B.
  Suppose ∀ k, h k 0 = 0.
  Suppose ∀ k a b, h k (a + b) = h k a + h k b.
  Then (∑ k, h k (∑ i ∈ S.filter (fun i ↦ κ i = k), f i)) = ∑ i ∈ S, h (κ i) (f i).
Proof
  We claim that (∀ k : Y,
      h k (∑ i ∈ S.filter (fun i ↦ κ i = k), f i) =
      ∑ i ∈ S.filter (fun i ↦ κ i = k), h (κ i) (f i))
    Let k ∈ Y
    Because ∀ j, h j 0 = 0, h k (∑ i ∈ S.filter (fun i ↦ κ i = k), f i) =
        ∑ i ∈ S.filter (fun i ↦ κ i = k), h k (f i), and call this mapped using sum_map,
        since ∀ j a b, h j (a + b) = h j a + h j b
      := sum_map _ (f := h k) f (by simp [(‹∀ k, h k 0 = 0›)]) (fun x y ↦ (‹∀ k a b, h k (a + b) = h k a + h k b›) k x y)
    We claim that (∀ i ∈ S.filter (fun i ↦ κ i = k), h k (f i) = h (κ i) (f i))
      Let i ∈ X
      Suppose i ∈ S.filter (fun i ↦ κ i = k), and call this hi
      By hi, κ i = k
        := (Finset.mem_filter.mp hi).2
      Then h k (f i) = h (κ i) (f i)
        := by
          rw [this]
    By sum_equal, (∑ i ∈ S.filter (fun i ↦ κ i = k), h k (f i)) =
        ∑ i ∈ S.filter (fun i ↦ κ i = k), h (κ i) (f i)
      := sum_equal (S := _) this
    By mapped, h k (∑ i ∈ S.filter (fun i ↦ κ i = k), f i) =
        ∑ i ∈ S.filter (fun i ↦ κ i = k), h (κ i) (f i)
      := mapped.trans this
  By sum_equal, (∑ k, h k (∑ i ∈ S.filter (fun i ↦ κ i = k), f i)) =
      ∑ k, ∑ i ∈ S.filter (fun i ↦ κ i = k), h (κ i) (f i)
    := sum_equal (S := Finset.univ) (fun k _ ↦ this k)
  By sum_fiberwise, (∑ k, h k (∑ i ∈ S.filter (fun i ↦ κ i = k), f i)) =
      ∑ i ∈ S, h (κ i) (f i), as desired
    := by rw [this, sum_fiberwise S κ _]

Theorem sum_unique_fiber
  Let X be a set.
  Let Y be a set.
  Let A be a set.
  Suppose Fintype X.
  Suppose DecidableEq Y.
  Suppose A is an additive commutative monoid.
  Let κ : X → Y and f : X → A and k ∈ Y and j ∈ X.
  Suppose ∀ i, κ i = k ↔ i = j.
  Then (∑ i ∈ Finset.univ.filter (fun i ↦ κ i = k), f i) = f j.
Proof
  Because ∀ i, κ i = k ↔ i = j, κ j = k
    := ((‹∀ i, κ i = k ↔ i = j›) j).mpr rfl
  We have j ∈ (Finset.univ : Finset X) ∧ κ j = k
    := ⟨Finset.mem_univ j, this⟩
  We have j ∈ Finset.univ.filter (fun i ↦ κ i = k), and call this hj
    := Finset.mem_filter.mpr this
  We claim that ∀ i ∈ Finset.univ.filter (fun i ↦ κ i = k), i ≠ j → f i = 0
    Let i ∈ X
    Suppose i ∈ Finset.univ.filter (fun i ↦ κ i = k), and call this hi
    Suppose i ≠ j
    By hi, κ i = k
      := (Finset.mem_filter.mp hi).2
    Because ∀ i, κ i = k ↔ i = j, i = j
      := ((‹∀ i, κ i = k ↔ i = j›) i).mp this
    Then f i = 0
      := (‹i ≠ j› this).elim
  By hj, (∑ i ∈ Finset.univ.filter (fun i ↦ κ i = k), f i) = f j, as desired
    := Finset.sum_eq_single_of_mem j hj this

Theorem list_product_indexed
  Let X be a set.
  Let A be a set.
  Suppose A is a commutative monoid.
  Let l ∈ List X and f ∈ X → A.
  Then (l.map f).prod = ∏ i : Fin l.length, f (l.get i).
Proof
  We have l.map f = (List.ofFn l.get).map f
    := by rw [List.ofFn_get]
  Hence l.map f = List.ofFn (fun i : Fin l.length ↦ f (l.get i)), and call this hmap
    := this.trans List.map_ofFn
  By hmap, (l.map f).prod = ∏ i : Fin l.length, f (l.get i), as desired
    := by rw [hmap, Fin.prod_ofFn]

Theorem product_zero_iff
  Let X be a set.
  Let A be a set.
  Suppose Fintype X.
  Suppose A is a field.
  Let f ∈ X → A.
  Then (∏ i, f i) = 0 ↔ ∃ i, f i = 0.
Proof
  Then (∏ i, f i) = 0 ↔ ∃ i, f i = 0, as desired
    := by simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]



Theorem sum_nonnegative_real
  Let n ∈ ℕ and a : Fin n → ℝ.
  Suppose ∀ k, 0 ≤ a k.
  Then 0 ≤ ∑ k, a k.
Proof
  Then 0 ≤ ∑ k, a k, as desired
    := Finset.sum_nonneg (fun k _ ↦ this k)

Theorem sum_zero_iff_real
  Let n ∈ ℕ and a : Fin n → ℝ.
  Suppose ∀ k, 0 ≤ a k.
  Then (∑ k, a k) = 0 ↔ ∀ k, a k = 0.
Proof
  Then (∑ k, a k) = 0 ↔ ∀ k, a k = 0, as desired
    := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ Finset.univ) ↦ this k)]
      simp only [Finset.mem_univ, forall_true_left]

section DifferenceReconstruction

variable {A : Type*}
Throughout, suppose A is an additive commutative group.

Theorem add_difference
  Let a, b ∈ A.
  Then b + (a - b) = a.
Proof
  Then b + (a - b) = a, as desired
    := by rw [add_comm b (a - b), sub_add_cancel a b]

end DifferenceReconstruction

section InitialSum

variable {A : Type*}
Throughout, suppose A is an additive commutative monoid.

Theorem sum_initial_last
  Let n ∈ ℕ and f : Fin (n + 1) → A.
  Then ∑ i, f i = (∑ i : Fin n, f i.castSucc) + f (Fin.last n).
Proof
  Then ∑ i, f i = (∑ i : Fin n, f i.castSucc) + f (Fin.last n), as desired
    := Fin.sum_univ_castSucc f

Theorem sum_filter_initial
  Let n ∈ ℕ and f : Fin (n + 1) → A and k ∈ Fin n.
  Then (∑ j ∈ Finset.univ.filter (fun j ↦ j < k.castSucc), f j) =
    ∑ j ∈ Finset.univ.filter (fun j ↦ j < k), f j.castSucc.
Proof
  Note that ¬ Fin.last n < k.castSucc
    := by simp only [not_lt, Fin.le_last]
  Then (∑ j ∈ Finset.univ.filter (fun j ↦ j < k.castSucc), f j) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ j < k), f j.castSucc, as desired
    := by simp only [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff,
      this, ite_false, add_zero]

Theorem sum_filter_last
  Let n ∈ ℕ and f : Fin (n + 1) → A.
  Then (∑ j ∈ Finset.univ.filter (fun j ↦ j < Fin.last n), f j) =
    ∑ j : Fin n, f j.castSucc.
Proof
  Then (∑ j ∈ Finset.univ.filter (fun j ↦ j < Fin.last n), f j) =
      ∑ j : Fin n, f j.castSucc, as desired
    := by simp only [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.castSucc_lt_last,
      ite_true, lt_self_iff_false, ite_false, add_zero]

end InitialSum



section FiniteIndexSums

open Arta.Almanac.Sets
Throughout, let X be a set.
Throughout, let A be a set.
variable [Fintype X]
Throughout, suppose A is an additive commutative monoid.

Theorem sum_select_left
  Suppose DecidableEq X.
  Let i ∈ X and f : X → A.
  Then ∑ j, (if i = j then f j else 0) = f i.
Proof
  Then ∑ j, (if i = j then f j else 0) = f i, as desired
    := Finset.sum_ite_eq_of_mem Finset.univ i f (by simp)

Theorem sum_select_right
  Suppose DecidableEq X.
  Let i ∈ X and f : X → A.
  Then ∑ j, (if j = i then f j else 0) = f i.
Proof
  Then ∑ j, (if j = i then f j else 0) = f i, as desired
    := Finset.sum_ite_eq_of_mem' Finset.univ i f (by simp)

end FiniteIndexSums

section DoubleSums

open Arta.Almanac.Sets
Throughout, let X be a set.
Throughout, let Y be a set.
Throughout, let A be a set.
variable [Fintype X] [Fintype Y]
Throughout, suppose A is an additive commutative monoid.

Theorem sum_exchange
  Let f : X → Y → A.
  Then ∑ x, ∑ y, f x y = ∑ y, ∑ x, f x y.
Proof
  Then ∑ x, ∑ y, f x y = ∑ y, ∑ x, f x y, as desired
    := Finset.sum_comm

end DoubleSums

section FiniteSuccessorSums

open Arta.Almanac.Sets
Throughout, let A be a set.
Throughout, suppose A is an additive commutative monoid.

Theorem sum_fin_successor
  Let n ∈ ℕ and f : Fin (n + 1) → A.
  Then ∑ i, f i = f 0 + ∑ i : Fin n, f i.succ.
Proof
  Then ∑ i, f i = f 0 + ∑ i : Fin n, f i.succ, as desired
    := Fin.sum_univ_succ f

end FiniteSuccessorSums

section MultiplyingSums

open Arta.Almanac.Sets
Throughout, let X be a set.
Throughout, let R be a set.
Throughout, suppose R is a semiring.

Theorem sum_mul
  Let S : Finset X and f : X → R and a ∈ R.
  Then (∑ i ∈ S, f i) ⋅ a = ∑ i ∈ S, f i ⋅ a.
Proof
  Then (∑ i ∈ S, f i) ⋅ a = ∑ i ∈ S, f i ⋅ a, as desired
    := Finset.sum_mul S f a

end MultiplyingSums



section TabulatedSums

open Arta.Almanac.Sets
Throughout, let A be a set.
Throughout, suppose A is an additive commutative monoid.

Theorem sum_tabulated
  Let n ∈ ℕ and f : Fin n → A.
  Then (List.ofFn f).sum = ∑ i, f i.
Proof
  We use induction on n, for every f
  Case zero
    We have List.ofFn f = []
      := rfl
    Hence (List.ofFn f).sum = ∑ i, f i
      := by rw [this, List.sum_nil]; exact (Fin.sum_univ_zero f).symm
  Case succ n
    By the induction hypothesis, (List.ofFn f).sum = ∑ i, f i
      := by rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

end TabulatedSums



section FiniteProducts

open Arta.Almanac.Sets
Throughout, let X be a set.
Throughout, let A be a set.
variable [Fintype X]
Throughout, suppose A is a commutative group.

Theorem product_quotient
  Let f, g : X → A.
  Then ∏ i, f i / g i = (∏ i, f i) / ∏ i, g i.
Proof
  We have (∏ i, f i / g i) ⋅ (∏ i, g i) = ∏ i, f i
    := by rw [← Finset.prod_mul_distrib]; simp only [div_mul_cancel]
  Hence ∏ i, f i / g i = (∏ i, f i) / ∏ i, g i
    := eq_div_iff_mul_eq'.mpr this

Theorem product_permutation
  Let σ : Equiv.Perm X and f : X → A.
  Then ∏ i, f (σ i) = ∏ i, f i.
Proof
  We have Finset.univ.map σ.toEmbedding = Finset.univ
    := by simp
  Then ∏ i, f (σ i)
      = ∏ i ∈ Finset.univ.map σ.toEmbedding, f i
        := (Finset.prod_map Finset.univ σ.toEmbedding f).symm
      = ∏ i, f i, as desired
        := by rw [‹Finset.univ.map σ.toEmbedding = Finset.univ›]

end FiniteProducts

section FinitelySupportedProducts

open Arta.Almanac.Sets
Throughout, let X be a set.

Theorem coefficient_add
  Let f, g : Finsupp X ℚ and x ∈ X.
  Then (f + g) x = f x + g x.
Proof
  By the definition of addition, (f + g) x = f x + g x
    := rfl

Theorem coefficient_single
  Suppose DecidableEq X.
  Let x, y ∈ X and q ∈ ℚ.
  Then Finsupp.single x q y = if x = y then q else 0.
Proof
  The desired result follows from the definition of Finsupp.single
    := by simp only [Finsupp.single, Finsupp.coe_mk, Pi.single_apply, eq_comm]

Theorem coefficients_determine
  Let f, g : Finsupp X ℚ.
  Suppose ∀ x, f x = g x.
  Then f = g.
Proof
  Because ∀ x, f x = g x, f = g, as desired
    := Finsupp.ext (‹∀ x, f x = g x›)

Theorem finitely_supported_product_add
  Let f, g : Finsupp X ℚ and h : X → ℚ → ℝ.
  Suppose ∀ x, h x 0 = 1.
  Suppose ∀ x p q, h x (p + q) = h x p ⋅ h x q.
  Then (f + g).prod h = f.prod h ⋅ g.prod h.
Proof
  Because ∀ x, h x 0 = 1, (f + g).prod h = f.prod h ⋅ g.prod h, as desired,
      since ∀ x p q, h x (p + q) = h x p ⋅ h x q
    := Finsupp.prod_add_index' (‹∀ x, h x 0 = 1›) (‹∀ x p q, h x (p + q) = h x p ⋅ h x q›)

Theorem finitely_supported_product_single
  Let x ∈ X and q ∈ ℚ and h : X → ℚ → ℝ.
  Suppose h x 0 = 1.
  Then (Finsupp.single x q).prod h = h x q.
Proof
  Because h x 0 = 1, (Finsupp.single x q).prod h = h x q, as desired
    := Finsupp.prod_single_index (‹h x 0 = 1›)

Theorem coefficient_zero
  Let x ∈ X.
  Then (0 : Finsupp X ℚ) x = 0.
Proof
  By the definition of zero, (0 : Finsupp X ℚ) x = 0
    := Eq.refl ((Zero.zero : Finsupp X ℚ) x)

Theorem finitely_supported_product_zero
  Let h : X → ℚ → ℝ.
  Then (0 : Finsupp X ℚ).prod h = 1.
Proof
  By the definition of zero, (0 : Finsupp X ℚ).support = ∅
    := Eq.refl (Zero.zero : Finsupp X ℚ).support
  By the definition of product, (0 : Finsupp X ℚ).prod h
      = ∏ x ∈ (0 : Finsupp X ℚ).support, h x ((0 : Finsupp X ℚ) x)
        := rfl
      = ∏ x ∈ (∅ : Finset X), h x ((0 : Finsupp X ℚ) x), since (0 : Finsupp X ℚ).support = ∅
        := by rw [‹(0 : Finsupp X ℚ).support = ∅›]
      = 1, as desired
        := Finset.prod_empty

end FinitelySupportedProducts

Theorem list_product_nonnegative
  Let xs : List ℝ.
  Suppose ∀ x ∈ xs, 0 ≤ x.
  Then 0 ≤ xs.prod.
Proof
  Because ∀ x ∈ xs, 0 ≤ x, 0 ≤ xs.prod, as desired
    := List.prod_nonneg (‹∀ x ∈ xs, 0 ≤ x›)



Theorem zero_away_from_full_square
  Let n ∈ ℕ and a : Fin n → ℝ and j ∈ Fin n.
  Suppose (∑ k, a k ^ 2) = a j ^ 2.
  Then ∀ k, k ≠ j → a k = 0.
Proof
  We claim that (∀ k : Fin n, 0 ≤ a k ^ 2)
    Let k ∈ Fin n
    Then 0 ≤ a k ^ 2
      := sq_nonneg (a k)
  We have (∑ k ∈ Finset.univ.erase j, a k ^ 2) = 0
    := by linarith [Finset.add_sum_erase Finset.univ (fun k ↦ a k ^ 2) (by simp : j ∈ Finset.univ)]
  Let k ∈ Fin n
  Suppose k ≠ j
  We have k ≠ j ∧ k ∈ (Finset.univ : Finset (Fin n))
    := ⟨this, Finset.mem_univ k⟩
  We have k ∈ Finset.univ.erase j
    := Finset.mem_erase.mpr this
  We have a k ^ 2 = 0
    := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ ‹∀ k : Fin n, 0 ≤ a k ^ 2› k)).mp
      ‹(∑ k ∈ Finset.univ.erase j, a k ^ 2) = 0› k this
  Then a k = 0
    := by nlinarith

section

variable {A : Type*}
Throughout, suppose A is an additive commutative monoid.

open scoped Classical

Theorem sum_split_at
  Let X be a set.
  Suppose Fintype X and DecidableEq X.
  Let k ∈ X and a : X → A.
  Then (∑ i, a i) = a k + ∑ i ∈ Finset.univ.erase k, a i.
Proof
  Then (∑ i, a i) = a k + ∑ i ∈ Finset.univ.erase k, a i
    := (Finset.add_sum_erase Finset.univ a (by simp : k ∈ Finset.univ)).symm

end



section SupportedSums

variable {X A : Type*}
Throughout, suppose A is an additive commutative monoid.

Theorem sum_filter_supported
  Let S : Finset X and p : X → Prop and f : X → A.
  Suppose DecidablePred p.
  Suppose ∀ x ∈ S, ¬ p x → f x = 0.
  Then (∑ x ∈ S.filter p, f x) = ∑ x ∈ S, f x.
Proof
  We claim that (∀ x ∈ S, f x ≠ 0 → p x)
    Let x ∈ S
    Suppose f x ≠ 0
    Suppose for a contradiction that ¬ p x
    Because x ∈ S ∧ ¬ p x,
        f x = 0, since ∀ y ∈ S, ¬ p y → f y = 0
      := (‹∀ x ∈ S, ¬ p x → f x = 0›) x (‹x ∈ S ∧ ¬ p x›).1 (‹x ∈ S ∧ ¬ p x›).2
    This is a contradiction
  Then (∑ x ∈ S.filter p, f x) = ∑ x ∈ S, f x, as desired
    := Finset.sum_filter_of_ne this

Theorem sum_injective_supported
  Let m, n ∈ ℕ and q : Fin m → Fin n and f : Fin n → A.
  Suppose q is injective.
  Suppose ∀ i ∉ Set.range q, f i = 0.
  Then (∑ k, f (q k)) = ∑ i, f i.
Proof
  Because q is injective, (∑ k, f (q k)) = ∑ i, f i, as desired,
      since ∀ i ∉ Set.range q, f i = 0
    := Fintype.sum_of_injective q (‹Function.Injective q›) (f ∘ q) f (‹∀ i ∉ Set.range q, f i = 0›) (fun _ ↦ rfl)

Theorem sum_filter_indices
  Let k, m ∈ ℕ and q : Fin k → Fin m and p : Fin m → Prop and f : Fin m → A.
  Suppose DecidablePred p.
  Suppose q is injective.
  Suppose ∀ j, j ∈ Set.range q ↔ p j.
  Then (∑ i, f (q i)) = ∑ j ∈ Finset.univ.filter p, f j.
Proof
  Define S = Finset.univ.filter p
  We claim that (∀ i ∈ Finset.univ, q i ∈ S), and call this maps_into
    Let i ∈ (Finset.univ : Finset (Fin k))
    Because ∀ j, j ∈ Set.range q ↔ p j, p (q i)
      := ((‹∀ j, j ∈ Set.range q ↔ p j›) (q i)).mp ⟨i, rfl⟩
    We have q i ∈ Finset.univ ∧ p (q i)
      := ⟨Finset.mem_univ _, this⟩
    Then q i ∈ S
      := Finset.mem_filter.mpr this
  We claim that (∀ j ∈ S, ∃ i : Fin k, ∃ _ : i ∈ Finset.univ, q i = j), and call this onto
    Let j ∈ S
    We have p j
      := (Finset.mem_filter.mp ‹j ∈ S›).2
    Because ∀ j, j ∈ Set.range q ↔ p j, choose i ∈ Fin k such that q i = j
      := ((‹∀ j, j ∈ Set.range q ↔ p j›) j).mpr this
    We have i ∈ Finset.univ
      := Finset.mem_univ i
    Then ∃ i : Fin k, ∃ _ : i ∈ Finset.univ, q i = j, as desired
      := ⟨i, this, ‹q i = j›⟩
  By maps_into and onto,
      (∑ i, f (q i)) = ∑ j ∈ Finset.univ.filter p, f j, as desired
    := Finset.sum_bij (fun i _ ↦ q i) maps_into
      (fun i _ j _ h ↦ (‹Function.Injective q›) h) onto (fun _ _ ↦ rfl)

end SupportedSums

section CoordinateProducts

variable {R : Type*}
Throughout, suppose R is a field.

Theorem sum_coordinate_left
  Let n ∈ ℕ and a : Fin n → R and j ∈ Fin n.
  Then (∑ k, (if k = j then 1 else 0) ⋅ a k) = a j.
Proof
  Then (∑ k, (if k = j then 1 else 0) ⋅ a k) = a j, as desired
    := by simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

Theorem sum_coordinate_product
  Let n ∈ ℕ and a : Fin n → R and b ∈ R and j ∈ Fin n.
  Then (∑ k, a k ⋅ (if k = j then b else 0)) = a j ⋅ b.
Proof
  Then (∑ k, a k ⋅ (if k = j then b else 0)) = a j ⋅ b, as desired
    := by simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end CoordinateProducts



Theorem sum_only
  Let X be a set.
  Let A be a set.
  Suppose Fintype X.
  Suppose A is an additive commutative monoid.
  Let f ∈ X → A.
  Let j ∈ X.
  Suppose ∀ i, i ≠ j → f i = 0.
  Then (∑ i, f i) = f j.
Proof
  Then (∑ i, f i) = f j, as desired
    := Fintype.sum_eq_single j ‹∀ i, i ≠ j → f i = 0›

Theorem sum_counts_of_injective_list
  Let X be a set.
  Suppose DecidableEq X.
  Let m, n ∈ ℕ.
  Let a ∈ Fin n → X.
  Let b ∈ Fin m → X.
  Suppose b is injective.
  Suppose ∀ k, ∃ j, b j = a k.
  Then (∑ j, (Finset.univ.filter (fun k ↦ a k = b j)).card) = n.
Proof
  Choose f ∈ Fin n → Fin m such that ∀ k, b (f k) = a k
    := Classical.axiomOfChoice ‹∀ k, ∃ j, b j = a k›
  We claim that ∀ j, Finset.univ.filter (fun k ↦ a k = b j) = Finset.univ.filter (fun k ↦ f k = j), and call this filters
    Let j ∈ Fin m
    We claim that ∀ k, a k = b j ↔ f k = j
      Let k ∈ Fin n
      Then a k = b j ↔ f k = j, as desired
        := by rw [← ‹∀ k, b (f k) = a k› k]; exact ‹Function.Injective b›.eq_iff
    Then Finset.univ.filter (fun k ↦ a k = b j) = Finset.univ.filter (fun k ↦ f k = j), as desired
      := Finset.filter_congr (fun k _ ↦ this k)
  We claim that ∀ j, (Finset.univ.filter (fun k ↦ a k = b j)).card = (Finset.univ.filter (fun k ↦ f k = j)).card
    Let j ∈ Fin m
    By filters, (Finset.univ.filter (fun k ↦ a k = b j)).card = (Finset.univ.filter (fun k ↦ f k = j)).card, as desired
      := by rw [filters j]
  Then (∑ j, (Finset.univ.filter (fun k ↦ a k = b j)).card) = ∑ j, (Finset.univ.filter (fun k ↦ f k = j)).card, and call this counts
    := Finset.sum_congr rfl (fun j _ ↦ this j)
  We claim that ∀ k : Fin n, f k ∈ Finset.univ
    Let k ∈ Fin n
    Then f k ∈ Finset.univ, as desired
      := Finset.mem_univ (f k)
  We have (∑ j, (Finset.univ.filter (fun k ↦ f k = j)).card) = n
    := by rw [← Finset.card_eq_sum_card_fiberwise (fun k _ ↦ this k), Finset.card_univ, Fintype.card_fin]
  By counts, (∑ j, (Finset.univ.filter (fun k ↦ a k = b j)).card) = n, as desired
    := counts.trans this

Theorem equal_of_sum_equal_of_le
  Let n ∈ ℕ.
  Let a, b ∈ Fin n → ℕ.
  Suppose ∀ i, a i ≤ b i.
  Suppose (∑ i, a i) = ∑ i, b i.
  Then ∀ i, a i = b i.
Proof
  Let i ∈ Fin n
  Then a i = b i, as desired
    := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ ‹∀ i, a i ≤ b i› j)).mp
      ‹(∑ i, a i) = ∑ i, b i› i (by simp)

open scoped Classical

Theorem block_index_value
  Let m ∈ ℕ.
  Let d ∈ Fin m → ℕ.
  Let k ∈ Fin m.
  Let r ∈ Fin (d k).
  Then (finSigmaFinEquiv ⟨k, r⟩).val =
    (∑ j ∈ Finset.univ.filter (fun j ↦ j < k), d j) + r.val.
Proof
  We claim that ∀ i : Fin k.val, Fin.castLE k.isLt.le i ∈ Finset.univ.filter (fun j ↦ j < k)
    Let i ∈ Fin k.val
    We have Fin.castLE k.isLt.le i ∈ (Finset.univ : Finset (Fin m)) ∧
        Fin.castLE k.isLt.le i < k
      := ⟨Finset.mem_univ _, i.isLt⟩
    Then Fin.castLE k.isLt.le i ∈ Finset.univ.filter (fun j ↦ j < k), as desired
      := Finset.mem_filter.mpr this
  We claim that ∀ i j : Fin k.val, Fin.castLE k.isLt.le i = Fin.castLE k.isLt.le j → i = j
    Let i, j ∈ Fin k.val
    Suppose Fin.castLE k.isLt.le i = Fin.castLE k.isLt.le j
    Then i = j, as desired
      := Fin.castLE_injective k.isLt.le this
  We claim that ∀ j ∈ Finset.univ.filter (fun j ↦ j < k), ∃ i : Fin k.val, i ∈ Finset.univ ∧ Fin.castLE k.isLt.le i = j
    Let j ∈ Fin m
    Suppose j ∈ Finset.univ.filter (fun j ↦ j < k)
    We have j.val < k.val
      := (Finset.mem_filter.mp this).2
    Then ∃ i : Fin k.val, i ∈ Finset.univ ∧ Fin.castLE k.isLt.le i = j, as desired
      := ⟨⟨j.val, this⟩, Finset.mem_univ _, rfl⟩
  We have (∑ i : Fin k.val, d (Fin.castLE k.isLt.le i)) = ∑ j ∈ Finset.univ.filter (fun j ↦ j < k), d j
    := Finset.sum_nbij (fun i ↦ Fin.castLE k.isLt.le i)
      (fun i _ ↦ ‹∀ i : Fin k.val, Fin.castLE k.isLt.le i ∈ Finset.univ.filter (fun j ↦ j < k)› i)
      (fun i _ j _ equal ↦ ‹∀ i j : Fin k.val, Fin.castLE k.isLt.le i = Fin.castLE k.isLt.le j → i = j› i j equal)
      ‹∀ j ∈ Finset.univ.filter (fun j ↦ j < k), ∃ i : Fin k.val,
        i ∈ Finset.univ ∧ Fin.castLE k.isLt.le i = j›
      (fun _ _ ↦ rfl)
  Then (finSigmaFinEquiv ⟨k, r⟩).val =
      (∑ j ∈ Finset.univ.filter (fun j ↦ j < k), d j) + r.val, as desired
    := by rw [finSigmaFinEquiv_apply ⟨k, r⟩, this]

Theorem block_column
  Let A be a set.
  Suppose A is an additive commutative monoid.
  Let m ∈ ℕ.
  Let d ∈ Fin m → ℕ.
  Let B ∈ (k : Fin m) → Fin (d k) → Fin (d k) → A.
  Let k ∈ Fin m.
  Let s ∈ Fin (d k).
  Let i ∈ Fin (∑ j, d j).
  Then (∑ l, ∑ r : Fin (d l), ∑ t : Fin (d l),
    if i = finSigmaFinEquiv ⟨l, r⟩ ∧ finSigmaFinEquiv ⟨k, s⟩ = finSigmaFinEquiv ⟨l, t⟩
    then B l r t else 0) =
    ∑ r : Fin (d k), if i = finSigmaFinEquiv ⟨k, r⟩ then B k r s else 0.
Proof
  Define C = fun l ↦ fun r t : Fin (d l) ↦ if i = finSigmaFinEquiv ⟨l, r⟩ ∧ finSigmaFinEquiv ⟨k, s⟩ = finSigmaFinEquiv ⟨l, t⟩ then B l r t else 0
  We claim that ∀ l, l ≠ k → ∀ t : Fin (d l), finSigmaFinEquiv ⟨k, s⟩ ≠ finSigmaFinEquiv ⟨l, t⟩
    Let l ∈ Fin m
    Suppose l ≠ k
    Let t ∈ Fin (d l)
    Suppose finSigmaFinEquiv ⟨k, s⟩ = finSigmaFinEquiv ⟨l, t⟩
    Then (⟨k, s⟩ : (j : Fin m) × Fin (d j)) = ⟨l, t⟩
      := finSigmaFinEquiv.injective this
    Then l = k, a contradiction
      := (congrArg Sigma.fst this).symm
  We claim that ∀ l, l ≠ k → (∑ r : Fin (d l), ∑ t : Fin (d l),
      C l r t) = 0
    Let l ∈ Fin m
    Suppose l ≠ k
    Then (∑ r : Fin (d l), ∑ t : Fin (d l),
        C l r t) = 0, as desired
      := by simp only [C,‹∀ l, l ≠ k → ∀ t : Fin (d l), finSigmaFinEquiv ⟨k, s⟩ ≠ finSigmaFinEquiv ⟨l, t⟩› l this,
        and_false, ite_false, Finset.sum_const_zero]
  By sum_only, (∑ l, ∑ r : Fin (d l), ∑ t : Fin (d l),
      C l r t) =
      ∑ r : Fin (d k), ∑ t : Fin (d k),
      C k r t
    := sum_only (j := k) this
  We claim that ∀ r : Fin (d k), (∑ t : Fin (d k),
      C k r t) =
      if i = finSigmaFinEquiv ⟨k, r⟩ then B k r s else 0
    Let r ∈ Fin (d k)
    Then (∑ t : Fin (d k),
        C k r t) =
        if i = finSigmaFinEquiv ⟨k, r⟩ then B k r s else 0, as desired
      := by simp only [C, finSigmaFinEquiv.injective.eq_iff, Sigma.mk.inj_iff, heq_eq_eq,
        ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero]
  Then (∑ l, ∑ r : Fin (d l), ∑ t : Fin (d l), C l r t) =
      ∑ r : Fin (d k), if i = finSigmaFinEquiv ⟨k, r⟩ then B k r s else 0, as desired
    := by
      rw [‹(∑ l, ∑ r : Fin (d l), ∑ t : Fin (d l), C l r t) = ∑ r : Fin (d k), ∑ t : Fin (d k), C k r t›]
      exact sum_equal (S := Finset.univ) (fun r _ ↦ this r)

Theorem sum_inserted_terms
  Let X be a set.
  Suppose DecidableEq X.
  Let Y be a set.
  Let A be a set.
  Let C be a set.
  Suppose Fintype X.
  Suppose Fintype Y.
  Suppose A is an additive commutative monoid.
  Suppose C is an additive commutative monoid.
  Let e ∈ Y → X.
  Let b ∈ Y → A.
  Let h ∈ X → A → C.
  Suppose ∀ i, h i 0 = 0.
  Suppose ∀ i a b, h i (a + b) = h i a + h i b.
  Then (∑ i, h i (∑ r, if i = e r then b r else 0)) = ∑ r, h (e r) (b r).
Proof
  Define g = fun i r ↦ if i = e r then b r else 0
  We claim that ∀ i, h i (∑ r, g i r) = ∑ r, h i (g i r)
    Let i ∈ X
    We have h i 0 = 0
      := ‹∀ i, h i 0 = 0› i
    We have ∀ a b, h i (a + b) = h i a + h i b
      := ‹∀ i a b, h i (a + b) = h i a + h i b› i
    By sum_map, h i (∑ r, g i r) = ∑ r, h i (g i r), as desired
      := sum_map Finset.univ (fun r ↦ g i r) ‹h i 0 = 0› this
  By sum_equal, (∑ i, h i (∑ r, g i r)) = ∑ i, ∑ r, h i (g i r)
    := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  We have (∑ i, ∑ r, h i (g i r)) = ∑ r, ∑ i, h i (g i r)
    := Finset.sum_comm
  We claim that ∀ r, (∑ i, h i (g i r)) = h (e r) (b r)
    Let r ∈ Y
    Then (∑ i, h i (g i r)) = h (e r) (b r), as desired
      := by simp only [g, apply_ite, ‹∀ i, h i 0 = 0›, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  Then (∑ i, h i (∑ r, g i r)) = ∑ r, h (e r) (b r), as desired
    := by
      rw [‹(∑ i, h i (∑ r, g i r)) = ∑ i, ∑ r, h i (g i r)›,
        ‹(∑ i, ∑ r, h i (g i r)) = ∑ r, ∑ i, h i (g i r)›]
      exact sum_equal (S := Finset.univ) (fun r _ ↦ this r)



section IndexedCoefficients

variable {A : Type*}
Throughout, suppose A is an additive commutative monoid.

Theorem sum_select
  Let n ∈ ℕ and j ∈ Fin n and a : Fin n → A.
  Then (∑ i : Fin n, if i = j then a i else 0) = a j.
Proof
  Then (∑ i : Fin n, if i = j then a i else 0) = a j
    := Finset.sum_ite_eq_of_mem' Finset.univ j a (by simp)

Theorem sum_filter_index
  Let n ∈ ℕ and a : Fin n → A and i ∈ Fin n.
  Then (∑ j ∈ Finset.univ.filter (fun j ↦ j.val = i.val), a j) = a i.
Proof
  We claim that (∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val = i.val),
      j ≠ i → a j = 0)
    Let j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val = i.val)
    Suppose j ≠ i
    Then j.val = i.val
      := (Finset.mem_filter.mp ‹j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val = i.val)›).2
    Then j = i
      := Fin.ext this
    Thus a j = 0
      := (‹j ≠ i› this).elim
  We have i ∈ (Finset.univ : Finset (Fin n)) ∧ i.val = i.val
    := ⟨Finset.mem_univ i, rfl⟩
  We have i ∈ Finset.univ.filter (fun j : Fin n ↦ j.val = i.val)
    := Finset.mem_filter.mpr this
  Then (∑ j ∈ Finset.univ.filter (fun j ↦ j.val = i.val), a j) = a i
    := Finset.sum_eq_single_of_mem i this
      ‹∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val = i.val), j ≠ i → a j = 0›

Theorem sum_filter_index_above
  Let n, k ∈ ℕ and a : Fin n → A.
  Suppose n ≤ k.
  Then (∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), a j) = 0.
Proof
  We claim that (∀ j : Fin n, j.val ≠ k)
    Let j ∈ Fin n
    Then j.val ≠ k
      := by omega
  Then (∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), a j) = 0
    := by simp [this]

end IndexedCoefficients

Theorem sum_prefix_bound
  Let m ∈ ℕ and d : Fin m → ℕ and k ∈ Fin m and r ∈ ℕ.
  Suppose r < d k.
  Then (∑ j ∈ Finset.univ.filter (fun j ↦ j < k), d j) + r < ∑ j, d j.
Proof
  Define S = Finset.univ.filter (fun j : Fin m ↦ j < k)
  We have k ∉ S
    := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, not_false_eq_true]
  We have insert k S ⊆ Finset.univ
    := Finset.subset_univ _
  By sum_subset_naturals, (∑ j ∈ insert k S, d j) ≤ ∑ j, d j
    := sum_subset_naturals d this
  Then d k + (∑ j ∈ S, d j) ≤ ∑ j, d j
    := by rw [← Finset.sum_insert ‹k ∉ S›]; exact this
  Thus (∑ j ∈ Finset.univ.filter (fun j ↦ j < k), d j) + r < ∑ j, d j
    := by simp only [S] at this; omega

section CoordinateSums

variable {A : Type*}
Throughout, suppose A is an additive commutative monoid.

Theorem sum_equal_coordinates
  Let n, a, b ∈ ℕ and x ∈ A.
  Suppose a < n.
  Then (∑ i : Fin n, if i.val = a ∧ i.val = b then x else 0) =
    if a = b then x else 0.
Proof
  Choose j ∈ Fin n such that j.val = a
    := ⟨⟨a, ‹a < n›⟩, rfl⟩
  We consider the cases of a = b
  Case a = b
    Then (∑ i : Fin n, if i.val = a ∧ i.val = b then x else 0) = x, since j.val = a
      := by simp [← ‹a = b›, ← ‹j.val = a›, ← Fin.ext_iff]
  Case a ≠ b
    We claim that (∀ i : Fin n, ¬ (i.val = a ∧ i.val = b))
      Let i ∈ Fin n
      Suppose i.val = a ∧ i.val = b
      Then a = b, a contradiction
        := ‹i.val = a ∧ i.val = b›.1.symm.trans ‹i.val = a ∧ i.val = b›.2
    Thus (∑ i : Fin n, if i.val = a ∧ i.val = b then x else 0) = 0
      := by simp only [this, ite_false, Finset.sum_const_zero]

end CoordinateSums

section FiniteLists

variable {A : Type*}

Theorem cons_first
  Let n ∈ ℕ and a ∈ A and f : Fin n → A.
  Then Fin.cons (α := fun _ ↦ A) a f 0 = a.
Proof
  Then Fin.cons (α := fun _ ↦ A) a f 0 = a
    := Fin.cons_zero (α := fun _ ↦ A) a f

Theorem cons_rest
  Let n ∈ ℕ and a ∈ A and f : Fin n → A and i ∈ Fin n.
  Then Fin.cons (α := fun _ ↦ A) a f i.succ = f i.
Proof
  Then Fin.cons (α := fun _ ↦ A) a f i.succ = f i
    := Fin.cons_succ (α := fun _ ↦ A) a f i

Throughout, suppose A is an additive commutative monoid.

end FiniteLists

section FiniteProducts

variable {R : Type*}
Throughout, suppose R is a commutative monoid.

Theorem product_last
  Let n ∈ ℕ and f : Fin (n + 1) → R.
  Then (∏ i, f i) = (∏ i : Fin n, f i.castSucc) ⋅ f (Fin.last n).
Proof
  Then (∏ i, f i) = (∏ i : Fin n, f i.castSucc) ⋅ f (Fin.last n)
    := Fin.prod_univ_castSucc f

Theorem product_concat
  Let n ∈ ℕ and m : Fin n → ℕ and v : (k : Fin n) → Fin (m k) → R.
  Then (∏ i, concat v i) = ∏ k, ∏ j, v k j.
Proof
  Then (∏ i, concat v i) = ∏ k, ∏ j, v k j
    := by
      rw [Fintype.prod_equiv finSigmaFinEquiv.symm (concat v) (fun i ↦ v i.1 i.2) (fun _ ↦ rfl)]
      exact Fintype.prod_sigma _

variable {X Y : Type*} [Fintype X] [Fintype Y]

Theorem product_reindex
  Let e : X ≃ Y and g : Y → R.
  Then (∏ i, g (e i)) = ∏ i, g i.
Proof
  Then (∏ i, g (e i)) = ∏ i, g i
    := e.prod_comp g

end FiniteProducts

section Convolutions

variable {A : Type*}
Throughout, suppose A is an additive commutative monoid.

Theorem sum_fin_empty
  Let n ∈ ℕ and f : Fin n → A.
  Suppose n = 0.
  Then (∑ i, f i) = 0.
Proof
  We claim that (∀ i : Fin n, f i = 0)
    Let i ∈ Fin n
    We have i.val < n
      := i.isLt
    Then f i = 0
      := by omega
  Then (∑ i, f i) = 0
    := Finset.sum_eq_zero (fun i _ ↦ this i)

Theorem sum_pairs_by_total
  Let m ∈ ℕ and f : Fin (m + 1) → Fin (m + 1) → A.
  Then (∑ i, ∑ j, f i j) = ∑ k : Fin (2 ⋅ m + 1), ∑ i, ∑ j,
    if i.val + j.val = k.val then f i j else 0.
Proof
  We claim that (∀ q : Fin (m + 1) × Fin (m + 1), ∃ k : Fin (2 ⋅ m + 1), k.val = q.1.val + q.2.val)
    Let q ∈ Fin (m + 1) × Fin (m + 1)
    Then ∃ k : Fin (2 ⋅ m + 1), k.val = q.1.val + q.2.val
      := ⟨⟨q.1.val + q.2.val, by omega⟩, rfl⟩
  Choose κ ∈ (Fin (m + 1) × Fin (m + 1)) → Fin (2 ⋅ m + 1)
      such that ∀ q, (κ q).val = q.1.val + q.2.val, and call this index_values
    := Classical.axiomOfChoice this
  By sum_fiberwise,
      (∑ k, ∑ q ∈ Finset.univ.filter (fun q ↦ κ q = k), f q.1 q.2) = ∑ q : Fin (m + 1) × Fin (m + 1), f q.1 q.2
    := sum_fiberwise Finset.univ κ (fun q ↦ f q.1 q.2)
  By index_values, (∑ i, ∑ j, f i j) = ∑ k : Fin (2 ⋅ m + 1), ∑ i, ∑ j,
      if i.val + j.val = k.val then f i j else 0
    := by simp only [Finset.sum_filter, Fin.ext_iff, index_values, Fintype.sum_prod_type] at this; exact this.symm

Theorem sum_convolution_range
  Let m, k ∈ ℕ and f : ℕ → ℕ → A.
  Suppose k ≤ m.
  Then (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
    if i + j = k then f i j else 0) = ∑ i ∈ Finset.range (k + 1), if i ≤ k then f i (k - i) else 0.
Proof
  We claim that (∀ i ∈ Finset.range (m + 1),
      (∑ j ∈ Finset.range (m + 1), if i + j = k then f i j else 0) =
        if i ≤ k then f i (k - i) else 0), and call this inner_sum
    Let i ∈ Finset.range (m + 1)
    We consider the cases of i ≤ k
    Case i ≤ k
      We have k - i < m + 1
        := by omega
      Then k - i ∈ Finset.range (m + 1)
        := Finset.mem_range.mpr this
      We claim that (∀ j ∈ Finset.range (m + 1), j ≠ k - i →
          (if i + j = k then f i j else 0) = 0), and call this outside_entry
        Let j ∈ Finset.range (m + 1)
        Suppose j ≠ k - i
        Then i + j ≠ k
          := by omega
        Then (if i + j = k then f i j else 0) = 0
          := ite_eq_right this
      We have i + (k - i) = k
        := by omega
      By outside_entry, (∑ j ∈ Finset.range (m + 1), if i + j = k then f i j else 0) = f i (k - i)
        := by
          rw [Finset.sum_eq_single_of_mem (k - i) ‹k - i ∈ Finset.range (m + 1)› outside_entry]
          exact ite_eq_left this
    Case ¬ i ≤ k
      We claim that (∀ j ∈ Finset.range (m + 1), (if i + j = k then f i j else 0) = 0)
        Let j ∈ Finset.range (m + 1)
        We have i + j ≠ k
          := by omega
        Then (if i + j = k then f i j else 0) = 0
          := ite_eq_right this
      Then (∑ j ∈ Finset.range (m + 1), if i + j = k then f i j else 0) = 0
        := Finset.sum_eq_zero this
  By inner_sum and sum_equal,
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        if i + j = k then f i j else 0) =
      ∑ i ∈ Finset.range (m + 1), if i ≤ k then f i (k - i) else 0, and call this matched_sum
    := sum_equal inner_sum
  We claim that (∀ i : ℕ,
      i ∈ (Finset.range (m + 1)).filter (fun i ↦ i ≤ k) ↔ i ∈ Finset.range (k + 1))
    Let i ∈ ℕ
    Then i ∈ (Finset.range (m + 1)).filter (fun i ↦ i ≤ k) ↔ i ∈ Finset.range (k + 1)
      := by simp only [Finset.mem_filter, Finset.mem_range]; omega
  We have (Finset.range (m + 1)).filter (fun i ↦ i ≤ k) = Finset.range (k + 1)
    := Finset.ext this
  We claim that (∀ i ∈ Finset.range (k + 1), i ≤ k), and call this bounds
    Let i ∈ Finset.range (k + 1)
    We have i < k + 1
      := Finset.mem_range.mp ‹i ∈ Finset.range (k + 1)›
    Then i ≤ k
      := by omega
  By bounds, (Finset.range (k + 1)).filter (fun i ↦ i ≤ k) = Finset.range (k + 1)
    := Finset.filter_eq_self.mpr bounds
  By matched_sum, (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      if i + j = k then f i j else 0) = ∑ i ∈ Finset.range (k + 1), if i ≤ k then f i (k - i) else 0
    := by rw [matched_sum, ← Finset.sum_filter, ← Finset.sum_filter,
      ‹(Finset.range (m + 1)).filter (fun i ↦ i ≤ k) = Finset.range (k + 1)›, this]

Theorem sum_convolution
  Let m, k ∈ ℕ and f : ℕ → ℕ → A.
  Suppose k ≤ m.
  Then (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    if i.val + j.val = k then f i.val j.val else 0) =
      ∑ i : Fin (k + 1), if i.val ≤ k then f i.val (k - i.val) else 0.
Proof
  By sum_convolution_range,
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        if i + j = k then f i j else 0) = ∑ i ∈ Finset.range (k + 1), if i ≤ k then f i (k - i) else 0
    := sum_convolution_range f ‹k ≤ m›
  Then (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if i.val + j.val = k then f i.val j.val else 0) =
        ∑ i : Fin (k + 1), if i.val ≤ k then f i.val (k - i.val) else 0
    := by simp only [Finset.sum_range] at this; exact this

Theorem sum_split_zero
  Let n ∈ ℕ and f : ℕ → A.
  Suppose 0 < n.
  Then (∑ i : Fin n, f i.val) = f 0 + ∑ i : Fin n, if i.val = 0 then 0 else f i.val.
Proof
  We claim that (∀ i : Fin n, f i.val =
      (if i.val = 0 then f 0 else 0) + (if i.val = 0 then 0 else f i.val))
    Let i ∈ Fin n
    We consider the cases of i.val = 0
    Case i.val = 0
      Then f i.val = f 0 + 0
        := by rw [this, add_zero]
    Case i.val ≠ 0
      Then f i.val = 0 + f i.val
        := (zero_add _).symm
  By sum_equal and sum_add_distrib, (∑ i : Fin n, f i.val) =
      (∑ i : Fin n, if i.val = 0 then f 0 else 0) +
        ∑ i : Fin n, if i.val = 0 then 0 else f i.val, and call this separated_sum
    := by rw [sum_equal (S := Finset.univ) (fun i _ ↦ this i)]; exact sum_add_distrib _ _ _
  By sum_equal_coordinates,
      (∑ i : Fin n, if i.val = 0 ∧ i.val = 0 then f 0 else 0) =
        if 0 = 0 then f 0 else 0
    := sum_equal_coordinates 0 (f 0) ‹0 < n›
  Then (∑ i : Fin n, if i.val = 0 then f 0 else 0) = f 0
    := by simp only [and_self] at this; exact this
  By separated_sum, (∑ i : Fin n, f i.val) =
      f 0 + ∑ i : Fin n, if i.val = 0 then 0 else f i.val
    := by rw [separated_sum, this]

Theorem sum_two_entries
  Let n ∈ ℕ and f : Fin n → A and i, j ∈ Fin n.
  Suppose i ≠ j.
  Suppose ∀ k : Fin n, k ≠ i ∧ k ≠ j → f k = 0.
  Then (∑ k, f k) = f i + f j.
Proof
  Then (∑ k, f k) = f i + f j
    := Fintype.sum_eq_add i j ‹i ≠ j› ‹∀ k : Fin n, k ≠ i ∧ k ≠ j → f k = 0›

end Convolutions

section ProductsOfSums

variable {X Y R : Type*}
Throughout, suppose R is a semiring.

Theorem sum_pairs_weighted_by_total
  Let m ∈ ℕ and f : ℕ → ℕ → R and g : ℕ → R.
  Then (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), f i.val j.val ⋅ g (i.val + j.val)) =
    ∑ k : Fin (2 ⋅ m + 1),
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i.val + j.val = k.val then f i.val j.val else 0) ⋅ g k.val.
Proof
  We claim that (∀ k : Fin (2 ⋅ m + 1), ∀ i j : Fin (m + 1),
      (if i.val + j.val = k.val then f i.val j.val ⋅ g (i.val + j.val) else 0) =
        (if i.val + j.val = k.val then f i.val j.val else 0) ⋅ g k.val), and call this weighted_entry
    Let k ∈ Fin (2 ⋅ m + 1)
    Let i, j ∈ Fin (m + 1)
    We consider the cases of i.val + j.val = k.val
    Case i.val + j.val = k.val
      Then f i.val j.val ⋅ g (i.val + j.val) = f i.val j.val ⋅ g k.val
        := by rw [this]
    Case i.val + j.val ≠ k.val
      Then 0 = 0 ⋅ g k.val
        := (zero_mul _).symm
  We claim that (∀ k : Fin (2 ⋅ m + 1),
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i.val + j.val = k.val then f i.val j.val ⋅ g (i.val + j.val) else 0) =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i.val + j.val = k.val then f i.val j.val else 0) ⋅ g k.val), and call this weighted_sum
    Let k ∈ Fin (2 ⋅ m + 1)
    By weighted_entry and sum_equal,
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i.val + j.val = k.val then f i.val j.val ⋅ g (i.val + j.val) else 0) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (if i.val + j.val = k.val then f i.val j.val else 0) ⋅ g k.val
      := sum_equal (fun i _ ↦ sum_equal (fun j _ ↦ weighted_entry k i j))
    By sum_mul,
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i.val + j.val = k.val then f i.val j.val ⋅ g (i.val + j.val) else 0) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i.val + j.val = k.val then f i.val j.val else 0) ⋅ g k.val
      := by rw [this]; simp only [sum_mul]
  By sum_pairs_by_total,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), f i.val j.val ⋅ g (i.val + j.val)) =
      ∑ k : Fin (2 ⋅ m + 1), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i.val + j.val = k.val then f i.val j.val ⋅ g (i.val + j.val) else 0
    := sum_pairs_by_total _
  By weighted_sum and sum_equal,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), f i.val j.val ⋅ g (i.val + j.val)) =
      ∑ k : Fin (2 ⋅ m + 1),
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i.val + j.val = k.val then f i.val j.val else 0) ⋅ g k.val
    := by rw [this]; exact sum_equal (fun k _ ↦ weighted_sum k)

end ProductsOfSums

open scoped Classical

Theorem reverse_fin_value
  Let n ∈ ℕ and i ∈ Fin n.
  Then (Fin.revPerm i).val = n - 1 - i.val.
Proof
  Then (Fin.revPerm i).val = n - 1 - i.val
    := by simp only [Fin.revPerm_apply, Fin.val_rev]; omega

section NestedTuples

variable {A : Type*}

Definition flatten_blocks
  Let m ∈ ℕ and p : Fin m → ℕ and d : (k : Fin m) → Fin (p k) → ℕ.
  Let b : (k : Fin m) → (j : Fin (p k)) → Fin (d k j) → A.
  Define flatten_blocks b = fun h : Fin (∑ k, p k) ↦
    b (finSigmaFinEquiv.symm h).1 (finSigmaFinEquiv.symm h).2.

Theorem concat_flatten_reindex
  Let m ∈ ℕ and p : Fin m → ℕ and d : (k : Fin m) → Fin (p k) → ℕ.
  Let b : (k : Fin m) → (j : Fin (p k)) → Fin (d k j) → A.
  Then ∃ e : Fin (∑ h, concat d h) ≃ Fin (∑ k, ∑ j, d k j),
    ∀ i, concat (flatten_blocks b) i = concat (fun k ↦ concat (b k)) (e i).
Proof
  Define e = finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongrLeft (β := fun h : (k : Fin m) × Fin (p k) ↦ Fin (d h.1 h.2)) finSigmaFinEquiv.symm).trans
      ((Equiv.sigmaAssoc (fun k j ↦ Fin (d k j))).trans
        ((Equiv.sigmaCongrRight (fun _k : Fin m ↦ finSigmaFinEquiv)).trans finSigmaFinEquiv)))
  Take e
  Let i ∈ Fin (∑ h, concat d h)
  We have e i = finSigmaFinEquiv
      ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv.symm i).1).1,
        finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv.symm i).1).2,
          (finSigmaFinEquiv.symm i).2⟩⟩
    := rfl
  Then concat (flatten_blocks b) i = concat (fun k ↦ concat (b k)) (e i), as desired
    := by rw [this, concat_at]; exact
      (concat_at (b (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm i).1).1)
        (finSigmaFinEquiv.symm i).2).symm

end NestedTuples

Theorem sum_triple_equal
  Let A be a set.
  Suppose A is an additive commutative monoid.
  Let m ∈ ℕ and d : Fin m → ℕ.
  Let f, g : (k : Fin m) → Fin (d k) → Fin (d k) → A.
  Suppose ∀ k r s, f k r s = g k r s.
  Then (∑ k, ∑ r, ∑ s, f k r s) = ∑ k, ∑ r, ∑ s, g k r s.
Proof
  We claim that (∀ k r, (∑ s, f k r s) = ∑ s, g k r s)
    Let k ∈ Fin m
    Let r ∈ Fin (d k)
    By sum_equal, (∑ s, f k r s) = ∑ s, g k r s
      := sum_equal (fun s _ ↦ (‹∀ k r s, f k r s = g k r s›) k r s)
  We claim that (∀ k, (∑ r, ∑ s, f k r s) = ∑ r, ∑ s, g k r s)
    Let k ∈ Fin m
    By sum_equal, (∑ r, ∑ s, f k r s) = ∑ r, ∑ s, g k r s
      := sum_equal (fun r _ ↦ ‹∀ k r, (∑ s, f k r s) = ∑ s, g k r s› k r)
  By sum_equal, (∑ k, ∑ r, ∑ s, f k r s) = ∑ k, ∑ r, ∑ s, g k r s
    := sum_equal (fun k _ ↦ this k)



Theorem integer_cast_negative
  Let R be a set.
  Suppose Ring R.
  Let a ∈ ℤ.
  Then ((-a : ℤ) : R) = -(a : R).
Proof
  Then ((-a : ℤ)) = -(a : R)
    := Int.cast_neg a

Theorem integer_power_add
  Let a ∈ ℤ and m, n ∈ ℕ.
  Then a ^ (m + n) = a ^ m ⋅ a ^ n.
Proof
  Then a ^ (m + n) = a ^ m ⋅ a ^ n
    := pow_add a m n

Theorem integer_power_succ
  Let a ∈ ℤ and n ∈ ℕ.
  Then a ^ (n + 1) = a ^ n ⋅ a.
Proof
  Then a ^ (n + 1) = a ^ n ⋅ a
    := pow_succ a n

section NegatingSums

variable {X A : Type*}
Throughout, suppose A is an additive commutative group.

Theorem finset_sum_negate
  Let S : Finset X and f : X → A.
  Then (∑ i ∈ S, -f i) = -(∑ i ∈ S, f i).
Proof
  Then (∑ i ∈ S, -f i) = -(∑ i ∈ S, f i)
    := Finset.sum_neg_distrib f

end NegatingSums

section TupleSums

variable {A R : Type*} [Fintype A]
Throughout, suppose R is an additive commutative monoid.

Theorem sum_empty_tuple
  Let f : (Fin 0 → A) → R.
  Then (∑ v, f v) = f Fin.elim0.
Proof
  Then (∑ v, f v) = f Fin.elim0
    := Fintype.sum_unique f

Theorem sum_tuple_cons
  Let n ∈ ℕ and f : (Fin (n + 1) → A) → R.
  Then (∑ v, f v) = ∑ x : A, ∑ w : Fin n → A, f (Fin.cons (α := fun _ ↦ A) x w).
Proof
  We have (∑ v, f v) = ∑ p : A × (Fin n → A), f ((Fin.consEquiv (fun _ ↦ A)) p)
    := (Equiv.sum_comp (Fin.consEquiv (fun _ ↦ A)) f).symm
  Then (∑ v, f v) = ∑ x : A, ∑ w : Fin n → A, f (Fin.cons (α := fun _ ↦ A) x w)
    := by rw [this]; exact Fintype.sum_prod_type _

end TupleSums

section TupleProducts

variable {A R : Type*}
Throughout, suppose R is a commutative monoid.

Theorem product_tuple_cons
  Let n ∈ ℕ and b : A → Fin (n + 1) → R and x ∈ A and v : Fin n → A.
  Then (∏ k, b (Fin.cons (α := fun _ ↦ A) x v k) k) = b x 0 ⋅ ∏ k, b (v k) k.succ.
Proof
  Then (∏ k, b (Fin.cons (α := fun _ ↦ A) x v k) k) = b x 0 ⋅ ∏ k, b (v k) k.succ
    := by rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]

end TupleProducts

section SupportedSums

variable {X A : Type*} [Fintype X]
Throughout, suppose A is an additive commutative monoid.

variable {P : X → Prop} [Fintype {x // P x}]

Theorem sum_supported_on
  Let f : X → A.
  Suppose ∀ x, ¬ P x → f x = 0.
  Then (∑ x, f x) = ∑ y : {x // P x}, f y.val.
Proof
  We claim that (∀ x, x ∉ Set.range (Subtype.val : {x // P x} → X) → f x = 0)
    Let x ∈ X
    Suppose x ∉ Set.range (Subtype.val : {x // P x} → X)
    We claim that ¬ P x
      Suppose P x
      We have x ∈ Set.range (Subtype.val : {x // P x} → X)
        := ⟨⟨x, this⟩, rfl⟩
      This is a contradiction
    Because ∀ x, ¬ P x → f x = 0, f x = 0
      := (‹∀ x, ¬ P x → f x = 0›) x this
  Then (∑ x, f x) = ∑ y : {x // P x}, f y.val
    := (Fintype.sum_of_injective Subtype.val Subtype.val_injective
      (fun y ↦ f y.val) f this (fun _ ↦ rfl)).symm

end SupportedSums


section ProductLemmas

variable {X R : Type*} [Fintype X]
Throughout, suppose R is a commutative monoid.

Theorem product_is_one
  Let f : X → R.
  Suppose ∀ i, f i = 1.
  Then (∏ i, f i) = 1.
Proof
  Because ∀ i, f i = 1, (∏ i, f i) = 1
    := Finset.prod_eq_one (fun i _ ↦ (‹∀ i, f i = 1›) i)

end ProductLemmas

section ReindexingProducts

variable {X Y R : Type*} [Fintype X] [Fintype Y]
Throughout, suppose R is a commutative monoid.

end ReindexingProducts

section UpdatingProducts

variable {R : Type*}
Throughout, suppose R is a commutative monoid.

Theorem product_update
  Let n ∈ ℕ and v : Fin n → R and k ∈ Fin n and x ∈ R.
  Then (∏ i, Function.update v k x i) = x ⋅ ∏ i ∈ Finset.univ.erase k, v i.
Proof
  Then (∏ i, Function.update v k x i) = x ⋅ ∏ i ∈ Finset.univ.erase k, v i
    := by rw [← Finset.sdiff_singleton_eq_erase]; exact Finset.prod_update_of_mem (by simp) v x

end UpdatingProducts

section ZeroProduct

variable {X R : Type*} [Fintype X]

Theorem product_is_zero
  Suppose CommMonoidWithZero R.
  Let f : X → R and k ∈ X.
  Suppose f k = 0.
  Then (∏ i, f i) = 0.
Proof
  Then (∏ i, f i) = 0
    := Finset.prod_eq_zero (by simp) ‹f k = 0›

end ZeroProduct

section SingletonSums

variable {X A : Type*} [Fintype X] [DecidableEq X]
Throughout, suppose A is an additive commutative monoid.

Theorem sum_single_value
  Let j ∈ X and a ∈ A.
  Then (∑ i, if i = j then a else 0) = a.
Proof
  Then (∑ i, if i = j then a else 0) = a
    := Finset.sum_ite_eq_of_mem' Finset.univ j (fun _ ↦ a) (by simp)

end SingletonSums

section OneIndexSums

variable {A : Type*}
Throughout, suppose A is an additive commutative monoid.

end OneIndexSums

section CountingPairs

variable {X : Type*} [Fintype X] [DecidableEq X]

Theorem sum_remove_two
  Let f : X → ℤ and j, k ∈ X.
  Suppose j ≠ k.
  Then (∑ i, f i) = f j + f k + ∑ i ∈ (Finset.univ.erase j).erase k, f i.
Proof
  We have k ≠ j ∧ k ∈ Finset.univ
    := ⟨Ne.symm ‹j ≠ k›, Finset.mem_univ k⟩
  We have k ∈ (Finset.univ : Finset X).erase j
    := Finset.mem_erase.mpr this
  We have (∑ i ∈ (Finset.univ.erase j).erase k, f i) + f k = ∑ i ∈ Finset.univ.erase j, f i
    := Finset.sum_erase_add _ _ this
  We have (∑ i ∈ Finset.univ.erase j, f i) + f j = ∑ i, f i
    := Finset.sum_erase_add _ _ (by simp : j ∈ Finset.univ)
  Then (∑ i, f i) = f j + f k + ∑ i ∈ (Finset.univ.erase j).erase k, f i
    := by omega

Theorem removed_two_member
  Let j, k, i ∈ X.
  Then i ∈ (Finset.univ.erase j).erase k ↔ i ≠ j ∧ i ≠ k.
Proof
  Then i ∈ (Finset.univ.erase j).erase k ↔ i ≠ j ∧ i ≠ k
    := by simp only [Finset.mem_erase, Finset.mem_univ, and_true]; exact and_comm

omit [DecidableEq X] in

Theorem count_pairs_as_sum
  Let p : X → X → Prop.
  Suppose DecidableRel p.
  Then ((Finset.univ.filter (fun q : X × X ↦ p q.1 q.2)).card) =
    ∑ i, ∑ j, if p i j then (1 : ℤ) else 0.
Proof
  Then ((Finset.univ.filter (fun q : X × X ↦ p q.1 q.2)).card) =
      ∑ i, ∑ j, if p i j then (1 : ℤ) else 0
    := by rw [Finset.natCast_card_filter, Fintype.sum_prod_type]

omit [Fintype X] [DecidableEq X] in

Theorem sum_even_integers
  Let S ∈ Finset X and f : X → ℤ.
  Suppose ∀ i ∈ S, ∃ a : ℤ, f i = 2 ⋅ a.
  Then ∃ a : ℤ, (∑ i ∈ S, f i) = 2 ⋅ a.
Proof
  Define P = fun x : ℤ ↦ ∃ a : ℤ, x = 2 ⋅ a
  We claim that ∀ x y : ℤ, P x → P y → P (x + y)
    Let x, y ∈ ℤ
    Suppose ∃ a : ℤ, x = 2 ⋅ a
    Suppose ∃ b : ℤ, y = 2 ⋅ b
    Choose a ∈ ℤ such that x = 2 ⋅ a
      := ‹∃ a : ℤ, x = 2 ⋅ a›
    Choose b ∈ ℤ such that y = 2 ⋅ b
      := ‹∃ b : ℤ, y = 2 ⋅ b›
    Take a + b
    Then x + y = 2 ⋅ (a + b), as desired
      := by omega
  We have (0 : ℤ) = 2 ⋅ 0
    := rfl
  Because ∀ x y : ℤ, P x → P y → P (x + y),
      ∃ a : ℤ, (∑ i ∈ S, f i) = 2 ⋅ a, as desired using this,
      since ∀ i ∈ S, ∃ a : ℤ, f i = 2 ⋅ a
    := Finset.sum_induction f P
      (‹∀ x y : ℤ, P x → P y → P (x + y)›)
      ⟨0, ‹(0 : ℤ) = 2 ⋅ 0›⟩ (‹∀ i ∈ S, ∃ a : ℤ, f i = 2 ⋅ a›)

end CountingPairs



section FiniteSupport

open Arta.Almanac.Sets
Throughout, let X be a set.
Throughout, let A be a set.
Throughout, suppose A is an additive commutative monoid.

Theorem erased_member_ne
  Suppose DecidableEq X.
  Let S : Finset X and i, j ∈ X.
  Suppose i ∈ S.erase j.
  Then i ≠ j.
Proof
  Because i ∈ S.erase j, i ≠ j, as desired
    := Finset.ne_of_mem_erase (‹i ∈ S.erase j›)

Theorem sum_supported_at
  Suppose Fintype X.
  Let f : X → A and j ∈ X.
  Suppose ∀ i, i ≠ j → f i = 0.
  Then ∑ i, f i = f j.
Proof
  Because ∀ i, i ≠ j → f i = 0, ∑ i, f i = f j, as desired
    := Fintype.sum_eq_single j (‹∀ i, i ≠ j → f i = 0›)

Theorem sum_four
  Let f : Fin 4 → A.
  Then ∑ i, f i = f 0 + f 1 + f 2 + f 3.
Proof
  By sum_fin_successor, ∑ i, f i = f 0 + ∑ i : Fin 3, f i.succ
    := sum_fin_successor (n := 3) (f := f)
  We have (1 : Fin 3).succ = (2 : Fin 4), and call this secondPosition
    := Fin.ext (by decide)
  We have ((1 : Fin 2).succ).succ = (3 : Fin 4), and call this thirdPosition
    := Fin.ext (by decide)
  The desired result follows from sum_fin_successor, sum_one, secondPosition and thirdPosition
    := by
      rw [‹∑ i, f i = f 0 + ∑ i : Fin 3, f i.succ›, sum_fin_successor, sum_fin_successor, sum_one]
      simp only [Fin.succ_zero_eq_one, secondPosition, thirdPosition, add_assoc]

end FiniteSupport



theorem evaluation_product_update {I R : Type*} [Fintype I] [DecidableEq I] [Field R]
    {X : I → Type*} (f : (i : I) → X i → R) (u : (i : I) → X i) (k : I) (v : X k) :
    (∏ i, f i (Function.update u k v i)) =
      f k v ⋅ ∏ i ∈ Finset.univ \ {k}, f i (u i) := by
  We have (fun i ↦ f i (Function.update u k v i)) =
      Function.update (fun i ↦ f i (u i)) k (f k v), and call this evaluation
    := funext (fun i ↦ Function.apply_update f u k v i)
  We have k ∈ Finset.univ
    := Finset.mem_univ k
  The desired result follows from evaluation
    := by rw [evaluation]; exact Finset.prod_update_of_mem this _ _

Theorem bijection_moves_up
  Let n ∈ ℕ and f : Fin n → Fin n.
  Suppose f is a bijection.
  Suppose f ≠ id.
  Then ∃ k : Fin n, k < f k.
Proof
  Suppose not
  We claim that (∀ k : Fin n, (f k).val ≤ k.val)
    Let k ∈ Fin n
    We claim that (¬ k < f k)
      Suppose k < f k
      Then ∃ j : Fin n, j < f j, a contradiction
        := ⟨k, ‹k < f k›⟩
    Then (f k).val ≤ k.val
      := by omega
  We have (∑ k, (f k).val) = ∑ k : Fin n, k.val, and call this equalSums
    := Fintype.sum_bijective f ‹Function.Bijective f› (fun k ↦ (f k).val) (fun k ↦ k.val) (fun _ ↦ rfl)
  We claim that (∀ k : Fin n, f k = k)
    Let k ∈ Fin n
    Suppose not
    We have (f k).val ≤ k.val
      := ‹∀ k : Fin n, (f k).val ≤ k.val› k
    We have (f k).val < k.val
      := by omega
    We have ∃ j ∈ Finset.univ, (f j).val < j.val
      := ⟨k, Finset.mem_univ k, this⟩
    We have (∑ j, (f j).val) < ∑ j : Fin n, j.val
      := Finset.sum_lt_sum (fun j _ ↦ ‹∀ k : Fin n, (f k).val ≤ k.val› j) this
    Then (∑ j, (f j).val) ≠ ∑ j : Fin n, j.val
      := ne_of_lt this
    This contradicts equalSums
  Then f = id, a contradiction
    := funext this

theorem paired_indicator {I J K R : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [CommSemiring R] (e : I ≃ J × K) (i j : I) :
    (if (e i).1 = (e j).1 then (1 : R) else 0) ⋅
      (if (e i).2 = (e j).2 then 1 else 0) = if i = j then 1 else 0 := by
  We consider the cases of i = j
  Case i = j
    By this, (if (e i).1 = (e j).1 then (1 : R) else 0) ⋅
        (if (e i).2 = (e j).2 then 1 else 0) = 1
      := by rw [‹i = j›]; simp
  Case ¬ i = j
    We claim that (e i ≠ e j)
      Suppose e i = e j
      Then i = j, a contradiction
        := e.injective this
    We consider the cases of (e i).1 = (e j).1
    Case (e i).1 = (e j).1
      We claim that ((e i).2 ≠ (e j).2)
        Suppose (e i).2 = (e j).2
        We have e i = e j
          := Prod.ext ‹(e i).1 = (e j).1› this
        This is a contradiction
      Hence (1 : R) ⋅ (if (e i).2 = (e j).2 then 1 else 0) = 0
        := by rw [ite_eq_right this]; exact mul_zero _
    Case ¬ (e i).1 = (e j).1
      Then (0 : R) ⋅ (if (e i).2 = (e j).2 then 1 else 0) = 0
        := zero_mul _

theorem paired_sum_product {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K] [CommSemiring R]
    (e : K ≃ I × J) (a : I → R) (b : J → R) :
    (∑ k, a (e k).1 ⋅ b (e k).2) = (∑ i, a i) ⋅ ∑ j, b j := by
  Define products = fun p : I × J ↦ a p.1 ⋅ b p.2
  We have (∑ k, products (e k)) = ∑ p, products p
    := e.sum_comp products
  We have (∑ p : I × J, a p.1 ⋅ b p.2) = (∑ i, a i) ⋅ ∑ j, b j
    := by rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  Hence (∑ k, a (e k).1 ⋅ b (e k).2) = (∑ i, a i) ⋅ ∑ j, b j
    := ‹(∑ k, products (e k)) = ∑ p, products p›.trans this

Theorem family_indicator
  Let R be a set.
  Suppose CommSemiring R.
  Let m, N ∈ ℕ and n : Fin m → ℕ and e : Fin N ≃ ((k : Fin m) → Fin (n k)) and i, j ∈ Fin N.
  Then (∏ k, if e i k = e j k then (1 : R) else 0) = if i = j then 1 else 0.
Proof
  We consider the cases of i = j
  Case i = j
    By this, (∏ k, if e i k = e j k then (1 : R) else 0) = 1
      := by rw [‹i = j›]; simp
  Case ¬ i = j
    We claim that (∃ k, e i k ≠ e j k)
      Suppose not
      We claim that (∀ k, e i k = e j k)
        Let k ∈ Fin m
        Suppose not
        Then ∃ k : Fin m, e i k ≠ e j k, a contradiction
          := ⟨k, ‹¬ e i k = e j k›⟩
      We have e i = e j
        := funext this
      Then i = j, a contradiction
        := e.injective this
    Choose k ∈ Fin m such that e i k ≠ e j k
      := this
    We have (if e i k = e j k then (1 : R) else 0) = 0
      := ite_eq_right this
    We have k ∈ Finset.univ
      := Finset.mem_univ k
    Hence (∏ k, if e i k = e j k then (1 : R) else 0) = 0
      := by exact Finset.prod_eq_zero this ‹(if e i k = e j k then (1 : R) else 0) = 0›

Theorem product_grouped_by_values
  Let A be a set.
  Let R be a set.
  Suppose DecidableEq A.
  Suppose R is a commutative monoid.
  Let m, n ∈ ℕ and a : Fin n → A and b : Fin m → A.
  Suppose b is injective.
  Suppose ∀ i, ∃ j, b j = a i.
  Let g : A → R.
  Then (∏ i, g (a i)) = ∏ j, g (b j) ^ (Finset.univ.filter (fun i ↦ a i = b j)).card.
Proof
  Define values = fun j ↦ g (b j)
  Choose index ∈ Fin n → Fin m such that ∀ i, b (index i) = a i
    := Classical.axiomOfChoice ‹∀ i, ∃ j, b j = a i›
  We claim that (∀ i j, index i = j ↔ a i = b j)
    Let i ∈ Fin n
    Let j ∈ Fin m
    First suppose index i = j
      Then a i = b j, as desired
        := by rw [← ‹∀ i, b (index i) = a i› i, ‹index i = j›]
    Conversely, suppose a i = b j
      We have b (index i) = b j
        := by rw [‹∀ i, b (index i) = a i› i, this]
      Then index i = j, as desired
        := ‹Function.Injective b› this
  We claim that (∀ j, (Finset.univ.filter (fun i ↦ index i = j)).card =
      (Finset.univ.filter (fun i ↦ a i = b j)).card), and call this counts
    Let j ∈ Fin m
    Then (Finset.univ.filter (fun i ↦ index i = j)).card =
        (Finset.univ.filter (fun i ↦ a i = b j)).card
      := by rw [Finset.filter_congr (fun i _ ↦ ‹∀ i j, index i = j ↔ a i = b j› i j)]
  We have (∏ j, g (b j) ^ (Finset.univ.filter (fun i ↦ index i = j)).card) =
      ∏ i, g (b (index i)), and call this partition
    := by simp only [← Finset.prod_const]; exact Finset.prod_fiberwise' Finset.univ index values
  We claim that (∀ i, g (b (index i)) = g (a i))
    Let i ∈ Fin n
    Then g (b (index i)) = g (a i)
      := by rw [‹∀ i, b (index i) = a i› i]
  We have (∏ i, g (b (index i))) = ∏ i, g (a i)
    := Finset.prod_congr rfl (fun i _ ↦ this i)
  We claim that (∀ j, g (b j) ^ (Finset.univ.filter (fun i ↦ index i = j)).card =
      g (b j) ^ (Finset.univ.filter (fun i ↦ a i = b j)).card)
    Let j ∈ Fin m
    The desired result follows from counts
      := by rw [counts j]
  We have (∏ j, g (b j) ^ (Finset.univ.filter (fun i ↦ index i = j)).card) =
      ∏ j, g (b j) ^ (Finset.univ.filter (fun i ↦ a i = b j)).card
    := Finset.prod_congr rfl (fun j _ ↦ this j)
  The desired result follows from partition
    := by rw [← this, partition, ‹(∏ i, g (b (index i))) = ∏ i, g (a i)›]

Theorem reindexed_product_update
  Let X be a set.
  Let R be a set.
  Suppose R is a field.
  Let n ∈ ℕ and σ : Fin n → Fin n.
  Suppose σ is injective.
  Let evaluate : Fin n → X → R and u : Fin n → X and k ∈ Fin n and v ∈ X.
  Then (∏ i, evaluate i (Function.update u (σ k) v (σ i))) =
    evaluate k v ⋅ ∏ i ∈ Finset.univ \ {k}, evaluate i (u (σ i)).
Proof
  Define composed = fun i ↦ u (σ i)
  Define product = fun w : Fin n → X ↦ ∏ i, evaluate i (w i)
  We have (fun i ↦ Function.update u (σ k) v (σ i)) = Function.update composed k v,
      and call this update
    := Function.update_comp_eq_of_injective' u ‹Function.Injective σ› k v
  We have (∏ i, evaluate i (Function.update u (σ k) v (σ i))) =
      ∏ i, evaluate i (Function.update composed k v i) using update
    := congrArg product update
  The desired result follows from this and evaluation_product_update
    := by rw [this]; exact evaluation_product_update evaluate composed k v



Theorem product_nonnegative
  Let n ∈ ℕ and a : Fin n → ℝ.
  Suppose ∀ k, 0 ≤ a k.
  Then 0 ≤ ∏ k, a k.
Proof
  Because ∀ k, 0 ≤ a k, 0 ≤ ∏ k, a k, as desired
    := Finset.prod_nonneg (fun k _ ↦ (‹∀ k, 0 ≤ a k›) k)

Theorem product_monotone
  Let n ∈ ℕ and a, b : Fin n → ℝ.
  Suppose ∀ k, 0 ≤ a k.
  Suppose ∀ k, a k ≤ b k.
  Then (∏ k, a k) ≤ ∏ k, b k.
Proof
  Because ∀ k, 0 ≤ a k, (∏ k, a k) ≤ ∏ k, b k, as desired, since ∀ k, a k ≤ b k
    := Finset.prod_le_prod₀ (fun k _ ↦ (‹∀ k, 0 ≤ a k›) k) (fun k _ ↦ (‹∀ k, a k ≤ b k›) k)

Theorem product_enumeration
  Let X be a set.
  Let R be a set.
  Suppose R is a commutative monoid.
  Let S : Finset X and m ∈ ℕ and e : Fin m ≃ S and f : X → R.
  Then (∏ i, f (e i).val) = ∏ x ∈ S, f x.
Proof
  We have (∏ i, f (e i).val) = ∏ x : S, f x.val
    := e.prod_comp (fun x ↦ f x.val)
  Hence (∏ i, f (e i).val) = ∏ x ∈ S, f x
    := by rw [this]; exact Finset.prod_coe_sort S f

Theorem product_partition
  Let X be a set.
  Let R be a set.
  Suppose R is a commutative monoid.
  Let S : Finset X and P : X → Prop and f : X → R.
  Suppose DecidablePred P.
  Then (∏ x ∈ S, f x) = (∏ x ∈ S.filter P, f x) ⋅ ∏ x ∈ S.filter (fun x ↦ ¬ P x), f x.
Proof
  We have S.filter P ∪ S.filter (fun x ↦ ¬ P x) = S
    := Finset.filter_union_filter_not_eq (p := P) S
  We have Disjoint (S.filter P) (S.filter (fun x ↦ ¬ P x))
    := Finset.disjoint_filter_filter_not S S P
  Then (∏ x ∈ S, f x)
      = ∏ x ∈ S.filter P ∪ S.filter (fun x ↦ ¬ P x), f x
        := by rw [‹S.filter P ∪ S.filter (fun x ↦ ¬ P x) = S›]
      = (∏ x ∈ S.filter P, f x) ⋅ ∏ x ∈ S.filter (fun x ↦ ¬ P x), f x, as desired
        := Finset.prod_union ‹Disjoint (S.filter P) (S.filter (fun x ↦ ¬ P x))›

Theorem product_lower_pairs
  Let R be a set.
  Suppose R is a commutative monoid.
  Let n ∈ ℕ and f : Fin n → Fin n → R.
  Then (∏ j : Fin n, ∏ i : Fin j.val, f (Arta.Almanac.FiniteSets.lowerIndex j i) j) =
    ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), f p.1 p.2.
Proof
  Define S = Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  We have (∏ q : (j : Fin n) × Fin j.val, f (Arta.Almanac.FiniteSets.lowerIndex q.1 q.2) q.1) =
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, f p.val.1 p.val.2
    := Fintype.prod_equiv (Arta.Almanac.FiniteSets.lowerPairEquiv n) _ _ (fun _ ↦ rfl)
  We have (∏ j : Fin n, ∏ i : Fin j.val, f (Arta.Almanac.FiniteSets.lowerIndex j i) j) =
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, f p.val.1 p.val.2
    := by
      rw [← this]
      exact (Fintype.prod_sigma (fun q : (j : Fin n) × Fin j.val ↦
        f (Arta.Almanac.FiniteSets.lowerIndex q.1 q.2) q.1)).symm
  We claim that (∀ p : Fin n × Fin n, p ∈ S ↔ p.1 < p.2)
    Let p ∈ Fin n × Fin n
    The desired result follows from the definition of S
      := by simp only [S_def, Finset.mem_filter, Finset.mem_univ, true_and]
  Hence (∏ j : Fin n, ∏ i : Fin j.val, f (Arta.Almanac.FiniteSets.lowerIndex j i) j) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), f p.1 p.2
    := by
      rw [‹(∏ j : Fin n, ∏ i : Fin j.val, f (Arta.Almanac.FiniteSets.lowerIndex j i) j) =
        ∏ p : {p : Fin n × Fin n // p.1 < p.2}, f p.val.1 p.val.2›]
      exact (Finset.prod_subtype S this (fun p : Fin n × Fin n ↦ f p.1 p.2)).symm

Theorem product_multiply
  Let R be a set.
  Suppose R is a commutative monoid.
  Let n ∈ ℕ and a, b : Fin n → R.
  Then (∏ k, a k ⋅ b k) = (∏ k, a k) ⋅ ∏ k, b k.
Proof
  We use induction on n, for every a and b
  Case zero
    By product_empty, (∏ k, a k ⋅ b k) = (∏ k, a k) ⋅ ∏ k, b k
      := by simp only [product_empty, mul_one]
  Case succ n
    By product_successor and the induction hypothesis, (∏ k, a k ⋅ b k) = (∏ k, a k) ⋅ ∏ k, b k
      := by rw [product_successor, product_successor, product_successor, ih, mul_mul_mul_comm]

-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "data that holds proofs"
  finProdFinEquiv, finSigmaFinEquiv
-- END scope plumbing

end Arta.Almanac.FiniteSums
