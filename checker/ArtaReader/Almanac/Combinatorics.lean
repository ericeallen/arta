import ArtaReader.Almanac.FiniteSets
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Combinatorics.Digraph.Basic

namespace Arta.Almanac.Combinatorics

open Arta.Almanac.FiniteSets
open Arta.Almanac.Sets hiding Predicate.Nonempty


arta_chunk

Definition binomial
  Let n, k ∈ ℕ.
  Define binomial n k = Nat.choose n k.

Definition hamming_distance
  Let X be a set.
  Let n ∈ ℕ.
  Suppose DecidableEq X.
  Let u, v : Fin n → X.
  Define hamming_distance u v = hammingDist u v.

Theorem binomial_zero
  Let n ∈ ℕ.
  Then binomial n 0 = 1.
Proof
  Then binomial n 0 = 1, as desired
    := Nat.choose_zero_right n

Theorem binomial_self
  Let n ∈ ℕ.
  Then binomial n n = 1.
Proof
  Then binomial n n = 1, as desired
    := Nat.choose_self n

Theorem pascal
  Let n, k ∈ ℕ.
  Then binomial (n + 1) (k + 1) = binomial n k + binomial n (k + 1).
Proof
  Then binomial (n + 1) (k + 1) = binomial n k + binomial n (k + 1), as desired
    := Nat.choose_succ_succ' n k

Theorem pigeonhole
  Let X be a set.
  Let Y be a set.
  Let S : Finset X and T : Finset Y and f : X → Y.
  Suppose T.card < S.card.
  Suppose ∀ x ∈ S, f x ∈ T.
  Then ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f x = f y.
Proof
  Because T.card < S.card, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f x = f y, since ∀ x ∈ S, f x ∈ T
    := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (‹T.card < S.card›) (‹∀ x ∈ S, f x ∈ T›)

Theorem hamming_zero_iff
  Let X be a set.
  Let n ∈ ℕ.
  Suppose DecidableEq X.
  Let u, v : Fin n → X.
  Then hamming_distance u v = 0 ↔ u = v.
Proof
  Then hamming_distance u v = 0 ↔ u = v, as desired
    := hammingDist_eq_zero



noncomputable section
open scoped Classical

Theorem hamming_triangle
  Let I be a set.
  Let X be a set.
  Suppose Fintype I and DecidableEq X.
  Let x, y, z : I → X.
  Then hammingDist x z ≤ hammingDist x y + hammingDist y z.
Proof
  Then hammingDist x z ≤ hammingDist x y + hammingDist y z, as desired
    := hammingDist_triangle x y z

Theorem hamming_commutative
  Let I be a set.
  Let X be a set.
  Suppose Fintype I and DecidableEq X.
  Let x, y : I → X.
  Then hammingDist x y = hammingDist y x.
Proof
  Then hammingDist x y = hammingDist y x, as desired
    := hammingDist_comm x y

Theorem hamming_self
  Let I be a set.
  Let X be a set.
  Suppose Fintype I and DecidableEq X.
  Let x : I → X.
  Then hammingDist x x = 0.
Proof
  Then hammingDist x x = 0, as desired
    := hammingDist_self x

def finiteMinimum {C : Type} [Fintype C] [Nonempty C] (f : C → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty f

Theorem finite_minimum_le_iff
  Let C be a set.
  Suppose Fintype C and Nonempty C.
  Let f : C → ℕ and R ∈ ℕ.
  Then finiteMinimum f ≤ R ↔ ∃ c, f c ≤ R.
Proof
  Then finiteMinimum f ≤ R ↔ ∃ c, f c ≤ R, as desired
    := by simp [finiteMinimum, Finset.inf'_le_iff]

Theorem finite_minimum_attained
  Let C be a set.
  Suppose Fintype C and Nonempty C.
  Let f : C → ℕ.
  Then ∃ c, f c = finiteMinimum f.
Proof
  Choose c such that c ∈ Finset.univ ∧ finiteMinimum f = f c
    := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  Then ∃ c, f c = finiteMinimum f, as desired
    := ⟨c, ‹c ∈ (Finset.univ : Finset C) ∧ finiteMinimum f = f c›.2.symm⟩

Theorem finite_minimum_le_value
  Let C be a set.
  Suppose Fintype C and Nonempty C.
  Let f : C → ℕ and c ∈ C.
  Then finiteMinimum f ≤ f c.
Proof
  Then finiteMinimum f ≤ f c, as desired
    := Finset.inf'_le _ (by simp)

Theorem finite_minimum_constant
  Let C be a set.
  Suppose Fintype C and Nonempty C.
  Let n ∈ ℕ.
  Then finiteMinimum (C := C) (fun _ ↦ n) = n.
Proof
  Then finiteMinimum (C := C) (fun _ ↦ n) = n, as desired
    := by simp [finiteMinimum]


Theorem finite_empty_or_nonempty
  Let I be a set.
  Let A : Finset I.
  Then A = ∅ ∨ A is nonempty.
Proof
  Then A = ∅ ∨ A is nonempty, as desired
    := Finset.eq_empty_or_nonempty A

Theorem finite_card_singleton
  Let I be a set.
  Let i ∈ I.
  Then ({i} : Finset I).card = 1.
Proof
  Then ({i} : Finset I).card = 1, as desired
    := Finset.card_singleton i

Theorem finite_card_insert
  Let I be a set.
  Suppose DecidableEq I.
  Let A : Finset I and i ∈ I.
  Suppose i ∉ A.
  Then (insert i A).card = A.card + 1.
Proof
  Because i ∉ A, (insert i A).card = A.card + 1, as desired
    := Finset.card_insert_of_notMem (‹i ∉ A›)

Theorem finite_card_union
  Let I be a set.
  Suppose DecidableEq I.
  Let A, B : Finset I.
  Suppose Disjoint A B.
  Then (A ∪ B).card = A.card + B.card.
Proof
  Because Disjoint A B, (A ∪ B).card = A.card + B.card, as desired
    := Finset.card_union_of_disjoint (‹Disjoint A B›)


Theorem finite_card_bijection
  Let I be a set.
  Let J be a set.
  Let A : Finset I and B : Finset J and f : I → J.
  Suppose ∀ a ∈ A, f a ∈ B.
  Suppose ∀ a ∈ A, ∀ a' ∈ A, f a = f a' → a = a'.
  Suppose ∀ b ∈ B, ∃ a ∈ A, f a = b.
  Then A.card = B.card.
Proof
  Because (∀ a ∈ A, ∀ a' ∈ A, f a = f a' → a = a') ∧ (∀ b ∈ B, ∃ a ∈ A, f a = b),
      A.card = B.card, since ∀ a ∈ A, f a ∈ B
    := Finset.card_nbij f (‹∀ a ∈ A, f a ∈ B›)
      (‹(∀ a ∈ A, ∀ a' ∈ A, f a = f a' → a = a') ∧ (∀ b ∈ B, ∃ a ∈ A, f a = b)›.1)
      (‹(∀ a ∈ A, ∀ a' ∈ A, f a = f a' → a = a') ∧ (∀ b ∈ B, ∃ a ∈ A, f a = b)›.2)


Theorem finite_fin_product_card
  Let M, L ∈ ℕ.
  Then Fintype.card (Fin M × Fin L) = M ⋅ L.
Proof
  Then Fintype.card (Fin M × Fin L) = M ⋅ L, as desired
    := by simp

Theorem integer_difference_bound
  Let a, b ∈ ℕ.
  Suppose a ≤ b + 1.
  Suppose b ≤ a + 1.
  Then |(a) - (b : ℤ)| ≤ 1.
Proof
  Then |(a) - (b : ℤ)| ≤ 1, as desired
    := by rw [abs_le]; omega

end


-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "the classes of Mathlib.Algebra.Order.Floor.Defs"
  classes in Mathlib.Algebra.Order.Floor.Defs
arta_plumbing "Prop-valued instances"
  FloorSemiring.instCharZero
arta_plumbing "data that holds proofs"
  Filter.atTop
-- END scope plumbing

end Arta.Almanac.Combinatorics
