-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.Basic

import ArtaReader
import ArtaReader.Almanac.Functions
import ArtaReader.Almanac.LeanLibrary.Nat

namespace OAI


attribute [local phrase "X is a set"] Arta.Almanac.Sets.IsSet

arta_book

noncomputable section
open scoped Classical BigOperators

namespace Paper320

open Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums Arta.Almanac.Functions

variable {I J : Type}

def compose (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    (I × J → Bool) → Bool :=
  fun x ↦ f (fun i ↦ g (fun j ↦ x (i, j)))

Lemma compose_flip_sensitive_iff
  Let f : (I → Bool) → Bool
  Let g : (J → Bool) → Bool
  Let x : I × J → Bool
  Let i ∈ I
  Let j ∈ J
  Then compose f g (flip x {(i, j)}) ≠ compose f g x ↔
        g (flip (fun a ↦ x (i, a)) {j}) ≠ g (fun a ↦ x (i, a)) ∧
        f (flip (fun k ↦ g (fun a ↦ x (k, a))) {i}) ≠
          f (fun k ↦ g (fun a ↦ x (k, a)))
Proof
  Define y = fun k ↦ g (fun a ↦ x (k, a))
  Define y' = fun k ↦ g (fun a ↦ flip x {(i, j)} (k, a))
  We consider the cases g (flip (fun a ↦ x (i, a)) {j}) = g (fun a ↦ x (i, a))
      and g (flip (fun a ↦ x (i, a)) {j}) ≠ g (fun a ↦ x (i, a))
  Case g (flip (fun a ↦ x (i, a)) {j}) = g (fun a ↦ x (i, a))
    We claim that y' = y
      By extensionality, it suffices to show that ∀ k, y' k = y k
      Let k ∈ I
      We consider the cases k = i and k ≠ i
      Case k = i
        Because g (flip (fun a ↦ x (i, a)) {j}) = g (fun a ↦ x (i, a)), y' k = y k, as desired using flip_prod_same
          := by
            rw [‹k = i›]
            unfold y' y
            rw [flip_prod_same x i j]
            exact ‹g (flip (fun a ↦ x (i, a)) {j}) = g (fun a ↦ x (i, a))›
      Case k ≠ i
        By flip_prod_other, y' k = y k, as desired
          := by unfold y' y; rw [flip_prod_other (x := x) (j := i) (k := k) (i := j) ‹k ≠ i›]
    Then compose f g (flip x {(i, j)}) ≠ compose f g x ↔
        g (flip (fun a ↦ x (i, a)) {j}) ≠ g (fun a ↦ x (i, a)) ∧
        f (flip (fun k ↦ g (fun a ↦ x (k, a))) {i}) ≠ f (fun k ↦ g (fun a ↦ x (k, a))), as desired
      := by
        unfold y' y at this
        unfold compose
        rw [this]
        simp only [ne_eq, not_true_eq_false, false_and, ‹g (flip (fun a ↦ x (i, a)) {j}) = g (fun a ↦ x (i, a))›]
  Case g (flip (fun a ↦ x (i, a)) {j}) ≠ g (fun a ↦ x (i, a))
    Because g (flip (fun a ↦ x (i, a)) {j}) ≠ g (fun a ↦ x (i, a)), g (flip (fun a ↦ x (i, a)) {j}) = Bool.not (g (fun a
        ↦ x (i, a))) using boolean_changed
      := boolean_changed ‹g (flip (fun a ↦ x (i, a)) {j}) ≠ g (fun a ↦ x (i, a))›
    We claim that y' = flip y {i}
      By extensionality, it suffices to show that ∀ k, y' k = flip y {i} k
      Let k ∈ I
      We consider the cases k = i and k ≠ i
      Case k = i
        Because g (flip (fun a ↦ x (i, a)) {j}) = Bool.not (g (fun a ↦ x (i, a))), y' k = flip y {i} k, as desired using flip_prod_same
          := by
            rw [‹k = i›]
            unfold y'
            rw [flip_prod_same, flip_singleton_self]
            exact ‹g (flip (fun a ↦ x (i, a)) {j}) = Bool.not (g (fun a ↦ x (i, a)))›
      Case k ≠ i
        By flip_prod_other, y' k = flip y {i} k, as desired
          := by
            unfold y'
            rw [flip_prod_other (x := x) (j := i) (k := k) (i := j) ‹k ≠ i›,
              flip_singleton_other (x := y) ‹k ≠ i›]
    Then compose f g (flip x {(i, j)}) ≠ compose f g x ↔
        g (flip (fun a ↦ x (i, a)) {j}) ≠ g (fun a ↦ x (i, a)) ∧
        f (flip (fun k ↦ g (fun a ↦ x (k, a))) {i}) ≠ f (fun k ↦ g (fun a ↦ x (k, a))), as desired
      := by
        unfold y' y at this
        unfold compose
        rw [this]
        exact (and_iff_right ‹g (flip (fun a ↦ x (i, a)) {j}) ≠ g (fun a ↦ x (i, a))›).symm

Lemma compose_zero
  Let f : (I → Bool) → Bool
  Let g : (J → Bool) → Bool
  Suppose g (fun _ ↦ false) = false
  Then compose f g (fun _ ↦ false) = f (fun _ ↦ false)
Proof
  Because g (fun _ ↦ false) = false, compose f g (fun _ ↦ false) = f (fun _ ↦ false), as desired
    := by simp only [compose, ‹g (fun _ ↦ false) = false›]

Lemma compose_flip_product_zero
  Let f : (I → Bool) → Bool
  Let g : (J → Bool) → Bool
  Let C : Finset I
  Let D : Finset J
  Suppose g (fun _ ↦ false) = false
  Suppose g (flip (fun _ ↦ false) D) ≠ g (fun _ ↦ false)
  Then compose f g (flip (fun _ ↦ false) (C ×ˢ D)) = f (flip (fun _ ↦ false) C)
Proof
  By boolean_changed, g (flip (fun _ ↦ false) D) = Bool.not (g (fun _ ↦ false))
    := boolean_changed ‹g (flip (fun _ ↦ false) D) ≠ g (fun _ ↦ false)›
  Hence g (flip (fun _ ↦ false) D) = true
    := by rw [‹g (fun _ ↦ false) = false›] at this; exact this
  We claim that ∀ i, g (fun j ↦ flip (fun _ ↦ false) (C ×ˢ D) (i, j)) = flip (fun _ ↦ false) C i
    Let i ∈ I
    We consider the cases i ∈ C and i ∉ C
    Case i ∈ C
      We claim that (fun j ↦ flip (fun _ ↦ false) (C ×ˢ D) (i, j)) = flip (fun _ ↦ false) D
        By extensionality, it suffices to show that ∀ j,
            flip (fun _ ↦ false) (C ×ˢ D) (i, j) = flip (fun _ ↦ false) D j
        Let j ∈ J
        Then flip (fun _ ↦ false) (C ×ˢ D) (i, j) = flip (fun _ ↦ false) D j, as desired
          := by simp only [flip, member_product, ‹i ∈ C›, true_and]
      Because g (flip (fun _ ↦ false) D) = true, g (fun j ↦ flip (fun _ ↦ false) (C ×ˢ D) (i, j)) = flip (fun _ ↦ false) C i, as desired
        := by rw [this, ‹g (flip (fun _ ↦ false) D) = true›]; simp only [flip, ‹i ∈ C›, ↓reduceIte, Bool.not_false]
    Case i ∉ C
      We claim that (fun j ↦ flip (fun _ ↦ false) (C ×ˢ D) (i, j)) = fun _ ↦ false
        By extensionality, it suffices to show that ∀ j,
            flip (fun _ ↦ false) (C ×ˢ D) (i, j) = false
        Let j ∈ J
        Then flip (fun _ ↦ false) (C ×ˢ D) (i, j) = false, as desired
          := by simp only [flip, member_product, ‹i ∉ C›, false_and, ↓reduceIte]
      Then g (fun j ↦ flip (fun _ ↦ false) (C ×ˢ D) (i, j)) = flip (fun _ ↦ false) C i, as desired
        := by rw [this, ‹g (fun _ ↦ false) = false›]; simp only [flip, ‹i ∉ C›, ↓reduceIte]
  Then compose f g (flip (fun _ ↦ false) (C ×ˢ D)) = f (flip (fun _ ↦ false) C), as desired
    := by simp only [compose, this]

section Finite
variable [Fintype I] [Fintype J]

Lemma sensitivityAt_compose
  Let f : (I → Bool) → Bool
  Let g : (J → Bool) → Bool
  Let x : I × J → Bool
  Then sensitivityAt (compose f g) x =
        ∑ i ∈ Finset.univ.filter (fun i ↦
          f (flip (fun k ↦ g (fun a ↦ x (k, a))) {i}) ≠
            f (fun k ↦ g (fun a ↦ x (k, a)))),
          sensitivityAt g (fun a ↦ x (i, a))
Proof
  Define y = fun k ↦ g (fun a ↦ x (k, a))
  Define outerSensitive = fun i : I ↦ f (flip y {i}) ≠ f y
  Define childSensitive = fun p : I × J ↦
    g (flip (fun a ↦ x (p.1, a)) {p.2}) ≠ g (fun a ↦ x (p.1, a))
  By compose_flip_sensitive_iff,
      Finset.univ.filter (fun p : I × J ↦ compose f g (flip x {p}) ≠ compose f g x) =
        Finset.univ.filter (fun p : I × J ↦
          g (flip (fun a ↦ x (p.1, a)) {p.2}) ≠ g (fun a ↦ x (p.1, a)) ∧
          f (flip (fun k ↦ g (fun a ↦ x (k, a))) {p.1}) ≠ f (fun k ↦ g (fun a ↦ x (k, a))))
    := filter_ext (fun p _ ↦ compose_flip_sensitive_iff f g x p.1 p.2)
  By count_sensitive_product,
      (Finset.univ.filter (fun p ↦ childSensitive p ∧ outerSensitive p.1)).card =
        ∑ i ∈ Finset.univ.filter outerSensitive, ((Finset.univ : Finset J).filter (fun j ↦ childSensitive (i, j))).card
    := count_sensitive_product (P := outerSensitive) (Q := childSensitive)
  Because Finset.univ.filter (fun p : I × J ↦ compose f g (flip x {p}) ≠ compose f g x) = Finset.univ.filter (fun p : I
      × J ↦ g (flip (fun a ↦ x (p.1, a)) {p.2}) ≠ g (fun a ↦ x (p.1, a)) ∧ f (flip (fun k ↦ g (fun a ↦ x (k, a))) {p.1})
      ≠ f (fun k ↦ g (fun a ↦ x (k, a)))), sensitivityAt (compose f g) x =
      ∑ i ∈ Finset.univ.filter (fun i ↦
        f (flip (fun k ↦ g (fun a ↦ x (k, a))) {i}) ≠ f (fun k ↦ g (fun a ↦ x (k, a)))),
        sensitivityAt g (fun a ↦ x (i, a)), as desired
    := by
      unfold sensitivityAt
      rw [‹Finset.univ.filter (fun p : I × J ↦ compose f g (flip x {p}) ≠ compose f g x) = Finset.univ.filter (fun p : I × J ↦ g (flip (fun a ↦ x (p.1, a)) {p.2}) ≠ g (fun a ↦ x (p.1, a)) ∧ f (flip (fun k ↦ g (fun a ↦ x (k, a))) {p.1}) ≠ f (fun k ↦ g (fun a ↦ x (k, a))))›]
      unfold outerSensitive childSensitive y at this
      exact this

Lemma sensitivityAt_compose_le
  Let f : (I → Bool) → Bool
  Let g : (J → Bool) → Bool
  Let x : I × J → Bool
  Then sensitivityAt (compose f g) x ≤ sensitivity f ⋅ sensitivity g
Proof
  Define y = fun k ↦ g (fun a ↦ x (k, a))
  By sensitivityAt_compose, sensitivityAt (compose f g) x =
      ∑ i ∈ Finset.univ.filter (fun i ↦ f (flip y {i}) ≠ f y), sensitivityAt g (fun a ↦ x (i, a))
    := sensitivityAt_compose f g x
  By natural_sum_le and sensitivityAt_le_sensitivity,
      (∑ i ∈ Finset.univ.filter (fun i ↦ f (flip y {i}) ≠ f y), sensitivityAt g (fun a ↦ x (i, a))) ≤
        ∑ i ∈ Finset.univ.filter (fun i ↦ f (flip y {i}) ≠ f y), sensitivity g
    := natural_sum_le (fun i _ ↦ sensitivityAt_le_sensitivity g _)
  By sum_constant, (∑ i ∈ Finset.univ.filter (fun i ↦ f (flip y {i}) ≠ f y), sensitivity g) =
      sensitivityAt f y ⋅ sensitivity g
    := sum_constant _ _
  By sensitivityAt_le_sensitivity, sensitivityAt f y ≤ sensitivity f
    := sensitivityAt_le_sensitivity f y
  Hence sensitivityAt f y ⋅ sensitivity g ≤ sensitivity f ⋅ sensitivity g
    := Nat.mul_le_mul_right _ this
  Hence sensitivityAt (compose f g) x ≤ sensitivity f ⋅ sensitivity g, as desired
    := by omega

Lemma sensitivity_compose_le
  Let f : (I → Bool) → Bool
  Let g : (J → Bool) → Bool
  Then sensitivity (compose f g) ≤ sensitivity f ⋅ sensitivity g
Proof
  By sensitivityAt_compose_le, ∀ x, sensitivityAt (compose f g) x ≤ sensitivity f ⋅ sensitivity g
    := sensitivityAt_compose_le f g
  By sensitivity_le, sensitivity (compose f g) ≤ sensitivity f ⋅ sensitivity g, as desired
    := sensitivity_le (f := compose f g) this

Lemma compose_disjoint_sensitive_families
  Let P be a set
  Let Q be a set
  Suppose Fintype P
  Suppose Fintype Q
  Let f : (I → Bool) → Bool
  Let g : (J → Bool) → Bool
  Suppose g (fun _ ↦ false) = false
  Let C : P → Finset I
  Let D : Q → Finset J
  Suppose ∀ p, (C p) is nonempty
  Suppose ∀ q, (D q) is nonempty
  Suppose Pairwise fun p p' ↦ Disjoint (C p) (C p')
  Suppose Pairwise fun q q' ↦ Disjoint (D q) (D q')
  Suppose ∀ p, f (flip (fun _ ↦ false) (C p)) ≠ f (fun _ ↦ false)
  Suppose ∀ q, g (flip (fun _ ↦ false) (D q)) ≠ g (fun _ ↦ false)
  Then Fintype.card P ⋅ Fintype.card Q ≤ blockSensitivityAt (compose f g) (fun _ ↦ false)
Proof
  We have Pairwise fun p p' ↦ Disjoint (C p) (C p'), and call this outerDisjoint
    := by assumption
  We have Pairwise fun q q' ↦ Disjoint (D q) (D q'), and call this innerDisjoint
    := by assumption
  Define blocks = fun p : P × Q ↦ C p.1 ×ˢ D p.2
  We claim that ∀ p, (blocks p) is nonempty
    Let p ∈ P × Q
    We have (C p.1) is nonempty
      := ‹∀ p, (C p).Nonempty› p.1
    We have (D p.2) is nonempty
      := ‹∀ q, (D q).Nonempty› p.2
    By product_nonempty, (blocks p) is nonempty, as desired
      := product_nonempty ‹(C p.1).Nonempty› this
  We have ∀ p, (blocks p) is nonempty, and call this nonemptyBlocks
    := this
  By pairwise_products, outerDisjoint and innerDisjoint,
      Pairwise fun p q ↦ Disjoint (blocks p) (blocks q)
    := pairwise_products outerDisjoint innerDisjoint
  We claim that ∀ p, compose f g (flip (fun _ ↦ false) (blocks p)) ≠ compose f g (fun _ ↦ false)
    Let p ∈ P × Q
    We have g (flip (fun _ ↦ false) (D p.2)) ≠ g (fun _ ↦ false)
      := ‹∀ q, g (flip (fun _ ↦ false) (D q)) ≠ g (fun _ ↦ false)› p.2
    By compose_flip_product_zero and compose_zero,
        compose f g (flip (fun _ ↦ false) (blocks p)) ≠ compose f g (fun _ ↦ false), as desired
      := by
        rw [compose_flip_product_zero (g := g) (D := D p.2) f (C p.1)
          ‹g (fun _ ↦ false) = false› this,
          compose_zero (g := g) f ‹g (fun _ ↦ false) = false›]
        exact ‹∀ p, f (flip (fun _ ↦ false) (C p)) ≠ f (fun _ ↦ false)› p.1
  Because Pairwise fun p q ↦ Disjoint (blocks p) (blocks q), Fintype.card (P × Q) ≤ blockSensitivityAt (compose f g)
      (fun _ ↦ false) using le_blockSensitivityAt_of_family and nonemptyBlocks
    := le_blockSensitivityAt_of_family (f := compose f g) (x := fun _ ↦ false) (blocks := blocks) nonemptyBlocks ‹Pairwise fun p q ↦ Disjoint (blocks p) (blocks q)› this
  By card_product_type, Fintype.card P ⋅ Fintype.card Q ≤ blockSensitivityAt (compose f g) (fun _ ↦ false), as desired
    := by simp only [card_product_type] at this; exact this

Lemma blockSensitivityAt_compose_zero_le
  Let f : (I → Bool) → Bool
  Let g : (J → Bool) → Bool
  Suppose g (fun _ ↦ false) = false
  Then blockSensitivityAt f (fun _ ↦ false) ⋅ blockSensitivityAt g (fun _ ↦ false) ≤
        blockSensitivityAt (compose f g) (fun _ ↦ false)
Proof
  Choose C : Finset (Finset I) such that C.card = blockSensitivityAt f (fun _ ↦ false) ∧
      (∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ C, B is nonempty ∧ f (flip (fun _ ↦ false) B) ≠ f (fun _ ↦ false))
    := exists_blockSensitivityAt_family f (fun _ ↦ false)
  Choose D : Finset (Finset J) such that D.card = blockSensitivityAt g (fun _ ↦ false) ∧
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ D, B is nonempty ∧ g (flip (fun _ ↦ false) B) ≠ g (fun _ ↦ false))
    := exists_blockSensitivityAt_family g (fun _ ↦ false)
  We have C.card = blockSensitivityAt f (fun _ ↦ false) ∧
      (∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ C, B is nonempty ∧ f (flip (fun _ ↦ false) B) ≠ f (fun _ ↦ false)), and call this outer
    := ‹C.card = blockSensitivityAt f (fun _ ↦ false) ∧ _›
  We have D.card = blockSensitivityAt g (fun _ ↦ false) ∧
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ D, B is nonempty ∧ g (flip (fun _ ↦ false) B) ≠ g (fun _ ↦ false)), and call this inner
    := ‹D.card = blockSensitivityAt g (fun _ ↦ false) ∧ _›
  By outer, ∀ p : C, p.val is nonempty
    := fun p ↦ (outer.2.2 p.val p.property).1
  By inner, ∀ q : D, q.val is nonempty
    := fun q ↦ (inner.2.2 q.val q.property).1
  We claim that Pairwise fun p p' : C ↦ Disjoint p.val p'.val
    Let p, p' : C
    Suppose p ≠ p'
    By subtype_values_distinct, p.val ≠ p'.val
      := subtype_values_distinct ‹p ≠ p'›
    By outer, Disjoint p.val p'.val, as desired
      := outer.2.1 p.val p.property p'.val p'.property this
  We have Pairwise fun p p' : C ↦ Disjoint p.val p'.val, and call this outerDisjoint
    := this
  We claim that Pairwise fun q q' : D ↦ Disjoint q.val q'.val
    Let q, q' : D
    Suppose q ≠ q'
    By subtype_values_distinct, q.val ≠ q'.val
      := subtype_values_distinct ‹q ≠ q'›
    By inner, Disjoint q.val q'.val, as desired
      := inner.2.1 q.val q.property q'.val q'.property this
  By outer, ∀ p : C, f (flip (fun _ ↦ false) p.val) ≠ f (fun _ ↦ false)
    := fun p ↦ (outer.2.2 p.val p.property).2
  By inner, ∀ q : D, g (flip (fun _ ↦ false) q.val) ≠ g (fun _ ↦ false)
    := fun q ↦ (inner.2.2 q.val q.property).2
  Because Pairwise fun q q' : D ↦ Disjoint q.val q'.val, Fintype.card C ⋅ Fintype.card D ≤ blockSensitivityAt (compose f
      g) (fun _ ↦ false) using compose_disjoint_sensitive_families and outerDisjoint
    := compose_disjoint_sensitive_families (P := C) (Q := D) (f := f) (g := g)
      (C := Subtype.val) (D := Subtype.val) ‹g (fun _ ↦ false) = false› ‹∀ p : C, p.val.Nonempty› ‹∀ q : D, q.val.Nonempty›
      outerDisjoint ‹Pairwise fun q q' : D ↦ Disjoint q.val q'.val›
      ‹∀ p : C, f (flip (fun _ ↦ false) p.val) ≠ f (fun _ ↦ false)›
      ‹∀ q : D, g (flip (fun _ ↦ false) q.val) ≠ g (fun _ ↦ false)›
  By outer and inner, blockSensitivityAt f (fun _ ↦ false) ⋅ blockSensitivityAt g (fun _ ↦ false) ≤
      blockSensitivityAt (compose f g) (fun _ ↦ false), as desired
    := by simp only [card_subtype, outer.1, inner.1] at this; exact this

end Finite
end Paper320

end

end OAI
