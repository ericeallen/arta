-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader

import Corpus.OpenAIMath.F132Support.Model
import ArtaReader.Almanac.FiniteSums
import ArtaReader.Almanac.IntegerArithmetic

open scoped Arta.Almanac.Functions

namespace OAI

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets

variable {I J K : Type*}

Lemma flip_empty
  Let x : I → Bool
  Then flip x ∅ = x
Proof
  By extensionality, it suffices to show that
      ∀ i, flip x ∅ i = x i
  Let i ∈ I
  Then flip x ∅ i = x i, as desired
    := by simp only [flip, member_empty, ↓reduceIte]

Lemma flip_singleton_self
  Let x : I → Bool
  Let i ∈ I
  Then flip x {i} i = Bool.not (x i)
Proof
  By the definition of flip, flip x {i} i = Bool.not (x i), as desired
    := by simp only [flip, member_singleton, ↓reduceIte]

Lemma flip_singleton_other
  Let x : I → Bool
  Let i, j ∈ I
  Suppose j ≠ i
  Then flip x {i} j = x j
Proof
  By the definition of flip, flip x {i} j = x j, as desired
    := by simp only [flip, member_singleton, ‹j ≠ i›, ↓reduceIte]

Lemma flip_flip
  Let x : I → Bool
  Let B : Finset I
  Then flip (flip x B) B = x
Proof
  By extensionality, it suffices to show that
      ∀ i, flip (flip x B) B i = x i
  Let i ∈ I
  We consider the cases i ∈ B and i ∉ B
  Case i ∈ B
    Then flip (flip x B) B i = x i, as desired
      := by simp only [flip, ‹i ∈ B›, ↓reduceIte, Bool.not_not]
  Case i ∉ B
    Then flip (flip x B) B i = x i, as desired
      := by simp only [flip, ‹i ∉ B›, ↓reduceIte]

Lemma flip_insert
  Let x : I → Bool
  Let i ∈ I
  Let B : Finset I
  Suppose i ∉ B
  Then flip x (insert i B) = flip (flip x B) {i}
Proof
  By extensionality, it suffices to show that
      ∀ j, flip x (insert i B) j = flip (flip x B) {i} j
  Let j ∈ I
  We consider the cases j = i and j ≠ i
  Case j = i
    Then flip x (insert i B) j = flip (flip x B) {i} j, as desired
      := by simp only [flip, member_insert, member_singleton, ‹j = i›, ‹i ∉ B›, true_or, ↓reduceIte]
  Case j ≠ i
    Then flip x (insert i B) j = flip (flip x B) {i} j, as desired
      := by simp only [flip, member_insert, member_singleton, ‹j ≠ i›, false_or, ↓reduceIte]

Lemma flip_prod_same
  Let x : J × I → Bool
  Let j ∈ J
  Let i ∈ I
  Then (fun a ↦ flip x {(j, i)} (j, a)) = flip (fun a ↦ x (j, a)) {i}
Proof
  By extensionality, it suffices to show that
      ∀ a, flip x {(j, i)} (j, a) = flip (fun c ↦ x (j, c)) {i} a
  Let a ∈ I
  Then flip x {(j, i)} (j, a) = flip (fun a ↦ x (j, a)) {i} a, as desired
    := by simp only [flip, member_singleton, Prod.mk.injEq, true_and]

Lemma flip_prod_other
  Let x : J × I → Bool
  Let j, k ∈ J
  Let i ∈ I
  Suppose k ≠ j
  Then (fun a ↦ flip x {(j, i)} (k, a)) = fun a ↦ x (k, a)
Proof
  By extensionality, it suffices to show that
      ∀ a, flip x {(j, i)} (k, a) = x (k, a)
  Let a ∈ I
  Then flip x {(j, i)} (k, a) = x (k, a), as desired
    := by simp only [flip, member_singleton, Prod.mk.injEq, ‹k ≠ j›, false_and, ↓reduceIte]

Lemma flip_false
  Let B : Finset I
  Let i ∈ I
  Then flip (fun _ ↦ false) B i = decide (i ∈ B)
Proof
  We consider the cases i ∈ B and i ∉ B
  Case i ∈ B
    Then flip (fun _ ↦ false) B i = decide (i ∈ B), as desired
      := by simp only [flip, ‹i ∈ B›, ↓reduceIte, decide_true, Bool.not_false]
  Case i ∉ B
    Then flip (fun _ ↦ false) B i = decide (i ∈ B), as desired
      := by simp only [flip, ‹i ∉ B›, ↓reduceIte, decide_false]

attribute [local phrase "α is a finite type"] Fintype

section Finite

Throughout, suppose I is a finite type

Lemma flip_differences
  Let x, y : I → Bool
  Then flip x (Finset.univ.filter fun i ↦ x i ≠ y i) = y
Proof
  By extensionality, it suffices to show that
      ∀ i, flip x (Finset.univ.filter fun j ↦ x j ≠ y j) i = y i
  Let i ∈ I
  We consider the cases of x i
  Case false
    We consider the cases of y i
    Case false
      Then flip x (Finset.univ.filter fun j ↦ x j ≠ y j) i = y i, as desired
        := by simp only [flip, member_filter, member_univ, true_and, *]; decide
    Case true
      Then flip x (Finset.univ.filter fun j ↦ x j ≠ y j) i = y i, as desired
        := by simp only [flip, member_filter, member_univ, true_and, *]; decide
  Case true
    We consider the cases of y i
    Case false
      Then flip x (Finset.univ.filter fun j ↦ x j ≠ y j) i = y i, as desired
        := by simp only [flip, member_filter, member_univ, true_and, *]; decide
    Case true
      Then flip x (Finset.univ.filter fun j ↦ x j ≠ y j) i = y i, as desired
        := by simp only [flip, member_filter, member_univ, true_and, *]; decide

Lemma sensitivityAt_le_card
  Let f : (I → Bool) → Bool
  Let x : I → Bool
  Then sensitivityAt f x ≤ Fintype.card I
Proof
  By card_filter_le, sensitivityAt f x ≤ Fintype.card I, as desired
    := card_filter_le (s := Finset.univ) (p := _)

Lemma sensitivityAt_le_sensitivity
  Let f : (I → Bool) → Bool
  Let x : I → Bool
  Then sensitivityAt f x ≤ sensitivity f
Proof
  We have x ∈ Finset.univ
    := member_univ x
  Then sensitivityAt f x ≤ sensitivity f, as desired
    := le_sup (f := _) this

Lemma sensitivity_le
  Let f : (I → Bool) → Bool
  Let n ∈ ℕ
  Suppose ∀ x, sensitivityAt f x ≤ n
  Then sensitivity f ≤ n
Proof
  Because ∀ x, sensitivityAt f x ≤ n, sensitivity f ≤ n, as desired
    := sup_le (fun x _ ↦ ‹∀ x, sensitivityAt f x ≤ n› x)

Lemma sensitivityAt_eq_zero_iff
  Let f : (I → Bool) → Bool
  Let x : I → Bool
  Then sensitivityAt f x = 0 ↔ ∀ i, f (flip x {i}) = f x
Proof
  By the definition of sensitivityAt, sensitivityAt f x = 0 ↔ ∀ i, f (flip x {i}) = f x, as desired
    := by simp only [sensitivityAt, card_zero_iff, filter_empty_iff, member_univ, true_implies, not_not]

Lemma sensitivityAt_pos
  Let f : (I → Bool) → Bool
  Let x : I → Bool
  Let i ∈ I
  Suppose f (flip x {i}) ≠ f x
  Then 0 < sensitivityAt f x
Proof
  We have i ∈ (Finset.univ : Finset I) ∧ f (flip x {i}) ≠ f x
    := ⟨member_univ i, ‹f (flip x {i}) ≠ f x›⟩
  We have i ∈ Finset.univ.filter (fun i ↦ f (flip x {i}) ≠ f x)
    := (member_filter (S := Finset.univ) (p := _) (x := i)).mpr this
  Hence 0 < sensitivityAt f x, as desired
    := (card_positive _).mpr ⟨i, this⟩

Lemma exists_sensitivityAt_eq
  Let f : (I → Bool) → Bool
  Then ∃ x, sensitivityAt f x = sensitivity f
Proof
  We have (Finset.univ : Finset (I → Bool)) is nonempty
    := univ_nonempty (X := I → Bool)
  Choose x : I → Bool such that x ∈ Finset.univ ∧ sensitivity f = sensitivityAt f x
    := exists_maximum (f := sensitivityAt f) this
  Then sensitivityAt f x = sensitivity f, as desired
    := (‹x ∈ Finset.univ ∧ sensitivity f = sensitivityAt f x›).2.symm

Lemma blockSensitivityAt_le_blockSensitivity
  Let f : (I → Bool) → Bool
  Let x : I → Bool
  Then blockSensitivityAt f x ≤ blockSensitivity f
Proof
  We have x ∈ Finset.univ
    := member_univ x
  Then blockSensitivityAt f x ≤ blockSensitivity f, as desired
    := le_sup (f := _) this

Lemma blockSensitivity_le
  Let f : (I → Bool) → Bool
  Let n ∈ ℕ
  Suppose ∀ x, blockSensitivityAt f x ≤ n
  Then blockSensitivity f ≤ n
Proof
  Because ∀ x, blockSensitivityAt f x ≤ n, blockSensitivity f ≤ n, as desired
    := sup_le (fun x _ ↦ ‹∀ x, blockSensitivityAt f x ≤ n› x)

Lemma le_blockSensitivityAt
  Let f : (I → Bool) → Bool
  Let x : I → Bool
  Let blocks : Finset (Finset I)
  Suppose ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B
  Suppose ∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x
  Then blocks.card ≤ blockSensitivityAt f x
Proof
  Define score = fun blocks : Finset (Finset I) ↦ if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧ (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x) then blocks.card else 0
  We have (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x)
    := ⟨‹∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B›,
      ‹∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x›⟩
  We have blocks ∈ Finset.univ
    := member_univ blocks
  We have score blocks ≤ Finset.univ.sup score
    := le_sup (f := score) this
  By the definitions of score and blockSensitivityAt, blocks.card ≤ blockSensitivityAt f x, as desired
    := by
      rw [blockSensitivityAt]
      rw [score_def] at this
      simp only [ite_eq_left (‹(∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x)›)] at this
      exact this

Lemma blockSensitivityAt_le
  Let f : (I → Bool) → Bool
  Let x : I → Bool
  Let n ∈ ℕ
  Suppose ∀ blocks : Finset (Finset I),
        (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) →
        (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x) → blocks.card ≤ n
  Then blockSensitivityAt f x ≤ n
Proof
  By guarded_sup_le, blockSensitivityAt f x ≤ n, as desired
    := guarded_sup_le (fun blocks _ valid ↦
      ‹∀ blocks : Finset (Finset I),
        (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) →
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x) → blocks.card ≤ n› blocks valid.1 valid.2)

Lemma exists_blockSensitivityAt_family
  Let f : (I → Bool) → Bool
  Let x : I → Bool
  Then ∃ blocks : Finset (Finset I), blocks.card = blockSensitivityAt f x ∧
        (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x)
Proof
  Define score = fun blocks : Finset (Finset I) ↦ if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧ (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x) then blocks.card else 0
  We have (Finset.univ : Finset (Finset (Finset I))) is nonempty
    := univ_nonempty (X := Finset (Finset I))
  Choose blocks : Finset (Finset I) such that blocks ∈ Finset.univ ∧
      blockSensitivityAt f x = score blocks
    := exists_maximum (f := score) this
  We have blockSensitivityAt f x = score blocks, and call this maximum
    := (‹blocks ∈ Finset.univ ∧ blockSensitivityAt f x = score blocks›).2
  We consider the cases (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x)
      and ¬ ((∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x))
  Case (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x)
    By maximum, blocks.card = blockSensitivityAt f x
      := by
        simp only [score, ite_eq_left ‹(∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x)›] at maximum
        exact maximum.symm
    Then blocks.card = blockSensitivityAt f x ∧
        (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x), as desired
      := ⟨this, ‹(∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
          (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)›⟩
  Case ¬ ((∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x))
    By maximum, blockSensitivityAt f x = 0
      := by
        simp only [score, ite_eq_right ‹¬ ((∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x))›] at maximum
        exact maximum
    Take (∅)
    Then (∅ : Finset (Finset I)).card = blockSensitivityAt f x ∧
        (∀ A ∈ (∅ : Finset (Finset I)), ∀ B ∈ (∅ : Finset (Finset I)), A ≠ B → Disjoint A B) ∧
        (∀ B ∈ (∅ : Finset (Finset I)), B is nonempty ∧ f (flip x B) ≠ f x), as desired
      := by simp only [card_empty, this, member_empty, false_implies, implies_true, and_self]

Lemma le_blockSensitivityAt_of_family
  Suppose K is a finite type
  Let f : (I → Bool) → Bool
  Let x : I → Bool
  Let blocks : K → Finset I
  Suppose ∀ k, (blocks k) is nonempty
  Suppose Pairwise fun k l ↦ Disjoint (blocks k) (blocks l)
  Suppose ∀ k, f (flip x (blocks k)) ≠ f x
  Then Fintype.card K ≤ blockSensitivityAt f x
Proof
  Recall Pairwise fun k l ↦ Disjoint (blocks k) (blocks l), and call this pairwise
    := ‹Pairwise fun k l ↦ Disjoint (blocks k) (blocks l)›
  We claim that blocks is injective
    Let k, l ∈ K
    Suppose blocks k = blocks l
    Suppose for a contradiction that k ≠ l
    Choose i ∈ I such that i ∈ blocks k
      := ‹∀ k, (blocks k).Nonempty› k
    By pairwise, Disjoint (blocks k) (blocks l)
      := pairwise ‹k ≠ l›
    Hence i ∉ blocks l
      := ((Arta.Almanac.FiniteSums.disjoint_iff _ _).mp this) i ‹i ∈ blocks k›
    But i ∈ blocks l, a contradiction
      := by rw [← ‹blocks k = blocks l›]; exact ‹i ∈ blocks k›
  We claim that ∀ A ∈ Finset.univ.image blocks, ∀ B ∈ Finset.univ.image blocks,
      A ≠ B → Disjoint A B
    Let A ∈ Finset.univ.image blocks
    Let B ∈ Finset.univ.image blocks
    Suppose A ≠ B
    Choose k ∈ K such that k ∈ Finset.univ ∧ blocks k = A
      := (member_image (s := (Finset.univ : Finset K)) (f := blocks) (y := A)).mp ‹A ∈ (Finset.univ : Finset K).image blocks›
    Choose l ∈ K such that l ∈ Finset.univ ∧ blocks l = B
      := (member_image (s := (Finset.univ : Finset K)) (f := blocks) (y := B)).mp ‹B ∈ (Finset.univ : Finset K).image blocks›
    We claim that k ≠ l
      Suppose k = l
      Then A = B, a contradiction
        := by rw [← (‹k ∈ Finset.univ ∧ blocks k = A›).2, ← (‹l ∈ Finset.univ ∧ blocks l = B›).2, ‹k = l›]
    By pairwise, Disjoint A B, as desired
      := by rw [← (‹k ∈ Finset.univ ∧ blocks k = A›).2, ← (‹l ∈ Finset.univ ∧ blocks l = B›).2]; exact
        pairwise this
  We claim that ∀ B ∈ Finset.univ.image blocks, B is nonempty ∧ f (flip x B) ≠ f x
    Let B ∈ Finset.univ.image blocks
    By member_image, ∃ k : K, k ∈ Finset.univ ∧ blocks k = B
      := (member_image (s := (Finset.univ : Finset K)) (f := blocks) (y := B)).mp
        ‹B ∈ (Finset.univ : Finset K).image blocks›
    Because ∃ k : K, k ∈ Finset.univ ∧ blocks k = B, B is nonempty ∧ f (flip x B) ≠ f x, as desired
      := by
        rw [← (‹∃ k : K, k ∈ Finset.univ ∧ blocks k = B›).choose_spec.2]
        exact ⟨‹∀ k, (blocks k).Nonempty› (‹∃ k : K, k ∈ Finset.univ ∧ blocks k = B›).choose,
          ‹∀ k, f (flip x (blocks k)) ≠ f x› (‹∃ k : K, k ∈ Finset.univ ∧ blocks k = B›).choose⟩
  By le_blockSensitivityAt, (Finset.univ.image blocks).card ≤ blockSensitivityAt f x
    := le_blockSensitivityAt (f := f) (x := x) (‹∀ A ∈ Finset.univ.image blocks, ∀ B ∈ Finset.univ.image blocks,
      A ≠ B → Disjoint A B›) this
  Because blocks is injective, Fintype.card K ≤ blockSensitivityAt f x, as desired
    := by simp only [card_image_injective (s := (Finset.univ : Finset K)) (‹Function.Injective blocks›)] at this; exact this

Lemma eq_of_singleton_invariant
  Let f : (I → Bool) → Bool
  Suppose ∀ x i, f (flip x {i}) = f x
  Let x, y : I → Bool
  Then f x = f y
Proof
  We have f (flip x ∅) = f x
    := by rw [flip_empty]
  We claim that ∀ i B, i ∉ B → f (flip x B) = f x → f (flip x (insert i B)) = f x
    Let i ∈ I
    Let B : Finset I
    Suppose i ∉ B
    Suppose f (flip x B) = f x
    By flip_insert, f (flip x (insert i B)) = f x, as desired
      := by rw [flip_insert (x := x) (i := i) (B := B) ‹i ∉ B›,
        ‹∀ x i, f (flip x {i}) = f x›, ‹f (flip x B) = f x›]
  By finite_set_induction, ∀ B : Finset I, f (flip x B) = f x
    := finite_set_induction ‹f (flip x ∅) = f x› this
  Hence f x = f y, as desired
    := by rw [← flip_differences x y, this]

Lemma sensitivity_pos_of_nonconstant
  Let f : (I → Bool) → Bool
  Suppose ∃ x y, f x ≠ f y
  Then 0 < sensitivity f
Proof
  Suppose not
  We claim that ∀ x i, f (flip x {i}) = f x
    Let x : I → Bool
    Let i ∈ I
    We have sensitivityAt f x ≤ sensitivity f
      := sensitivityAt_le_sensitivity f x
    Hence sensitivityAt f x = 0
      := by omega
    By sensitivityAt_eq_zero_iff, f (flip x {i}) = f x, as desired
      := (sensitivityAt_eq_zero_iff f x).mp this i
  Choose x : I → Bool such that ∃ y, f x ≠ f y
    := ‹∃ x y, f x ≠ f y›
  Choose y : I → Bool such that f x ≠ f y
    := ‹∃ y, f x ≠ f y›
  By eq_of_singleton_invariant, f x = f y, a contradiction
    := eq_of_singleton_invariant (f := f) ‹∀ x i, f (flip x {i}) = f x› x y

end Finite
end Paper320

end

end OAI
