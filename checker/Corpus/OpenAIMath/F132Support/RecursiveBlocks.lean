-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.RecursiveDefinitions

import ArtaReader

namespace OAI


attribute [local phrase "X is a set"] Arta.Almanac.Sets.IsSet

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums

def rowLift {k r : ℕ} {I : Type} (i : Fin k) (B : Finset I) :
    Finset ((Fin k × Fin r) × I) :=
  (Finset.univ.product B).map
    ⟨fun p : Fin r × I ↦ ((i, p.1), p.2), by
      intro p q hpq
      exact Prod.ext (congrArg (fun z ↦ z.1.2) hpq) (congrArg (fun z : (Fin k × Fin r) × I ↦ z.2) hpq)⟩

Lemma mem_rowLift
  Let k, r ∈ ℕ.
  Let I be a set.
  Let i : Fin k.
  Let B : Finset I.
  Let p : (Fin k × Fin r) × I.
  Then p ∈ rowLift (r := r) i B ↔ p.1.1 = i ∧ p.2 ∈ B.
Proof
  First suppose p ∈ rowLift (r := r) i B
    By member_map, ∃ z : Fin r × I, z ∈ Finset.univ.product B ∧ ((i, z.1), z.2) = p, and call this
        preimage
      := (member_map _ _ _).mp this
    By preimage, p.1.1 = i
      := (congrArg (fun y : (Fin k × Fin r) × I ↦ y.1.1) preimage.choose_spec.2).symm
    By preimage and member_product, p.2 ∈ B
      := by rw [← preimage.choose_spec.2]; exact ((member_product _ _ preimage.choose).mp preimage.choose_spec.1).2
    Then p.1.1 = i ∧ p.2 ∈ B, as desired
      := ⟨‹p.1.1 = i›, this⟩
  Conversely, suppose p.1.1 = i ∧ p.2 ∈ B
    We have ((i, p.1.2), p.2) = p
      := by rw [← this.1]
    We have p.1.2 ∈ (Finset.univ : Finset (Fin r)) ∧ p.2 ∈ B
      := ⟨member_univ _, ‹p.1.1 = i ∧ p.2 ∈ B›.2⟩
    By member_product, (p.1.2, p.2) ∈ Finset.univ.product B
      := (member_product _ _ _).mpr this
    By member_map, p ∈ rowLift (r := r) i B, as desired
      := (member_map _ _ _).mpr ⟨(p.1.2, p.2), this, ‹((i, p.1.2), p.2) = p›⟩

Lemma rowLift_card
  Let k, r ∈ ℕ.
  Let I be a set.
  Let i : Fin k.
  Let B : Finset I.
  Then (rowLift (r := r) i B).card = r ⋅ B.card.
Proof
  By card_map, Arta.Almanac.FiniteSets.card_product and card_univ_fin,
      (rowLift (r := r) i B).card = r ⋅ B.card, as desired
    := by rw [rowLift, card_map, Arta.Almanac.FiniteSets.card_product, card_univ_fin]

Lemma rowLift_nonempty
  Let k, r ∈ ℕ.
  Let I be a set.
  Let i : Fin k.
  Let B : Finset I.
  Suppose 0 < r.
  Suppose B is nonempty.
  Then (rowLift (r := r) i B) is nonempty.
Proof
  Choose a such that a ∈ B
    := ‹B.Nonempty›
  By mem_rowLift, ∃ c : Fin r, ((i, c), a) ∈ rowLift (r := r) i B
    := ⟨⟨0, ‹0 < r›⟩, (mem_rowLift _ _ _).mpr ⟨rfl, ‹a ∈ B›⟩⟩
  Because ∃ c : Fin r, ((i, c), a) ∈ rowLift (r := r) i B, (rowLift (r := r) i B) is nonempty, as
      desired
    := ⟨_, ‹∃ c : Fin r, ((i, c), a) ∈ rowLift (r := r) i B›.choose_spec⟩

Lemma rowLift_disjoint_of_ne
  Let k, r ∈ ℕ.
  Let I be a set.
  Let i, j : Fin k.
  Let B, C : Finset I.
  Suppose i ≠ j.
  Then Disjoint (rowLift (r := r) i B) (rowLift j C).
Proof
  It suffices to show that
      ∀ p ∈ rowLift (r := r) i B, p ∉ rowLift j C
    := (disjoint_iff _ _).mpr
  Let p ∈ rowLift (r := r) i B
  Suppose p ∈ rowLift j C
  By mem_rowLift, p.1.1 = i
    := ((mem_rowLift _ _ _).mp ‹p ∈ rowLift (r := r) i B›).1
  By mem_rowLift, p.1.1 = j
    := ((mem_rowLift _ _ _).mp ‹p ∈ rowLift (r := r) j C›).1
  Then i = j, a contradiction
    := ‹p.1.1 = i›.symm.trans this

Lemma rowLift_disjoint
  Let k, r ∈ ℕ.
  Let I be a set.
  Let i, j : Fin k.
  Let B, C : Finset I.
  Suppose Disjoint B C.
  Then Disjoint (rowLift (r := r) i B) (rowLift j C).
Proof
  It suffices to show that
      ∀ p ∈ rowLift (r := r) i B, p ∉ rowLift j C
    := (disjoint_iff _ _).mpr
  Let p ∈ rowLift (r := r) i B
  Suppose p ∈ rowLift j C
  By mem_rowLift, p.2 ∈ B
    := ((mem_rowLift _ _ _).mp ‹p ∈ rowLift (r := r) i B›).2
  By mem_rowLift, p.2 ∈ C
    := ((mem_rowLift _ _ _).mp ‹p ∈ rowLift (r := r) j C›).2
  Then p.2 ∉ C, a contradiction
    := (disjoint_iff _ _).mp ‹Disjoint B C› p.2 ‹p.2 ∈ B›

Lemma rowLift_family_disjoint
  Let k, r ∈ ℕ.
  Let I be a set.
  Let K be a set.
  Let blocks : K → Finset I.
  Suppose Pairwise fun a b ↦ Disjoint (blocks a) (blocks b).
  Then Pairwise fun a b : Fin k × K ↦
        Disjoint (rowLift (r := r) a.1 (blocks a.2)) (rowLift b.1 (blocks b.2)).
Proof
  Recall Pairwise fun a b ↦ Disjoint (blocks a) (blocks b)
    := ‹Pairwise fun a b ↦ Disjoint (blocks a) (blocks b)›
  Let a, b ∈ Fin k × K
  Suppose a ≠ b
  We consider the cases of a.1 = b.1
  Case a.1 = b.1
    We claim that a.2 ≠ b.2
      Suppose a.2 = b.2
      Then a = b, a contradiction
        := Prod.ext ‹a.1 = b.1› ‹a.2 = b.2›
    Because Pairwise fun a b ↦ Disjoint (blocks a) (blocks b), Disjoint (blocks a.2) (blocks b.2)
      := ‹Pairwise fun a b ↦ Disjoint (blocks a) (blocks b)› this
    By rowLift_disjoint, Disjoint (rowLift (r := r) a.1 (blocks a.2))
        (rowLift b.1 (blocks b.2)), as desired
      := rowLift_disjoint (r := r) (i := a.1) (j := b.1) (B := blocks a.2) (C := blocks b.2) this
  Case a.1 ≠ b.1
    By rowLift_disjoint_of_ne,
        Disjoint (rowLift (r := r) a.1 (blocks a.2)) (rowLift b.1 (blocks b.2)), as desired
      := rowLift_disjoint_of_ne (r := r) (i := a.1) (j := b.1) (B := blocks a.2) (C := blocks b.2) this

Lemma recursiveChild_rowLift_same
  Let k, r ∈ ℕ.
  Let I be a set.
  Let i : Fin k.
  Let B : Finset I.
  Let c : Fin r.
  Then recursiveChild (flip (fun _ ↦ false) (rowLift (r := r) i B)) i c =
        flip (fun _ ↦ false) B.
Proof
  By extensionality, it suffices to show that ∀ a,
      recursiveChild (flip (fun _ ↦ false) (rowLift (r := r) i B)) i c a =
        flip (fun _ ↦ false) B a
  Let a ∈ I
  By mem_rowLift,
      recursiveChild (flip (fun _ ↦ false) (rowLift (r := r) i B)) i c a =
        flip (fun _ ↦ false) B a, as desired
    := by simp only [recursiveChild, flip, mem_rowLift, true_and]

Lemma recursiveChild_rowLift_other
  Let k, r ∈ ℕ.
  Let I be a set.
  Let i, j : Fin k.
  Let B : Finset I.
  Let c : Fin r.
  Suppose j ≠ i.
  Then recursiveChild (flip (fun _ ↦ false) (rowLift (r := r) i B)) j c =
        fun _ ↦ false.
Proof
  By extensionality, it suffices to show that ∀ a,
      recursiveChild (flip (fun _ ↦ false) (rowLift (r := r) i B)) j c a = false
  Let a ∈ I
  By mem_rowLift,
      recursiveChild (flip (fun _ ↦ false) (rowLift (r := r) i B)) j c a = false, as desired
    := by simp only [recursiveChild, flip, mem_rowLift, ‹j ≠ i›, false_and, ↓reduceIte]

Lemma recursiveFamily_rowLift
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose ∀ q, F q (fun _ ↦ false) = false.
  Let B : Finset I.
  Suppose ∀ q, F q (flip (fun _ ↦ false) B) = true.
  Let i : Fin k.
  Let q : Fin H.
  Then recursiveFamily T label F q (flip (fun _ ↦ false) (rowLift i B)) = true.
Proof
  We claim that ∀ c : Fin r, F (Fin.last H)
      (recursiveChild (flip (fun _ ↦ false) (rowLift i B)) i c) = true
    Let c ∈ Fin r
    By recursiveChild_rowLift_same, F (Fin.last H)
        (recursiveChild (flip (fun _ ↦ false) (rowLift i B)) i c) = true, as desired
      := by rw [recursiveChild_rowLift_same]; exact ‹∀ q, F q (flip (fun _ ↦ false) B) = true› _
  We claim that ∀ j, T.Adj i j → F (gateIndex q)
      (recursiveChild (flip (fun _ ↦ false) (rowLift i B)) j (label i j)) = false
    Let j ∈ Fin k
    Suppose T.Adj i j
    By Tournament.ne_of_adj, j ≠ i
      := (T.ne_of_adj ‹T.Adj i j›).symm
    By recursiveChild_rowLift_other, F (gateIndex q)
        (recursiveChild (flip (fun _ ↦ false) (rowLift i B)) j (label i j)) = false, as desired
      := by rw [recursiveChild_rowLift_other (i := i) (j := j) (B := B) (c := label i j) this]; exact ‹∀ q, F q (fun _ ↦ false) = false› _
  By rowClause_eq_true_iff,
      rowClause T label F q (flip (fun _ ↦ false) (rowLift i B)) i = true
    := (rowClause_eq_true_iff _ _ _ _ _ _).mpr ⟨‹∀ c : Fin r, F (Fin.last H)
      (recursiveChild (flip (fun _ ↦ false) (rowLift i B)) i c) = true›, this⟩
  By recursiveFamily_eq_true_iff,
      recursiveFamily T label F q (flip (fun _ ↦ false) (rowLift i B)) = true, as desired
    := (recursiveFamily_eq_true_iff _ _ _ _ _).mpr ⟨i, this⟩

end Paper320

end

end OAI
