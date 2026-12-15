-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader.Almanac.FiniteSets
import Corpus.OpenAIMath.F132Support.RecursiveFlips

import ArtaReader

namespace OAI

open Arta.Almanac.Sets

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets

def childLift {J I : Type} (j : J) (A : Finset I) : Finset (J × I) :=
  A.map ⟨fun a ↦ (j, a), fun _ _ H ↦ congrArg (fun p : J × I ↦ p.2) H⟩

Lemma mem_childLift
  Let J be a set.
  Let I be a set.
  Let j ∈ J.
  Let A : Finset I.
  Let p : J × I.
  Then p ∈ childLift j A ↔ p.1 = j ∧ p.2 ∈ A.
Proof
  First suppose p ∈ childLift j A
    By member_map, ∃ a, a ∈ A ∧ (j, a) = p, and call this preimage
      := (member_map _ _ _).mp this
    By preimage, p.1 = j
      := (congrArg Prod.fst preimage.choose_spec.2).symm
    By preimage, p.2 ∈ A
      := by rw [← preimage.choose_spec.2]; exact preimage.choose_spec.1
    Then p.1 = j ∧ p.2 ∈ A, as desired
      := ⟨‹p.1 = j›, this⟩
  Conversely, suppose p.1 = j ∧ p.2 ∈ A
    We have (j, p.2) = p
      := Prod.ext this.1.symm rfl
    By member_map, p ∈ childLift j A, as desired
      := (member_map _ _ _).mpr ⟨p.2, ‹p.1 = j ∧ p.2 ∈ A›.2, this⟩

Lemma childLift_card
  Let J be a set.
  Let I be a set.
  Let j ∈ J.
  Let A : Finset I.
  Then (childLift j A).card = A.card.
Proof
  By card_map, (childLift j A).card = A.card, as desired
    := card_map _ _

def childChanges {k r H : ℕ} {I : Type} [Fintype I]
    (F : Fin H → (I → Bool) → Bool) (q : Fin H)
    (x : ((Fin k × Fin r) × I) → Bool) (j : Fin k) (c : Fin r) :
    Finset ((Fin k × Fin r) × I) :=
  childLift (j, c) (Finset.univ.filter fun a ↦
    F q (flip (recursiveChild x j c) {a}) ≠ F q (recursiveChild x j c))

def childJointChanges {k r H : ℕ} {I : Type} [Fintype I]
    (F : Fin H → (I → Bool) → Bool) (q q' : Fin H)
    (x : ((Fin k × Fin r) × I) → Bool) (j : Fin k) (c : Fin r) :
    Finset ((Fin k × Fin r) × I) :=
  childLift (j, c) (Finset.univ.filter fun a ↦
    F q (flip (recursiveChild x j c) {a}) ≠ F q (recursiveChild x j c) ∧
    F q' (flip (recursiveChild x j c) {a}) ≠ F q' (recursiveChild x j c))

Lemma member_childChanges
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let F : Fin H → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let j : Fin k.
  Let c : Fin r.
  Let p : (Fin k × Fin r) × I.
  Then p ∈ childChanges F q x j c ↔ p.1 = (j, c) ∧
      F q (flip (recursiveChild x j c) {p.2}) ≠ F q (recursiveChild x j c).
Proof
  By the definition of childChanges and mem_childLift, p ∈ childChanges F q x j c ↔ p.1 = (j, c) ∧ F
      q (flip (recursiveChild x j c) {p.2}) ≠ F q (recursiveChild x j c), as desired
    := by simp only [childChanges, mem_childLift, member_filter, member_univ, true_and]

Lemma member_childJointChanges
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let F : Fin H → (I → Bool) → Bool.
  Let q, q' : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let j : Fin k.
  Let c : Fin r.
  Let p : (Fin k × Fin r) × I.
  Then p ∈ childJointChanges F q q' x j c ↔ p.1 = (j, c) ∧
      F q (flip (recursiveChild x j c) {p.2}) ≠ F q (recursiveChild x j c) ∧
      F q' (flip (recursiveChild x j c) {p.2}) ≠ F q' (recursiveChild x j c).
Proof
  By the definition of childJointChanges and mem_childLift,
      p ∈ childJointChanges F q q' x j c ↔ p.1 = (j, c) ∧
        F q (flip (recursiveChild x j c) {p.2}) ≠ F q (recursiveChild x j c) ∧
        F q' (flip (recursiveChild x j c) {p.2}) ≠ F q' (recursiveChild x j c), as desired
    := by simp only [childJointChanges, mem_childLift, member_filter, member_univ, true_and]

Lemma childChanges_card
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let F : Fin H → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let j : Fin k.
  Let c : Fin r.
  Then (childChanges F q x j c).card = sensitivityAt (F q) (recursiveChild x j c).
Proof
  By childLift_card,
      (childChanges F q x j c).card = sensitivityAt (F q) (recursiveChild x j c), as desired
    := childLift_card _ _

Lemma childJointChanges_card
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let F : Fin H → (I → Bool) → Bool.
  Let q, q' : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let j : Fin k.
  Let c : Fin r.
  Then (childJointChanges F q q' x j c).card =
        jointSensitivityAt (F q) (F q') (recursiveChild x j c).
Proof
  By childLift_card, (childJointChanges F q q' x j c).card =
      jointSensitivityAt (F q) (F q') (recursiveChild x j c), as desired
    := childLift_card _ _

export Arta.Almanac.FiniteSets (card_biUnion_le_mul)

Lemma rowClause_joint_flip_change
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q, q' : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i, j : Fin k.
  Let c : Fin r.
  Let a ∈ I.
  Suppose rowClause T label F q (flip x {((j, c), a)}) i ≠ rowClause T label F q x i.
  Suppose rowClause T label F q' (flip x {((j, c), a)}) i ≠ rowClause T label F q' x i.
  Then (j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
        F (Fin.last H) (recursiveChild x j c)) ∨
      (T.Adj i j ∧ c = label i j ∧
        F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠
          F (gateIndex q) (recursiveChild x j c) ∧
        F (gateIndex q') (flip (recursiveChild x j c) {a}) ≠
          F (gateIndex q') (recursiveChild x j c)).
Proof
  By rowClause_flip_change, (j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
      F (Fin.last H) (recursiveChild x j c)) ∨
      (T.Adj i j ∧ c = label i j ∧
        F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠
          F (gateIndex q) (recursiveChild x j c))
    := rowClause_flip_change (T := T) (label := label) (F := F) (q := q) (x := x) (i := i) (j := j) (c := c) (a := a)
      ‹rowClause T label F q (flip x {((j, c), a)}) i ≠ rowClause T label F q x i›
  We consider the cases (j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
      F (Fin.last H) (recursiveChild x j c)) and
      (T.Adj i j ∧ c = label i j ∧
        F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠
          F (gateIndex q) (recursiveChild x j c))
    := this
  Case j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠ F (Fin.last H) (recursiveChild x j
      c)
    Because j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠ F (Fin.last H)
        (recursiveChild x j c), the desired result holds
      := Or.inl ‹j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠ F (Fin.last H) (recursiveChild x j c)›
  Case T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠ F (gateIndex
      q) (recursiveChild x j c)
    Because T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠ F
        (gateIndex q) (recursiveChild x j c), j ≠ i using Tournament.ne_of_adj
      := (T.ne_of_adj ‹T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠ F (gateIndex q) (recursiveChild x j c)›.1).symm
    By rowClause_flip_change, (j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
        F (Fin.last H) (recursiveChild x j c)) ∨
        (T.Adj i j ∧ c = label i j ∧
          F (gateIndex q') (flip (recursiveChild x j c) {a}) ≠
            F (gateIndex q') (recursiveChild x j c))
      := rowClause_flip_change (T := T) (label := label) (F := F) (q := q') (x := x) (i := i) (j := j) (c := c) (a := a)
        ‹rowClause T label F q' (flip x {((j, c), a)}) i ≠ rowClause T label F q' x i›
    We consider the cases (j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
        F (Fin.last H) (recursiveChild x j c)) and
        (T.Adj i j ∧ c = label i j ∧
          F (gateIndex q') (flip (recursiveChild x j c) {a}) ≠
            F (gateIndex q') (recursiveChild x j c))
      := this
    Case j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠ F (Fin.last H) (recursiveChild x
        j c)
      Then j = i, a contradiction
        := ‹j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠ F (Fin.last H) (recursiveChild x j c)›.1
    Case T.Adj i j ∧ c = label i j ∧ F (gateIndex q') (flip (recursiveChild x j c) {a}) ≠
        F (gateIndex q') (recursiveChild x j c)
      Hence (j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠ F (Fin.last H)
          (recursiveChild x j c)) ∨ (T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip
          (recursiveChild x j c) {a}) ≠ F (gateIndex q) (recursiveChild x j c) ∧ F (gateIndex q')
          (flip (recursiveChild x j c) {a}) ≠ F (gateIndex q') (recursiveChild x j c)), as desired
        := Or.inr ⟨‹T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠ F (gateIndex q) (recursiveChild x j c)›.1, ‹T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠ F (gateIndex q) (recursiveChild x j c)›.2.1, ‹T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠ F (gateIndex q) (recursiveChild x j c)›.2.2, ‹T.Adj i j ∧ c = label i j ∧ F (gateIndex q') (flip (recursiveChild x j c) {a}) ≠ F (gateIndex q') (recursiveChild x j c)›.2.2⟩

end Paper320

end

end OAI
