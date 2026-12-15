-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.HammingBase
import Corpus.OpenAIMath.F132Support.RecursiveProfiles
import Corpus.OpenAIMath.F132Support.Basic

import ArtaReader
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.LeanLibrary.Fin
import ArtaReader.Almanac.LeanLibrary.Nat

namespace OAI

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.Combinatorics Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums

def blockCenter {M L : ℕ} (j : Fin M) : Fin M × Fin L → Bool :=
  fun p ↦ decide (p.1 = j)

def baseBlock {M L : ℕ} (j : Fin M) : Finset (Fin M × Fin L) :=
  Finset.univ.filter fun p ↦ p.1 = j

Lemma mem_baseBlock
  Let M, L ∈ ℕ.
  Let j : Fin M.
  Let p : Fin M × Fin L.
  Then p ∈ baseBlock j ↔ p.1 = j.
Proof
  By the definition of baseBlock, p ∈ baseBlock j ↔ p.1 = j, as desired
    := by simp only [baseBlock, member_filter, member_univ, true_and]

Lemma baseBlock_card
  Let M, L ∈ ℕ.
  Let j : Fin M.
  Then (baseBlock (L := L) j).card = L.
Proof
  We claim that ∀ p ∈ baseBlock (L := L) j, p.2 ∈ Finset.univ
    Let p ∈ baseBlock (L := L) j
    By member_univ, p.2 ∈ Finset.univ, as desired
      := member_univ p.2
  We claim that ∀ p ∈ baseBlock (L := L) j, ∀ q ∈ baseBlock j, p.2 = q.2 → p = q
    Let p ∈ baseBlock (L := L) j
    Let q ∈ baseBlock (L := L) j
    Suppose p.2 = q.2
    By mem_baseBlock, p.1 = j
      := (mem_baseBlock j p).mp ‹p ∈ baseBlock (L := L) j›
    By mem_baseBlock, q.1 = j
      := (mem_baseBlock j q).mp ‹q ∈ baseBlock (L := L) j›
    Hence p = q, as desired
      := Prod.ext (by rw [‹p.1 = j›, this]) ‹p.2 = q.2›
  We claim that ∀ b ∈ (Finset.univ : Finset (Fin L)), ∃ p ∈ baseBlock j, p.2 = b
    Let b ∈ (Finset.univ : Finset (Fin L))
    By mem_baseBlock, (j, b) ∈ baseBlock j
      := (mem_baseBlock j (j, b)).mpr rfl
    Then ∃ p ∈ baseBlock j, p.2 = b, as desired
      := ⟨(j, b), this, rfl⟩
  By finite_card_bijection, (baseBlock (L := L) j).card = (Finset.univ : Finset (Fin L)).card
    := finite_card_bijection (A := baseBlock j) (B := Finset.univ) (f := Prod.snd)
      ‹∀ p ∈ baseBlock (L := L) j, p.2 ∈ Finset.univ›
      ‹∀ p ∈ baseBlock (L := L) j, ∀ q ∈ baseBlock j, p.2 = q.2 → p = q› this
  Hence (baseBlock (L := L) j).card = L, as desired
    := by rw [card_univ_fin] at this; exact this

Lemma baseBlock_nonempty
  Let M, L ∈ ℕ.
  Suppose 0 < L.
  Let j : Fin M.
  Then (baseBlock (L := L) j) is nonempty.
Proof
  By baseBlock_card, (baseBlock (L := L) j).card = L
    := baseBlock_card (M := M) (L := L) (j := j)
  Hence 0 < (baseBlock (L := L) j).card
    := by omega
  By card_positive, (baseBlock (L := L) j) is nonempty, as desired
    := (Arta.Almanac.FiniteSets.card_positive (baseBlock (L := L) j)).mp this

Lemma baseBlock_disjoint
  Let M, L ∈ ℕ.
  Then Pairwise fun i j : Fin M ↦ Disjoint (baseBlock (L := L) i) (baseBlock j).
Proof
  Let i, j ∈ Fin M
  Suppose i ≠ j
  We claim that ∀ p ∈ baseBlock (L := L) i, p ∉ baseBlock j
    Let p ∈ baseBlock (L := L) i
    Suppose p ∈ baseBlock j
    By mem_baseBlock, p.1 = i
      := (mem_baseBlock i p).mp ‹p ∈ baseBlock (L := L) i›
    By mem_baseBlock, p.1 = j
      := (mem_baseBlock j p).mp ‹p ∈ baseBlock j›
    This is a contradiction
  By Arta.Almanac.FiniteSums.disjoint_iff, Disjoint (baseBlock (L := L) i) (baseBlock j), as desired
    := (Arta.Almanac.FiniteSums.disjoint_iff (baseBlock (L := L) i) (baseBlock j)).mpr this

Lemma flip_zero_baseBlock
  Let M, L ∈ ℕ.
  Let j : Fin M.
  Then flip (fun _ : Fin M × Fin L ↦ false) (baseBlock j) = blockCenter j.
Proof
  We claim that ∀ p : Fin M × Fin L, flip (fun _ ↦ false) (baseBlock j) p = blockCenter j p
    Let p ∈ Fin M × Fin L
    We consider the cases of p.1 = j
    Case p.1 = j
      By mem_baseBlock, p ∈ baseBlock j
        := (mem_baseBlock j p).mpr this
      Then flip (fun _ ↦ false) (baseBlock j) p = blockCenter j p, as desired
        := by simp only [flip, this, ↓reduceIte, blockCenter, ‹p.1 = j›, decide_true, Bool.not_false]
    Case p.1 ≠ j
      By mem_baseBlock, p ∉ baseBlock j
        := by rw [mem_baseBlock]; exact this
      Then flip (fun _ ↦ false) (baseBlock j) p = blockCenter j p, as desired
        := by simp only [flip, this, ↓reduceIte, blockCenter, ‹p.1 ≠ j›, decide_false]
  Hence flip (fun _ : Fin M × Fin L ↦ false) (baseBlock j) = blockCenter j, as desired
    := funext this

Lemma hammingDist_zero_blockCenter
  Let M, L ∈ ℕ.
  Let j : Fin M.
  Then hammingDist (fun _ : Fin M × Fin L ↦ false) (blockCenter j) = L.
Proof
  We claim that ∀ p : Fin M × Fin L, p ∈ (Finset.univ.filter fun p ↦ false ≠ blockCenter j p) ↔ p ∈ baseBlock j
    Let p ∈ Fin M × Fin L
    By mem_baseBlock, p ∈ (Finset.univ.filter fun p ↦ false ≠ blockCenter j p) ↔ p ∈ baseBlock j, as desired
      := by
        simp only [member_filter, member_univ, true_and, mem_baseBlock]
        simp only [blockCenter, ne_eq, false_eq_decide_iff, not_not]
  By finset_ext, Finset.univ.filter fun p : Fin M × Fin L ↦ false ≠ blockCenter j p = baseBlock j
    := finset_ext this
  By baseBlock_card, hammingDist (fun _ : Fin M × Fin L ↦ false) (blockCenter j) = L, as desired
    := by rw [hammingDist, this, baseBlock_card (L := L)]

Lemma hammingDist_blockCenter
  Let M, L ∈ ℕ.
  Let i, j : Fin M.
  Suppose i ≠ j.
  Then hammingDist (blockCenter (L := L) i) (blockCenter j) = 2 ⋅ L.
Proof
  We claim that ∀ p : Fin M × Fin L, p ∈ (Finset.univ.filter fun p ↦ blockCenter i p ≠ blockCenter j p) ↔ p ∈ baseBlock i ∪ baseBlock j
    Let p ∈ Fin M × Fin L
    We consider the cases of p.1 = i
    Case p.1 = i
      We have p.1 ≠ j
        := by rw [‹p.1 = i›]; exact ‹i ≠ j›
      Then p ∈ (Finset.univ.filter fun p ↦ blockCenter i p ≠ blockCenter j p) ↔ p ∈ baseBlock i ∪ baseBlock j, as desired
        := by
          simp only [member_filter, member_univ, true_and, member_union, mem_baseBlock]
          simp only [blockCenter, ‹p.1 ≠ j›, decide_false]
          simp only [‹p.1 = i›, decide_true]
          decide
    Case p.1 ≠ i
      Then p ∈ (Finset.univ.filter fun p ↦ blockCenter i p ≠ blockCenter j p) ↔ p ∈ baseBlock i ∪ baseBlock j, as desired
        := by
          simp only [member_filter, member_univ, true_and, member_union, mem_baseBlock]
          simp only [blockCenter, ‹p.1 ≠ i›, decide_false, ne_eq, false_eq_decide_iff, not_not, false_or]
  By finset_ext, Finset.univ.filter fun p : Fin M × Fin L ↦ blockCenter i p ≠ blockCenter j p = baseBlock i ∪ baseBlock j
    := finset_ext this
  We have hammingDist (blockCenter (L := L) i) (blockCenter j) = (baseBlock (L := L) i ∪ baseBlock j).card
    := congrArg Finset.card this
  By baseBlock_disjoint, Disjoint (baseBlock (L := L) i) (baseBlock j)
    := baseBlock_disjoint (M := M) (L := L) ‹i ≠ j›
  By finite_card_union, (baseBlock (L := L) i ∪ baseBlock j).card = (baseBlock (L := L) i).card + (baseBlock (L := L) j).card
    := finite_card_union this
  By baseBlock_card, (baseBlock (L := L) i).card = L
    := baseBlock_card (L := L) (j := i)
  By baseBlock_card, (baseBlock (L := L) j).card = L
    := baseBlock_card (L := L) (j := j)
  Hence hammingDist (blockCenter (L := L) i) (blockCenter j) = 2 ⋅ L, as desired
    := by omega

def initialFamily (d M : ℕ) : Fin (d + 1) → (Fin M × Fin (d + 2) → Bool) → Bool :=
  fun q ↦ ballPredicate blockCenter (d - q.val)

Lemma initialFamily_nested
  Let d, M ∈ ℕ.
  Then NestedFamily (initialFamily d M).
Proof
  We claim that ∀ q q' : Fin (d + 1), ∀ x, q ≤ q' → initialFamily d M q' x = true → initialFamily d M q x = true
    Let q, q' ∈ Fin (d + 1)
    Let x : Fin M × Fin (d + 2) → Bool
    Suppose q ≤ q'
    Suppose initialFamily d M q' x = true
    We have d - q'.val ≤ d - q.val
      := by omega
    By ballPredicate_nested, initialFamily d M q x = true, as desired
      := ballPredicate_nested (centers := blockCenter) (R := d - q'.val) (S := d - q.val)
        this (x := x) ‹initialFamily d M q' x = true›
  Then NestedFamily (initialFamily d M), as desired
    := ⟨fun {q q' x} ↦ this q q' x⟩

Lemma initialFamily_zero
  Let d, M ∈ ℕ.
  Let q : Fin (d + 1).
  Then initialFamily d M q (fun _ ↦ false) = false.
Proof
  We have d - q.val ≤ d
    := by omega
  By hammingDist_zero_blockCenter, ∀ c : Fin M, hammingDist (fun _ : Fin M × Fin (d + 2) ↦ false) (blockCenter c) = d + 2
    := fun c ↦ hammingDist_zero_blockCenter (L := d + 2) (j := c)
  We claim that ¬ ∃ c : Fin M, hammingDist (fun _ : Fin M × Fin (d + 2) ↦ false) (blockCenter c) ≤ d - q.val
    Suppose ∃ c : Fin M, hammingDist (fun _ : Fin M × Fin (d + 2) ↦ false) (blockCenter c) ≤ d - q.val
    Choose c such that hammingDist (fun _ : Fin M × Fin (d + 2) ↦ false) (blockCenter c) ≤ d - q.val
      := this
    We have hammingDist (fun _ : Fin M × Fin (d + 2) ↦ false) (blockCenter c) = d + 2
      := ‹∀ c : Fin M, hammingDist (fun _ : Fin M × Fin (d + 2) ↦ false) (blockCenter c) = d + 2› c
    Hence ¬ (hammingDist (fun _ : Fin M × Fin (d + 2) ↦ false) (blockCenter c) ≤ d - q.val),
        a contradiction
      := by omega
  Then initialFamily d M q (fun _ ↦ false) = false, as desired
    := by simp [initialFamily, ballPredicate, this]

Lemma initialFamily_baseBlock
  Let d, M ∈ ℕ.
  Let q : Fin (d + 1).
  Let j : Fin M.
  Then initialFamily d M q (flip (fun _ ↦ false) (baseBlock j)) = true.
Proof
  By flip_zero_baseBlock, flip (fun _ : Fin M × Fin (d + 2) ↦ false) (baseBlock j) = blockCenter j
    := flip_zero_baseBlock (M := M) (L := d + 2) (j := j)
  By hamming_self, hammingDist (blockCenter (L := d + 2) j) (blockCenter j) = 0
    := hamming_self (blockCenter j)
  We have hammingDist (blockCenter (L := d + 2) j) (blockCenter j) ≤ d - q.val
    := by omega
  By ballPredicate_eq_true, ballPredicate blockCenter (d - q.val) (blockCenter (L := d + 2) j) = true
    := (ballPredicate_eq_true blockCenter (d - q.val) (blockCenter j)).mpr ⟨j, this⟩
  Hence initialFamily d M q (flip (fun _ ↦ false) (baseBlock j)) = true, as desired
    := by rw [initialFamily, ‹flip (fun _ : Fin M × Fin (d + 2) ↦ false) (baseBlock j) = blockCenter j›]; exact this

Lemma initialFamily_side_zero
  Let d, M ∈ ℕ.
  Then sideSensitivity (initialFamily d M) false ≤ d + 2.
Proof
  We claim that ∀ q : Fin (d + 1), ∀ a b : Fin M, a ≠ b → 2 ⋅ ((d - q.val) + 1) < hammingDist (blockCenter (L := d + 2) a) (blockCenter b)
    Let q ∈ Fin (d + 1)
    Let a, b ∈ Fin M
    Suppose a ≠ b
    By hammingDist_blockCenter, hammingDist (blockCenter (L := d + 2) a) (blockCenter b) = 2 ⋅ (d + 2)
      := hammingDist_blockCenter (L := d + 2) (i := a) (j := b) ‹a ≠ b›
    Hence 2 ⋅ ((d - q.val) + 1) < hammingDist (blockCenter (L := d + 2) a) (blockCenter b), as desired
      := by omega
  We claim that ∀ q x, initialFamily d M q x = false → sensitivityAt (initialFamily d M q) x ≤ d + 2
    Let q ∈ Fin (d + 1)
    Let x : Fin M × Fin (d + 2) → Bool
    Suppose initialFamily d M q x = false
    We have ∀ a b : Fin M, a ≠ b → 2 ⋅ ((d - q.val) + 1) < hammingDist (blockCenter (L := d + 2) a) (blockCenter b)
      := ‹∀ q : Fin (d + 1), ∀ a b : Fin M, a ≠ b → 2 ⋅ ((d - q.val) + 1) < hammingDist (blockCenter (L := d + 2) a) (blockCenter b)› q
    By ballPredicate_sensitivityAt_zero_le, sensitivityAt (initialFamily d M q) x ≤ (d - q.val) + 1
      := ballPredicate_sensitivityAt_zero_le (centers := blockCenter) (R := d - q.val) this
        (x := x) ‹initialFamily d M q x = false›
    Hence sensitivityAt (initialFamily d M q) x ≤ d + 2, as desired
      := by omega
  By sideSensitivity_le, sideSensitivity (initialFamily d M) false ≤ d + 2, as desired
    := sideSensitivity_le (F := initialFamily d M) (b := false) (B := d + 2) this

Lemma initialFamily_side_one
  Let d, M ∈ ℕ.
  Then sideSensitivity (initialFamily d M) true ≤ (d + 2) ⋅ M.
Proof
  By finite_fin_product_card, Fintype.card (Fin M × Fin (d + 2)) = M ⋅ (d + 2)
    := finite_fin_product_card M (d + 2)
  We claim that ∀ q x, initialFamily d M q x = true → sensitivityAt (initialFamily d M q) x ≤ (d + 2) ⋅ M
    Let q ∈ Fin (d + 1)
    Let x : Fin M × Fin (d + 2) → Bool
    Suppose initialFamily d M q x = true
    By sensitivityAt_le_card, sensitivityAt (initialFamily d M q) x ≤ Fintype.card (Fin M × Fin (d + 2))
      := sensitivityAt_le_card (initialFamily d M q) x
    Hence sensitivityAt (initialFamily d M q) x ≤ (d + 2) ⋅ M, as desired
      := by nlinarith
  By sideSensitivity_le, sideSensitivity (initialFamily d M) true ≤ (d + 2) ⋅ M, as desired
    := sideSensitivity_le (F := initialFamily d M) (b := true) (B := (d + 2) ⋅ M) this

Lemma initialFamily_joint
  Let d, M ∈ ℕ.
  Let b ∈ Bool.
  Then jointSensitivity (initialFamily d M) b = 0.
Proof
  We claim that ∀ q q' : Fin (d + 1), ∀ x, q < q' → initialFamily d M q x = b → initialFamily d M q' x = b → jointSensitivityAt (initialFamily d M q) (initialFamily d M q') x ≤ 0
    Let q, q' ∈ Fin (d + 1)
    Let x : Fin M × Fin (d + 2) → Bool
    Suppose q < q'
    Suppose initialFamily d M q x = b
    Suppose initialFamily d M q' x = b
    Remark: Note q.val ≤ d ∧ q'.val ≤ d
      := by omega
    We have d - q'.val < d - q.val
      := by omega
    Let changes = fun i ↦ initialFamily d M q (flip x {i}) ≠ initialFamily d M q x ∧ initialFamily d M q' (flip x {i}) ≠ initialFamily d M q' x
    We claim that
      ∀ i, ¬ (initialFamily d M q (flip x {i}) ≠ initialFamily d M q x ∧
        initialFamily d M q' (flip x {i}) ≠ initialFamily d M q' x)
      Let i ∈ Fin M × Fin (d + 2)
      Suppose initialFamily d M q (flip x {i}) ≠ initialFamily d M q x ∧ initialFamily d M q' (flip x {i}) ≠ initialFamily d M q' x
      We consider the cases b = false and b = true
        := by simp
      Case b = false
        We have initialFamily d M q' (flip x {i}) = true
          := by simp_all
        We have initialFamily d M q x = false
          := by rw [‹initialFamily d M q x = b›, ‹b = false›]
        Because initialFamily d M q x = false, initialFamily d M q' (flip x {i}) ≠ true, a contradiction using ballPredicate_no_joint_zero
          := ballPredicate_no_joint_zero (centers := blockCenter) (R := d - q'.val) (S := d - q.val)
            ‹d - q'.val < d - q.val› (x := x) (i := i)
            ‹initialFamily d M q x = false›
      Case b = true
        We have initialFamily d M q (flip x {i}) = false
          := by simp_all
        We have initialFamily d M q' x = true
          := by rw [‹initialFamily d M q' x = b›, ‹b = true›]
        By ballPredicate_no_joint_one, initialFamily d M q (flip x {i}) ≠ false, a contradiction
          := fun h ↦ ballPredicate_no_joint_one (centers := blockCenter) (R := d - q'.val) (S := d - q.val)
            ‹d - q'.val < d - q.val› (x := x) (i := i)
            ‹initialFamily d M q' x = true› h
    By filter_empty_iff, Finset.univ.filter changes = ∅
      := (filter_empty_iff (p := changes) Finset.univ).mpr (fun i _ ↦ this i)
    Hence jointSensitivityAt (initialFamily d M q) (initialFamily d M q') x = 0
      := by rw [jointSensitivityAt, this, card_empty]
    Hence
      jointSensitivityAt (initialFamily d M q) (initialFamily d M q') x ≤ 0, as desired
      := by omega
  By jointSensitivity_le,
    jointSensitivity (initialFamily d M) b ≤ 0
    := jointSensitivity_le (F := initialFamily d M) (b := b) (B := 0) this
  Hence jointSensitivity (initialFamily d M) b = 0, as desired
    := by omega

Lemma nearestDistance_blockCenter_zero
  Let M, L ∈ ℕ.
  Suppose NeZero M.
  Then nearestDistance (blockCenter (M := M) (L := L)) (fun _ ↦ false) = L.
Proof
  By hammingDist_zero_blockCenter, ∀ c : Fin M, hammingDist (fun _ : Fin M × Fin L ↦ false) (blockCenter c) = L
    := fun c ↦ hammingDist_zero_blockCenter (L := L) (j := c)
  We have (fun c : Fin M ↦ hammingDist (fun _ : Fin M × Fin L ↦ false) (blockCenter c)) = fun _ ↦ L
    := funext this
  By finite_minimum_constant, nearestDistance (blockCenter (M := M) (L := L)) (fun _ ↦ false) = finiteMinimum (fun _ : Fin M ↦ L)
                                                                                                := congrArg finiteMinimum this
                                                                                              = L, as desired
                                                                                                := finite_minimum_constant L

end Paper320

end

end OAI
