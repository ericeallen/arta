-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.InitialPredicates
import Corpus.OpenAIMath.F132Support.TowerProfiles
import Corpus.OpenAIMath.F132Support.QuantitativeProfiles
import Corpus.OpenAIMath.F132Support.Or
import Corpus.OpenAIMath.F132Support.Reindex

import ArtaReader

namespace OAI

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets

def constructionBase (d M : ℕ) := baseExtension (d + 1) (initialFamily d M)

abbrev ConstructionCoordinates (d M r n : ℕ) :=
  TowerCoordinates (2 * M ^ 2 + 1) r (Fin M × Fin (d + 2)) n

def terminalPredicate {M r : ℕ} (d : ℕ) (T : RegularTournament M)
    (A : GoodLabeling T.toTournament r) : (ConstructionCoordinates d M r d → Bool) → Bool :=
  towerFamily T.toTournament A.label (constructionBase d M) d 1 0

Lemma construction_base_nested
  Let d, M ∈ ℕ.
  Then NestedFamily (constructionBase d M (d + 1)).
Proof
  By initialFamily_nested and baseExtension_same,
      NestedFamily (constructionBase d M (d + 1)), as desired
    := by simp only [constructionBase, baseExtension_same]; exact initialFamily_nested (d := d) (M := M)

Lemma construction_base_zero
  Let d, M ∈ ℕ.
  Then ∀ q, constructionBase d M (1 + d) q (fun _ ↦ false) = false.
Proof
  Note 1 + d = d + 1
    := by omega
  Because 1 + d = d + 1, ∀ q, constructionBase d M (1 + d) q (fun _ ↦ false) = false, as desired using initialFamily_zero and
      baseExtension_same
    := by rw [‹1 + d = d + 1›]; simp only [constructionBase, baseExtension_same]; exact initialFamily_zero (d := d) (M := M)

Lemma construction_base_blocks
  Let d, M ∈ ℕ.
  Then ∀ b q, constructionBase d M (1 + d) q
        (flip (fun _ ↦ false) (baseBlock b)) = true.
Proof
  Note 1 + d = d + 1
    := by omega
  Because 1 + d = d + 1, ∀ b q, constructionBase d M (1 + d) q
        (flip (fun _ ↦ false) (baseBlock b)) = true, as desired using initialFamily_baseBlock and baseExtension_same
    := by rw [‹1 + d = d + 1›]; simp only [constructionBase, baseExtension_same]; exact fun b q ↦
      initialFamily_baseBlock (d := d) (M := M) (q := q) (j := b)

Lemma terminalPredicate_zero
  Let M, r ∈ ℕ.
  Let d ∈ ℕ.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Suppose 0 < r.
  Then terminalPredicate d T A (fun _ ↦ false) = false.
Proof
  By construction_base_zero, ∀ q, constructionBase d M (1 + d) q (fun _ ↦ false) = false
    := construction_base_zero d M
  By towerFamily_zero,
      terminalPredicate d T A (fun _ ↦ false) = false, as desired
    := towerFamily_zero (T := T.toTournament) (label := A.label) (base := constructionBase d M)
      (n := d) (H := 1) (q := 0) ‹0 < r› this

Lemma terminalPredicate_blocks
  Let M, r ∈ ℕ.
  Let d ∈ ℕ.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Suppose 0 < r.
  Let b : TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) d.
  Then terminalPredicate d T A (flip (fun _ ↦ false)
        (towerBlocks (r := r) (baseBlock (L := d + 2)) d b)) = true.
Proof
  By construction_base_zero, ∀ q, constructionBase d M (1 + d) q (fun _ ↦ false) = false
    := construction_base_zero d M
  By construction_base_blocks, ∀ b q, constructionBase d M (1 + d) q
        (flip (fun _ ↦ false) (baseBlock b)) = true
    := construction_base_blocks d M
  By towerFamily_blocks,
      terminalPredicate d T A (flip (fun _ ↦ false)
        (towerBlocks (r := r) (baseBlock (L := d + 2)) d b)) = true, as desired
    := towerFamily_blocks (T := T.toTournament) (label := A.label) (base := constructionBase d M)
      (blocks := baseBlock (L := d + 2)) (n := d) (H := 1) ‹0 < r›
      ‹∀ q, constructionBase d M (1 + d) q (fun _ ↦ false) = false› this b 0

Lemma terminalPredicate_blockSensitivity
  Let M, r ∈ ℕ.
  Let d ∈ ℕ.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Suppose 0 < r.
  Then M ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt (terminalPredicate d T A) (fun _ ↦ false).
Proof
  Note 0 < d + 2
    := by omega
  By baseBlock_nonempty, ∀ j : Fin M, (baseBlock (L := d + 2) j) is nonempty
    := baseBlock_nonempty this
  By towerBlocks_nonempty,
      ∀ b : TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) d,
        (towerBlocks (r := r) (baseBlock (L := d + 2)) d b) is nonempty
    := towerBlocks_nonempty (blocks := baseBlock (L := d + 2)) (n := d)
      ‹0 < r› this
  By baseBlock_disjoint, Pairwise fun i j : Fin M ↦ Disjoint (baseBlock (L := d + 2) i) (baseBlock j)
    := baseBlock_disjoint (M := M) (L := d + 2)
  By this and towerBlocks_pairwise, Pairwise fun
      a b : TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) d ↦ Disjoint
        (towerBlocks (r := r) (baseBlock (L := d + 2)) d a)
        (towerBlocks (baseBlock (L := d + 2)) d b)
    := towerBlocks_pairwise (k := 2 ⋅ M ^ 2 + 1) (r := r) (blocks := baseBlock (L := d + 2)) (n := d) this
  We claim that ∀ b, terminalPredicate d T A
      (flip (fun _ ↦ false) (towerBlocks (r := r) (baseBlock (L := d + 2)) d b)) ≠
        terminalPredicate d T A (fun _ ↦ false)
    Let b ∈ TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) d
    By terminalPredicate_blocks and terminalPredicate_zero, terminalPredicate d T A
        (flip (fun _ ↦ false) (towerBlocks (r := r) (baseBlock (L := d + 2)) d b)) ≠
          terminalPredicate d T A (fun _ ↦ false), as desired
      := by rw [terminalPredicate_blocks (d := d) (T := T) (A := A) ‹0 < r›, terminalPredicate_zero (d := d) (T := T) (A := A) ‹0 < r›]; decide
  Because (∀ b : TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) d, (towerBlocks (r := r) (baseBlock (L := d + 2)) d
      b) is nonempty) ∧ (Pairwise fun a b : TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) d ↦ Disjoint (towerBlocks (r := r)
      (baseBlock (L := d + 2)) d a) (towerBlocks (baseBlock (L := d + 2)) d b)), Fintype.card (TowerBlockIndex (2 ⋅ M ^
      2 + 1) (Fin M) d) ≤
        blockSensitivityAt (terminalPredicate d T A) (fun _ ↦ false) using le_blockSensitivityAt_of_family
    := le_blockSensitivityAt_of_family (f := terminalPredicate d T A) (x := fun _ ↦ false)
      (blocks := towerBlocks (r := r) (baseBlock (L := d + 2)) d) (‹(∀ b : TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) d, (towerBlocks (r := r) (baseBlock (L := d + 2)) d b).Nonempty) ∧ (Pairwise fun a b : TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) d ↦ Disjoint (towerBlocks (r := r) (baseBlock (L := d + 2)) d a) (towerBlocks (baseBlock (L := d + 2)) d b))›).1 (‹(∀ b : TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) d, (towerBlocks (r := r) (baseBlock (L := d + 2)) d b).Nonempty) ∧ (Pairwise fun a b : TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) d ↦ Disjoint (towerBlocks (r := r) (baseBlock (L := d + 2)) d a) (towerBlocks (baseBlock (L := d + 2)) d b))›).2 this
  By tower_block_index_card and card_fin,
      M ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt (terminalPredicate d T A) (fun _ ↦ false),
        as desired
    := by simp only [tower_block_index_card, card_fin, Nat.mul_comm] at this ⊢; exact this

Lemma construction_profiles
  Let M, r ∈ ℕ.
  Let d ∈ ℕ.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Suppose 0 < M.
  Suppose 0 < r.
  Suppose ((max r 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2.
  Then ∀ n ≤ d,
        towerSide T.toTournament A.label (constructionBase d M) (d + 1) n false ≤
          2 ⋅ (d + 2) ⋅ M ^ n ∧
        towerSide T.toTournament A.label (constructionBase d M) (d + 1) n true ≤
          2 ⋅ (d + 2) ⋅ M ^ (n + 1).
Proof
  Let S = towerSide T.toTournament A.label (constructionBase d M) (d + 1)
  Let J = towerJoint T.toTournament A.label (constructionBase d M) (d + 1)
  By initialFamily_side_zero, towerSide_zero and baseExtension_same,
      S 0 false ≤ d + 2
    := by simp only [S, towerSide_zero, constructionBase, baseExtension_same]; exact
      initialFamily_side_zero (d := d) (M := M)
  By initialFamily_side_one, towerSide_zero and baseExtension_same,
      S 0 true ≤ (d + 2) ⋅ M
    := by simp only [S, towerSide_zero, constructionBase, baseExtension_same]; exact
      initialFamily_side_one (d := d) (M := M)
  By initialFamily_joint, towerJoint_zero and baseExtension_same,
      J 0 false = 0
    := by simp only [J, towerJoint_zero, constructionBase, baseExtension_same]; exact
      initialFamily_joint (d := d) (M := M) false
  By initialFamily_joint, towerJoint_zero and baseExtension_same,
      J 0 true = 0
    := by simp only [J, towerJoint_zero, constructionBase, baseExtension_same]; exact
      initialFamily_joint (d := d) (M := M) true
  We claim that ∀ n < d,
      (S (n + 1) true ≤ M ^ 2 ⋅ S n false + r ⋅ S n true) ∧
      (J (n + 1) true ≤ M ^ 2 ⋅ J n false + r ⋅ S n true) ∧
      (S (n + 1) false ≤ 16 ⋅ S n false + S n true + 3 ⋅ J n true) ∧
      (J (n + 1) false ≤ 16 ⋅ S n false + 3 ⋅ J n true)
    Let n ∈ ℕ
    Suppose n < d
    Note n < d + 1
      := by omega
    By construction_base_nested, NestedFamily (constructionBase d M (d + 1))
      := construction_base_nested d M
    By tower_four_recurrences,
        (S (n + 1) true ≤ M ^ 2 ⋅ S n false + r ⋅ S n true) ∧
        (J (n + 1) true ≤ M ^ 2 ⋅ J n false + r ⋅ S n true) ∧
        (S (n + 1) false ≤ 16 ⋅ S n false + S n true + 3 ⋅ J n true) ∧
        (J (n + 1) false ≤ 16 ⋅ S n false + 3 ⋅ J n true), as desired
      := tower_four_recurrences (T := T) (A := A) (base := constructionBase d M)
        (D := d + 1) (n := n) ‹n < d + 1› ‹0 < r› this
  Hence ∀ n ≤ d,
        towerSide T.toTournament A.label (constructionBase d M) (d + 1) n false ≤
          2 ⋅ (d + 2) ⋅ M ^ n ∧
        towerSide T.toTournament A.label (constructionBase d M) (d + 1) n true ≤
          2 ⋅ (d + 2) ⋅ M ^ (n + 1), as desired using quantitative_profile_bounds
    := quantitative_profile_bounds (d := d) (L := d + 2) (M := M) (r := r) (S := S) (J := J) ‹0 < M›
      ‹((max r 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2›
      ‹S 0 false ≤ d + 2› ‹S 0 true ≤ (d + 2) ⋅ M› ‹J 0 false = 0› ‹J 0 true = 0›
      (fun n hn ↦ (‹∀ n < d, (S (n + 1) true ≤ M ^ 2 ⋅ S n false + r ⋅ S n true) ∧ (J (n + 1) true ≤ M ^ 2 ⋅ J n false + r ⋅ S n true) ∧ (S (n + 1) false ≤ 16 ⋅ S n false + S n true + 3 ⋅ J n true) ∧ (J (n + 1) false ≤ 16 ⋅ S n false + 3 ⋅ J n true)› n hn).2.2.1) (fun n hn ↦ (‹∀ n < d, (S (n + 1) true ≤ M ^ 2 ⋅ S n false + r ⋅ S n true) ∧ (J (n + 1) true ≤ M ^ 2 ⋅ J n false + r ⋅ S n true) ∧ (S (n + 1) false ≤ 16 ⋅ S n false + S n true + 3 ⋅ J n true) ∧ (J (n + 1) false ≤ 16 ⋅ S n false + 3 ⋅ J n true)› n hn).1)
      (fun n hn ↦ (‹∀ n < d, (S (n + 1) true ≤ M ^ 2 ⋅ S n false + r ⋅ S n true) ∧ (J (n + 1) true ≤ M ^ 2 ⋅ J n false + r ⋅ S n true) ∧ (S (n + 1) false ≤ 16 ⋅ S n false + S n true + 3 ⋅ J n true) ∧ (J (n + 1) false ≤ 16 ⋅ S n false + 3 ⋅ J n true)› n hn).2.2.2) (fun n hn ↦ (‹∀ n < d, (S (n + 1) true ≤ M ^ 2 ⋅ S n false + r ⋅ S n true) ∧ (J (n + 1) true ≤ M ^ 2 ⋅ J n false + r ⋅ S n true) ∧ (S (n + 1) false ≤ 16 ⋅ S n false + S n true + 3 ⋅ J n true) ∧ (J (n + 1) false ≤ 16 ⋅ S n false + 3 ⋅ J n true)› n hn).2.1)

Lemma terminalPredicate_sensitivityAt
  Let M, r ∈ ℕ.
  Let d ∈ ℕ.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Suppose 0 < M.
  Suppose 0 < r.
  Suppose ((max r 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2.
  Then (∀ x, terminalPredicate d T A x = false →
        sensitivityAt (terminalPredicate d T A) x ≤ 2 ⋅ (d + 2) ⋅ M ^ d) ∧
      (∀ x, terminalPredicate d T A x = true →
        sensitivityAt (terminalPredicate d T A) x ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1)).
Proof
  By construction_profiles,
      towerSide T.toTournament A.label (constructionBase d M) (d + 1) d false ≤
        2 ⋅ (d + 2) ⋅ M ^ d ∧
      towerSide T.toTournament A.label (constructionBase d M) (d + 1) d true ≤
        2 ⋅ (d + 2) ⋅ M ^ (d + 1)
    := construction_profiles (d := d) (T := T) (A := A) ‹0 < M› ‹0 < r›
      ‹((max r 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2› d (by omega)
  Note d ≤ d + 1
    := by omega
  Note d + 1 - d = 1
    := by omega
  Hence sideSensitivity (towerFamily T.toTournament A.label (constructionBase d M) d 1) false ≤
        2 ⋅ (d + 2) ⋅ M ^ d ∧
      sideSensitivity (towerFamily T.toTournament A.label (constructionBase d M) d 1) true ≤
        2 ⋅ (d + 2) ⋅ M ^ (d + 1), and call this terminalProfiles
    := by
      simp only [towerSide, ite_eq_left ‹d ≤ d + 1›] at *
      rw [‹d + 1 - d = 1›] at *
      assumption
  We claim that ∀ x, terminalPredicate d T A x = false →
      sensitivityAt (terminalPredicate d T A) x ≤ 2 ⋅ (d + 2) ⋅ M ^ d
    Let x : ConstructionCoordinates d M r d → Bool
    Suppose terminalPredicate d T A x = false
    By sensitivityAt_le_sideSensitivity, sensitivityAt (terminalPredicate d T A) x ≤
        sideSensitivity (towerFamily T.toTournament A.label (constructionBase d M) d 1) false
      := sensitivityAt_le_sideSensitivity
        (F := towerFamily T.toTournament A.label (constructionBase d M) d 1)
        (b := false) (q := 0) (x := x) ‹terminalPredicate d T A x = false›
    By terminalProfiles, sensitivityAt (terminalPredicate d T A) x ≤ 2 ⋅ (d + 2) ⋅ M ^ d,
        as desired
      := by omega
  We claim that ∀ x, terminalPredicate d T A x = true →
      sensitivityAt (terminalPredicate d T A) x ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1)
    Let x : ConstructionCoordinates d M r d → Bool
    Suppose terminalPredicate d T A x = true
    By sensitivityAt_le_sideSensitivity, sensitivityAt (terminalPredicate d T A) x ≤
        sideSensitivity (towerFamily T.toTournament A.label (constructionBase d M) d 1) true
      := sensitivityAt_le_sideSensitivity
        (F := towerFamily T.toTournament A.label (constructionBase d M) d 1)
        (b := true) (q := 0) (x := x) ‹terminalPredicate d T A x = true›
    By terminalProfiles, sensitivityAt (terminalPredicate d T A) x ≤
        2 ⋅ (d + 2) ⋅ M ^ (d + 1), as desired
      := by omega
  Then (∀ x, terminalPredicate d T A x = false →
      sensitivityAt (terminalPredicate d T A) x ≤ 2 ⋅ (d + 2) ⋅ M ^ d) ∧
      (∀ x, terminalPredicate d T A x = true →
        sensitivityAt (terminalPredicate d T A) x ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1)), as desired
    := ⟨‹∀ x, terminalPredicate d T A x = false →
      sensitivityAt (terminalPredicate d T A) x ≤ 2 ⋅ (d + 2) ⋅ M ^ d›, this⟩

def finalBoolean {M r : ℕ} (d : ℕ) (T : RegularTournament M)
    (A : GoodLabeling T.toTournament r) : (Fin M × ConstructionCoordinates d M r d → Bool) → Bool :=
  orCopies (K := Fin M) (terminalPredicate d T A)

Lemma finalBoolean_zero
  Let M, r ∈ ℕ.
  Let d ∈ ℕ.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Suppose 0 < r.
  Then finalBoolean d T A (fun _ ↦ false) = false.
Proof
  By terminalPredicate_zero, terminalPredicate d T A (fun _ ↦ false) = false
    := terminalPredicate_zero (d := d) (T := T) (A := A) ‹0 < r›
  By orCopies_zero,
      finalBoolean d T A (fun _ ↦ false) = false, as desired
    := orCopies_zero (f := terminalPredicate d T A) this

Lemma finalBoolean_sensitivity
  Let M, r ∈ ℕ.
  Let d ∈ ℕ.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Suppose 0 < M.
  Suppose 0 < r.
  Suppose ((max r 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2.
  Then sensitivity (finalBoolean d T A) ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1).
Proof
  By terminalPredicate_sensitivityAt,
      (∀ x, terminalPredicate d T A x = false →
        sensitivityAt (terminalPredicate d T A) x ≤ 2 ⋅ (d + 2) ⋅ M ^ d) ∧
      (∀ x, terminalPredicate d T A x = true →
        sensitivityAt (terminalPredicate d T A) x ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1))
    := terminalPredicate_sensitivityAt (d := d) (T := T) (A := A) ‹0 < M› ‹0 < r›
      ‹((max r 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2›
  By sensitivity_orCopies_le, sensitivity (finalBoolean d T A) ≤
      max (Fintype.card (Fin M) ⋅ (2 ⋅ (d + 2) ⋅ M ^ d)) (2 ⋅ (d + 2) ⋅ M ^ (d + 1))
    := sensitivity_orCopies_le (K := Fin M) (f := terminalPredicate d T A)
      (S₀ := 2 ⋅ (d + 2) ⋅ M ^ d) (S₁ := 2 ⋅ (d + 2) ⋅ M ^ (d + 1)) this.1 this.2
  By card_fin, sensitivity (finalBoolean d T A) ≤
      max (M ⋅ (2 ⋅ (d + 2) ⋅ M ^ d)) (2 ⋅ (d + 2) ⋅ M ^ (d + 1))
    := by rw [card_fin] at this; exact this
  Note M ⋅ (2 ⋅ (d + 2) ⋅ M ^ d) = 2 ⋅ (d + 2) ⋅ M ^ (d + 1)
    := by rw [Arta.Almanac.Naturals.power_succ]; ring
  Hence sensitivity (finalBoolean d T A) ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1), as
      desired
    := by omega

Lemma finalBoolean_blockSensitivity
  Let M, r ∈ ℕ.
  Let d ∈ ℕ.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Suppose 0 < r.
  Then M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt (finalBoolean d T A) (fun _ ↦ false).
Proof
  By terminalPredicate_zero, terminalPredicate d T A (fun _ ↦ false) = false
    := terminalPredicate_zero (d := d) (T := T) (A := A) ‹0 < r›
  By blockSensitivityAt_orCopies_zero,
      Fintype.card (Fin M) ⋅ blockSensitivityAt (terminalPredicate d T A) (fun _ ↦ false) ≤
        blockSensitivityAt (finalBoolean d T A) (fun _ ↦ false)
    := blockSensitivityAt_orCopies_zero (K := Fin M) (f := terminalPredicate d T A) this
  By card_fin, M ⋅ blockSensitivityAt (terminalPredicate d T A) (fun _ ↦ false) ≤
      blockSensitivityAt (finalBoolean d T A) (fun _ ↦ false)
    := by rw [card_fin] at this; exact this
  By terminalPredicate_blockSensitivity,
      M ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt (terminalPredicate d T A) (fun _ ↦ false)
    := terminalPredicate_blockSensitivity (d := d) (T := T) (A := A) ‹0 < r›
  Because M ⋅ blockSensitivityAt (terminalPredicate d T A) (fun _ ↦ false) ≤ blockSensitivityAt (finalBoolean d T A)
      (fun _ ↦ false), M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤
      blockSensitivityAt (finalBoolean d T A) (fun _ ↦ false), as desired
    := by nlinarith [Nat.mul_le_mul_left M this]

def constructionDimension (d M r : ℕ) : ℕ :=
  (d + 2) * M ^ 2 * ((2 * M ^ 2 + 1) * r) ^ d

Lemma final_coordinates_card
  Let d, M, r ∈ ℕ.
  Then Fintype.card (Fin M × ConstructionCoordinates d M r d) = constructionDimension d M r.
Proof
  By card_product_type, card_fin and tower_coordinates_card,
      Fintype.card (Fin M × ConstructionCoordinates d M r d) =
        M ⋅ (((2 ⋅ M ^ 2 + 1) ⋅ r) ^ d ⋅ (M ⋅ (d + 2)))
    := by rw [card_product_type, card_fin, tower_coordinates_card, card_product_type, card_fin, card_fin]
  Hence Fintype.card (Fin M × ConstructionCoordinates d M r d) = constructionDimension d M r,
      as desired
    := by rw [this, constructionDimension]; ring

def finalWitness {M r : ℕ} (d : ℕ) (T : RegularTournament M)
    (A : GoodLabeling T.toTournament r) : (Fin (constructionDimension d M r) → Bool) → Bool :=
  reindex (Fintype.equivFinOfCardEq (final_coordinates_card d M r)) (finalBoolean d T A)

Lemma finalWitness_zero
  Let M, r ∈ ℕ.
  Let d ∈ ℕ.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Suppose 0 < r.
  Then finalWitness d T A (fun _ ↦ false) = false.
Proof
  By finalBoolean_zero, finalWitness d T A (fun _ ↦ false) = false, as desired
    := finalBoolean_zero (d := d) (T := T) (A := A) ‹0 < r›

Lemma finalWitness_sensitivity
  Let M, r ∈ ℕ.
  Let d ∈ ℕ.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Suppose 0 < M.
  Suppose 0 < r.
  Suppose ((max r 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2.
  Then sensitivity (finalWitness d T A) ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1).
Proof
  By sensitivity_reindex and finalBoolean_sensitivity,
      sensitivity (finalWitness d T A) ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1), as desired
    := by
      rw [finalWitness, sensitivity_reindex]
      exact finalBoolean_sensitivity (d := d) (T := T) (A := A) ‹0 < M› ‹0 < r›
        ‹((max r 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2›

Lemma finalWitness_blockSensitivity
  Let M, r ∈ ℕ.
  Let d ∈ ℕ.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Suppose 0 < r.
  Then M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt (finalWitness d T A) (fun _ ↦ false).
Proof
  By blockSensitivityAt_reindex and finalBoolean_blockSensitivity,
      M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤
        blockSensitivityAt (finalWitness d T A) (fun _ ↦ false), as desired
    := by
      rw [finalWitness, blockSensitivityAt_reindex]
      exact finalBoolean_blockSensitivity (d := d) (T := T) (A := A) ‹0 < r›

Lemma constructionDimension_pos
  Let d, M, r ∈ ℕ.
  Suppose 0 < M.
  Suppose 0 < r.
  Then 0 < constructionDimension d M r.
Proof
  Note 0 < d + 2
    := by omega
  Note 0 < (d + 2) ⋅ M ^ 2
    := Nat.mul_pos this (by positivity)
  Then 0 < constructionDimension d M r, as desired
    := by unfold constructionDimension; exact Nat.mul_pos this (by positivity)

end Paper320

end

end OAI
