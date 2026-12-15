-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.Labeling
import Corpus.OpenAIMath.F132Support.InitialPredicates
import Corpus.OpenAIMath.F132Support.Tower
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.IntegerArithmetic
import ArtaReader.Almanac.LeanLibrary.Nat

open scoped Arta.Almanac.Functions

namespace Corpus.OpenAIMath.F132

open OAI.Paper320
open Arta.Almanac.FiniteSets

arta_book

Lemma 2.1 labelling (edge labelling)
  Let M ∈ ℕ.
  Suppose 3 ≤ M.
  Let T : RegularTournament M.
  Then Nonempty (GoodLabeling T.toTournament (Nat.ceil (Real.sqrt M))).
Proof
  By le_ceil_sqrt_sq, M ≤ (Nat.ceil (Real.sqrt M)) ^ 2
    := le_ceil_sqrt_sq M
  By goodLabeling_exists, Nonempty (GoodLabeling T.toTournament (Nat.ceil (Real.sqrt M))), as desired
    := goodLabeling_exists (M := M) (r := Nat.ceil (Real.sqrt M)) ‹3 ≤ M› this T.toTournament

Definition predicate_count
  Let d, ℓ ∈ ℕ.
  Define H d ℓ = if ℓ ≤ d then d + 1 - ℓ else 0.

Definition level_predicates
  Let d, M, r, ℓ ∈ ℕ and T : RegularTournament M and A : GoodLabeling T.toTournament r.
  Define P d ℓ A = towerFamily T.toTournament A.label
    (baseExtension (d + 1) (initialFamily d M)) ℓ (H d ℓ).

Definition sensitivity_profile
  Let d, M, r, ℓ ∈ ℕ and T : RegularTournament M and A : GoodLabeling T.toTournament r and b ∈ Bool.
  Define S d ℓ A b = sideSensitivity (P d ℓ A) b.

Definition joint_profile
  Let d, M, r, ℓ ∈ ℕ and T : RegularTournament M and A : GoodLabeling T.toTournament r and b ∈ Bool.
  Define J d ℓ A b = jointSensitivity (P d ℓ A) b.

Lemma 2.2 base_profiles (initial sensitivity profiles)
  Let d, M ∈ ℕ.
  Suppose 1 ≤ d and 3 ≤ M.
  Then sideSensitivity (initialFamily d M) false ≤ d + 2 ∧
    sideSensitivity (initialFamily d M) true ≤ (d + 2) ⋅ M ∧
    jointSensitivity (initialFamily d M) false = 0 ∧
    jointSensitivity (initialFamily d M) true = 0.
Proof
  By initialFamily_side_zero, sideSensitivity (initialFamily d M) false ≤ d + 2
    := initialFamily_side_zero (d := d) (M := M)
  By initialFamily_side_one, sideSensitivity (initialFamily d M) true ≤ (d + 2) ⋅ M
    := initialFamily_side_one (d := d) (M := M)
  By initialFamily_joint, jointSensitivity (initialFamily d M) false = 0 ∧
      jointSensitivity (initialFamily d M) true = 0
    := ⟨initialFamily_joint (d := d) (M := M) false, initialFamily_joint (d := d) (M := M) true⟩
  Thus sideSensitivity (initialFamily d M) false ≤ d + 2 ∧
      sideSensitivity (initialFamily d M) true ≤ (d + 2) ⋅ M ∧
      jointSensitivity (initialFamily d M) false = 0 ∧
      jointSensitivity (initialFamily d M) true = 0, as desired
    := ⟨‹sideSensitivity (initialFamily d M) false ≤ d + 2›,
      ‹sideSensitivity (initialFamily d M) true ≤ (d + 2) ⋅ M›, this⟩

Lemma 2.3 disjoint_blocks (disjoint blocks at zero)
  Let d, M ∈ ℕ.
  Suppose 1 ≤ d and 3 ≤ M.
  Let T : RegularTournament M and A : GoodLabeling T.toTournament (Nat.ceil (Real.sqrt M)).
  Let ℓ ∈ ℕ.
  Suppose ℓ ≤ d.
  Then (∀ q, P d ℓ A q (fun _ ↦ false) = false) ∧
    ∃ B : Fin (M ⋅ (2 ⋅ M ^ 2 + 1) ^ ℓ) →
      Finset (TowerCoordinates (2 ⋅ M ^ 2 + 1) (Nat.ceil (Real.sqrt M))
        (Fin M × Fin (d + 2)) ℓ),
      (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
      (∀ i, (B i) is nonempty ∧ (B i).card = (d + 2) ⋅ (Nat.ceil (Real.sqrt M)) ^ ℓ) ∧
      ∀ i q, P d ℓ A q (flip (fun _ ↦ false) (B i)) = true.
Proof
  By le_ceil_sqrt_sq, M ≤ (Nat.ceil (Real.sqrt M)) ^ 2
    := le_ceil_sqrt_sq M
  Note 0 < Nat.ceil (Real.sqrt M), and call this positiveLabels
    := by nlinarith
  Note H d ℓ + ℓ = d + 1, and call this totalHeight
    := by unfold H; rw [ite_eq_left ‹ℓ ≤ d›]; omega
  By initialFamily_zero, baseExtension_same and totalHeight,
      ∀ q, baseExtension (d + 1) (initialFamily d M) (H d ℓ + ℓ) q
        (fun _ ↦ false) = false, and call this baseZero
    := by rw [totalHeight, baseExtension_same]; exact initialFamily_zero (d := d) (M := M)
  By initialFamily_baseBlock, baseExtension_same and totalHeight,
      ∀ b q, baseExtension (d + 1) (initialFamily d M) (H d ℓ + ℓ) q
        (flip (fun _ ↦ false) (baseBlock b)) = true, and call this baseBlocks
    := by rw [totalHeight, baseExtension_same]; exact fun b q ↦ initialFamily_baseBlock (d := d) (M := M) (q := q) (j := b)
  By towerFamily_zero, baseZero and positiveLabels,
      ∀ q, P d ℓ A q (fun _ ↦ false) = false
    := towerFamily_zero (T := T.toTournament) (label := A.label)
      (base := baseExtension (d + 1) (initialFamily d M)) (n := ℓ) (H := H d ℓ) positiveLabels baseZero
  By towerFamily_blocks, baseZero, baseBlocks and positiveLabels,
      ∀ b q, P d ℓ A q (flip (fun _ ↦ false)
        (towerBlocks (r := Nat.ceil (Real.sqrt M)) (baseBlock (L := d + 2)) ℓ b)) = true
    := towerFamily_blocks (T := T.toTournament) (label := A.label)
      (base := baseExtension (d + 1) (initialFamily d M)) (blocks := baseBlock (L := d + 2))
      (n := ℓ) (H := H d ℓ) positiveLabels baseZero ‹∀ b q, baseExtension (d + 1) (initialFamily d M) (H d ℓ + ℓ) q (flip (fun _ ↦ false) (baseBlock b)) = true›
  By tower_block_index_card and card_fin,
      Fintype.card (TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) ℓ) = M ⋅ (2 ⋅ M ^ 2 + 1) ^ ℓ
    := by rw [tower_block_index_card, card_fin]; ring
  Choose (e : Fin (M ⋅ (2 ⋅ M ^ 2 + 1) ^ ℓ) ≃ TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) ℓ)
      such that e is injective using equiv_injective
    := ⟨(Fintype.equivFinOfCardEq ‹Fintype.card (TowerBlockIndex (2 ⋅ M ^ 2 + 1) (Fin M) ℓ) = M ⋅ (2 ⋅ M ^ 2 + 1) ^ ℓ›).symm, equiv_injective _⟩
  Let B = fun i ↦ towerBlocks (r := Nat.ceil (Real.sqrt M))
    (baseBlock (L := d + 2)) ℓ (e i)
  We claim that Pairwise fun i j ↦ Disjoint (B i) (B j)
    Let i, j ∈ Fin (M ⋅ (2 ⋅ M ^ 2 + 1) ^ ℓ)
    Suppose i ≠ j
    We claim that e i ≠ e j
      Suppose e i = e j
      Because e is injective, i = j, a contradiction
        := ‹Function.Injective e› this
    By baseBlock_disjoint, Pairwise fun a b : Fin M ↦ Disjoint (baseBlock (L := d + 2) a) (baseBlock b)
      := baseBlock_disjoint (M := M) (L := d + 2)
    By this and towerBlocks_pairwise, Disjoint (B i) (B j), as desired
      := towerBlocks_pairwise (k := 2 ⋅ M ^ 2 + 1) (r := Nat.ceil (Real.sqrt M))
        (blocks := baseBlock (L := d + 2)) (n := ℓ) this ‹e i ≠ e j›
  Note 0 < d + 2
    := by omega
  We claim that ∀ i, (B i) is nonempty ∧
      (B i).card = (d + 2) ⋅ (Nat.ceil (Real.sqrt M)) ^ ℓ
    Let i ∈ Fin (M ⋅ (2 ⋅ M ^ 2 + 1) ^ ℓ)
    Because 0 < d + 2, ∀ j : Fin M, (baseBlock (L := d + 2) j) is nonempty using baseBlock_nonempty
      := baseBlock_nonempty ‹0 < d + 2›
    By this, towerBlocks_nonempty and positiveLabels, (B i) is nonempty
      := towerBlocks_nonempty (blocks := baseBlock (L := d + 2)) (n := ℓ) (b := e i) positiveLabels
        this
    By baseBlock_card and towerBlocks_card,
        (B i).card = (Nat.ceil (Real.sqrt M)) ^ ℓ ⋅ (d + 2)
      := towerBlocks_card (r := Nat.ceil (Real.sqrt M)) (blocks := baseBlock (L := d + 2)) (L := d + 2) (n := ℓ) (b := e i)
        (fun j ↦ baseBlock_card (L := d + 2) (j := j))
    Hence (B i).card = (d + 2) ⋅ (Nat.ceil (Real.sqrt M)) ^ ℓ
      := by rw [this]; ring
    Then (B i) is nonempty ∧ (B i).card = (d + 2) ⋅ (Nat.ceil (Real.sqrt M)) ^ ℓ,
        as desired
      := ⟨‹(B i).Nonempty›, this⟩
  We claim that ∀ i q, P d ℓ A q (flip (fun _ ↦ false) (B i)) = true
    Let i ∈ Fin (M ⋅ (2 ⋅ M ^ 2 + 1) ^ ℓ)
    Let q ∈ Fin (H d ℓ)
    Because ∀ b q, P d ℓ A q (flip (fun _ ↦ false)
        (towerBlocks (r := Nat.ceil (Real.sqrt M)) (baseBlock (L := d + 2)) ℓ b)) = true,
        P d ℓ A q (flip (fun _ ↦ false) (B i)) = true, as desired
      := (‹∀ b q, P d ℓ A q (flip (fun _ ↦ false)
        (towerBlocks (r := Nat.ceil (Real.sqrt M)) (baseBlock (L := d + 2)) ℓ b)) = true›) (e i) q
  Hence (∀ q, P d ℓ A q (fun _ ↦ false) = false) ∧
      ∃ B : Fin (M ⋅ (2 ⋅ M ^ 2 + 1) ^ ℓ) →
        Finset (TowerCoordinates (2 ⋅ M ^ 2 + 1) (Nat.ceil (Real.sqrt M))
          (Fin M × Fin (d + 2)) ℓ),
        (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
        (∀ i, (B i) is nonempty ∧ (B i).card = (d + 2) ⋅ (Nat.ceil (Real.sqrt M)) ^ ℓ) ∧
        ∀ i q, P d ℓ A q (flip (fun _ ↦ false) (B i)) = true, as desired
    := ⟨‹∀ q, P d ℓ A q (fun _ ↦ false) = false›, B, ‹Pairwise fun i j ↦ Disjoint (B i) (B j)›, ‹∀ i, (B i).Nonempty ∧ (B i).card = (d + 2) ⋅ (Nat.ceil (Real.sqrt M)) ^ ℓ›, this⟩

end Corpus.OpenAIMath.F132
