-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.Tower
import Corpus.OpenAIMath.F132Support.RecursiveChildren

import ArtaReader

open scoped Arta.Almanac.Functions

namespace OAI


attribute [local phrase "X is a set"] Arta.Almanac.Sets.IsSet

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums

def towerSide {k r : ℕ} {I : Type} [Fintype I] (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (base : (H : ℕ) → Fin H → (I → Bool) → Bool)
    (D n : ℕ) (b : Bool) : ℕ :=
  if n ≤ D then sideSensitivity (towerFamily T label base n (D - n)) b else 0

def towerJoint {k r : ℕ} {I : Type} [Fintype I] (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (base : (H : ℕ) → Fin H → (I → Bool) → Bool)
    (D n : ℕ) (b : Bool) : ℕ :=
  if n ≤ D then jointSensitivity (towerFamily T label base n (D - n)) b else 0

Lemma towerSide_zero
  Let k, r ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let base : (H : ℕ) → Fin H → (I → Bool) → Bool.
  Let D ∈ ℕ.
  Let b ∈ Bool.
  Then towerSide T label base D 0 b = sideSensitivity (base D) b.
Proof
  By the definitions of towerSide and towerFamily, towerSide T label base D 0 b = sideSensitivity (base D) b, as desired
    := by simp only [towerSide, Nat.zero_le, ↓reduceIte, Nat.sub_zero, towerFamily]; exact rfl

Lemma towerJoint_zero
  Let k, r ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let base : (H : ℕ) → Fin H → (I → Bool) → Bool.
  Let D ∈ ℕ.
  Let b ∈ Bool.
  Then towerJoint T label base D 0 b = jointSensitivity (base D) b.
Proof
  By the definitions of towerJoint and towerFamily, towerJoint T label base D 0 b = jointSensitivity (base D) b, as desired
    := by simp only [towerJoint, Nat.zero_le, ↓reduceIte, Nat.sub_zero, towerFamily]; exact rfl

Lemma tower_four_recurrences
  Let M, r ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Let base : (H : ℕ) → Fin H → (I → Bool) → Bool.
  Let D, n ∈ ℕ.
  Suppose n < D.
  Suppose 0 < r.
  Suppose NestedFamily (base D).
  Then (towerSide T.toTournament A.label base D (n + 1) true ≤
        M ^ 2 ⋅ towerSide T.toTournament A.label base D n false +
        r ⋅ towerSide T.toTournament A.label base D n true) ∧
      (towerJoint T.toTournament A.label base D (n + 1) true ≤
        M ^ 2 ⋅ towerJoint T.toTournament A.label base D n false +
        r ⋅ towerSide T.toTournament A.label base D n true) ∧
      (towerSide T.toTournament A.label base D (n + 1) false ≤
        16 ⋅ towerSide T.toTournament A.label base D n false +
        towerSide T.toTournament A.label base D n true +
        3 ⋅ towerJoint T.toTournament A.label base D n true) ∧
      (towerJoint T.toTournament A.label base D (n + 1) false ≤
        16 ⋅ towerSide T.toTournament A.label base D n false +
        3 ⋅ towerJoint T.toTournament A.label base D n true).
Proof
  Note n ≤ D
    := by omega
  Note n + 1 ≤ D
    := by omega
  Note (D - (n + 1) + 1) + n = D
    := by omega
  Note D - (n + 1) + 1 = D - n
    := by omega
  Let F = towerFamily T.toTournament A.label base n (D - (n + 1) + 1)
  Because (D - (n + 1) + 1) + n = D, NestedFamily F using towerFamily_nested
    := towerFamily_nested (T := T.toTournament) (label := A.label) (base := base)
      (n := n) (H := D - (n + 1) + 1)
      (by rw [‹(D - (n + 1) + 1) + n = D›]; exact ‹NestedFamily (base D)›)
  By recursive_four_recurrences,
      (sideSensitivity (recursiveFamily T.toTournament A.label F) true ≤
        M ^ 2 ⋅ sideSensitivity F false + r ⋅ sideSensitivity F true) ∧
      (jointSensitivity (recursiveFamily T.toTournament A.label F) true ≤
        M ^ 2 ⋅ jointSensitivity F false + r ⋅ sideSensitivity F true) ∧
      (sideSensitivity (recursiveFamily T.toTournament A.label F) false ≤
        16 ⋅ sideSensitivity F false + sideSensitivity F true + 3 ⋅ jointSensitivity F true) ∧
      (jointSensitivity (recursiveFamily T.toTournament A.label F) false ≤
        16 ⋅ sideSensitivity F false + 3 ⋅ jointSensitivity F true)
    := recursive_four_recurrences (T := T) (A := A) (F := F) this ‹0 < r›
  Hence (towerSide T.toTournament A.label base D (n + 1) true ≤
        M ^ 2 ⋅ towerSide T.toTournament A.label base D n false +
        r ⋅ towerSide T.toTournament A.label base D n true) ∧
      (towerJoint T.toTournament A.label base D (n + 1) true ≤
        M ^ 2 ⋅ towerJoint T.toTournament A.label base D n false +
        r ⋅ towerSide T.toTournament A.label base D n true) ∧
      (towerSide T.toTournament A.label base D (n + 1) false ≤
        16 ⋅ towerSide T.toTournament A.label base D n false +
        towerSide T.toTournament A.label base D n true +
        3 ⋅ towerJoint T.toTournament A.label base D n true) ∧
      (towerJoint T.toTournament A.label base D (n + 1) false ≤
        16 ⋅ towerSide T.toTournament A.label base D n false +
        3 ⋅ towerJoint T.toTournament A.label base D n true), as desired
    := by
      simp only [towerSide, towerJoint, ite_eq_left ‹n ≤ D›, ite_eq_left ‹n + 1 ≤ D›, towerFamily]
      rw [← ‹D - (n + 1) + 1 = D - n›]
      exact ‹(sideSensitivity (recursiveFamily T.toTournament A.label F) true ≤ M ^ 2 ⋅ sideSensitivity F false + r ⋅ sideSensitivity F true) ∧ (jointSensitivity (recursiveFamily T.toTournament A.label F) true ≤ M ^ 2 ⋅ jointSensitivity F false + r ⋅ sideSensitivity F true) ∧ (sideSensitivity (recursiveFamily T.toTournament A.label F) false ≤ 16 ⋅ sideSensitivity F false + sideSensitivity F true + 3 ⋅ jointSensitivity F true) ∧ (jointSensitivity (recursiveFamily T.toTournament A.label F) false ≤ 16 ⋅ sideSensitivity F false + 3 ⋅ jointSensitivity F true)›

Lemma towerBlocks_family_card
  Let k, r ∈ ℕ.
  Let I be a set.
  Let K be a set.
  Suppose Fintype K.
  Let blocks : K → Finset I.
  Suppose 0 < r.
  Suppose ∀ b, (blocks b) is nonempty.
  Suppose Pairwise fun a b ↦ Disjoint (blocks a) (blocks b).
  Let n ∈ ℕ.
  Then (Finset.univ.image (towerBlocks (k := k) (r := r) blocks n)).card = k ^ n ⋅ Fintype.card K.
Proof
  Let disjointBase = fun a b ↦ Disjoint (blocks a) (blocks b)
  We have Pairwise disjointBase
    := ‹Pairwise disjointBase›
  By towerBlocks_nonempty, ∀ b, (towerBlocks (k := k) (r := r) blocks n b) is nonempty
    := towerBlocks_nonempty (blocks := blocks) (n := n) ‹0 < r› ‹∀ b, (blocks b).Nonempty›
  Because Pairwise disjointBase, Pairwise fun a b ↦ Disjoint
      (towerBlocks (k := k) (r := r) blocks n a) (towerBlocks blocks n b) using towerBlocks_pairwise
    := towerBlocks_pairwise (k := k) (r := r) (blocks := blocks) (n := n)
      ‹Pairwise disjointBase›
  We claim that (towerBlocks (k := k) (r := r) blocks n) is injective
    Let a, b ∈ TowerBlockIndex k K n
    Suppose towerBlocks (r := r) blocks n a = towerBlocks blocks n b
    Suppose for a contradiction that a ≠ b
    Because ∀ b, (towerBlocks (k := k) (r := r) blocks n b) is nonempty, choose i such that i ∈ towerBlocks (r := r) blocks n a
      := ‹∀ b, (towerBlocks (k := k) (r := r) blocks n b).Nonempty› a
    Because Pairwise fun a b ↦ Disjoint (towerBlocks (k := k) (r := r) blocks n a) (towerBlocks blocks n b), Disjoint
        (towerBlocks (r := r) blocks n a) (towerBlocks blocks n b)
      := ‹Pairwise fun a b ↦ Disjoint (towerBlocks (k := k) (r := r) blocks n a) (towerBlocks blocks n b)› ‹a ≠ b›
    By Arta.Almanac.FiniteSums.disjoint_iff, i ∉ towerBlocks (r := r) blocks n b
      := (Arta.Almanac.FiniteSums.disjoint_iff _ _).mp this i ‹i ∈ towerBlocks (r := r) blocks n a›
    But i ∈ towerBlocks (r := r) blocks n b, a contradiction
      := by rw [← ‹towerBlocks (r := r) blocks n a = towerBlocks blocks n b›]; exact
        ‹i ∈ towerBlocks (r := r) blocks n a›
  By card_image_injective and card_univ,
      (Finset.univ.image (towerBlocks (k := k) (r := r) blocks n)).card =
        Fintype.card (TowerBlockIndex k K n)
    := by rw [card_image_injective _ this, card_univ]
  By tower_block_index_card,
      (Finset.univ.image (towerBlocks (k := k) (r := r) blocks n)).card = k ^ n ⋅ Fintype.card K,
        as desired
    := by rw [this, tower_block_index_card (k := k) (n := n)]

end Paper320

end

end OAI
