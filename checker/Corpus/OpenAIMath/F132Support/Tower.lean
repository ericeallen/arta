-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.Recursive

import ArtaReader

namespace OAI


attribute [local phrase "X is a set"] Arta.Almanac.Sets.IsSet

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets

def TowerCoordinates (k r : ℕ) (I : Type) : ℕ → Type
  | 0 => I
  | n + 1 => (Fin k × Fin r) × TowerCoordinates k r I n

instance towerCoordinatesFintype (k r : ℕ) (I : Type) [Fintype I] :
    (n : ℕ) → Fintype (TowerCoordinates k r I n)
  | 0 => (inferInstance : Fintype I)
  | n + 1 => by
    letI := towerCoordinatesFintype k r I n
    exact (inferInstance : Fintype ((Fin k × Fin r) × TowerCoordinates k r I n))

def TowerBlockIndex (k : ℕ) (K : Type) : ℕ → Type
  | 0 => K
  | n + 1 => Fin k × TowerBlockIndex k K n

instance towerBlockIndexFintype (k : ℕ) (K : Type) [Fintype K] :
    (n : ℕ) → Fintype (TowerBlockIndex k K n)
  | 0 => (inferInstance : Fintype K)
  | n + 1 => by
    letI := towerBlockIndexFintype k K n
    exact (inferInstance : Fintype (Fin k × TowerBlockIndex k K n))

def towerFamily {k r : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (base : (H : ℕ) → Fin H → (I → Bool) → Bool) :
    (n H : ℕ) → Fin H → (TowerCoordinates k r I n → Bool) → Bool
  | 0, H => base H
  | n + 1, H => recursiveFamily T label (towerFamily T label base n (H + 1))

def towerBlocks {k r : ℕ} {I K : Type} (blocks : K → Finset I) :
    (n : ℕ) → TowerBlockIndex k K n → Finset (TowerCoordinates k r I n)
  | 0, b => blocks b
  | n + 1, b => rowLift b.1 (towerBlocks blocks n b.2)

def baseExtension {I : Type} (D : ℕ) (F : Fin D → (I → Bool) → Bool)
    (H : ℕ) (q : Fin H) (x : I → Bool) : Bool :=
  if he : H = D then F (Fin.cast he q) x else false

Lemma baseExtension_same
  Let I be a set.
  Let D ∈ ℕ.
  Let F : Fin D → (I → Bool) → Bool.
  Then baseExtension D F D = F.
Proof
  By extensionality, it suffices to show that ∀ q x, baseExtension D F D q x = F q x
  Let q ∈ Fin D
  Let x : I → Bool
  Then baseExtension D F D q x = F q x, as desired
    := by simp [baseExtension]

Lemma tower_coordinates_card
  Let k, r ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let n ∈ ℕ.
  Then Fintype.card (TowerCoordinates k r I n) = (k ⋅ r) ^ n ⋅ Fintype.card I.
Proof
  We use induction on n
  Case 0
    We have Fintype.card (TowerCoordinates k r I 0) = Fintype.card I
      := rfl
    Hence Fintype.card (TowerCoordinates k r I 0) = (k ⋅ r) ^ 0 ⋅ Fintype.card I, as desired
      := by rw [this]; norm_num
  Case m + 1
    By recursive_coordinates_card, Fintype.card (TowerCoordinates k r I (m + 1)) =
        k ⋅ r ⋅ Fintype.card (TowerCoordinates k r I m)
      := recursive_coordinates_card (k := k) (r := r) (I := TowerCoordinates k r I m)
    By the induction hypothesis for m,
        Fintype.card (TowerCoordinates k r I m) = (k ⋅ r) ^ m ⋅ Fintype.card I
      := ihm
    Hence Fintype.card (TowerCoordinates k r I (m + 1)) =
        (k ⋅ r) ^ (m + 1) ⋅ Fintype.card I, as desired
      := by rw [‹Fintype.card (TowerCoordinates k r I (m + 1)) = _›, this, Arta.Almanac.Naturals.power_succ]; ring

Lemma tower_block_index_card
  Let k ∈ ℕ.
  Let K be a set.
  Suppose Fintype K.
  Let n ∈ ℕ.
  Then Fintype.card (TowerBlockIndex k K n) = k ^ n ⋅ Fintype.card K.
Proof
  We use induction on n
  Case 0
    We have Fintype.card (TowerBlockIndex k K 0) = Fintype.card K
      := rfl
    Hence Fintype.card (TowerBlockIndex k K 0) = k ^ 0 ⋅ Fintype.card K, as desired
      := by rw [this]; norm_num
  Case m + 1
    By card_product_type, Fintype.card (TowerBlockIndex k K (m + 1)) =
        Fintype.card (Fin k) ⋅ Fintype.card (TowerBlockIndex k K m)
      := card_product_type (X := Fin k) (Y := TowerBlockIndex k K m)
    By card_fin, Fintype.card (TowerBlockIndex k K (m + 1)) =
        k ⋅ Fintype.card (TowerBlockIndex k K m)
      := by rw [this, card_fin]
    By the induction hypothesis for m,
        Fintype.card (TowerBlockIndex k K m) = k ^ m ⋅ Fintype.card K
      := ihm
    Hence Fintype.card (TowerBlockIndex k K (m + 1)) = k ^ (m + 1) ⋅ Fintype.card K, as desired
      := by rw [‹Fintype.card (TowerBlockIndex k K (m + 1)) = _›, this, Arta.Almanac.Naturals.power_succ]; ring

Lemma towerBlocks_card
  Let k, r ∈ ℕ.
  Let I be a set.
  Let K be a set.
  Let blocks : K → Finset I.
  Let L ∈ ℕ.
  Suppose ∀ b, (blocks b).card = L.
  Let n ∈ ℕ.
  Let b : TowerBlockIndex k K n.
  Then (towerBlocks (r := r) blocks n b).card = r ^ n ⋅ L.
Proof
  We use induction on n, for every b
  Case 0
    We have (towerBlocks (r := r) blocks 0 b).card = L
      := ‹∀ b, (blocks b).card = L› b
    Hence (towerBlocks (r := r) blocks 0 b).card = r ^ 0 ⋅ L, as desired
      := by rw [this]; norm_num
  Case m + 1
    By rowLift_card, (towerBlocks (r := r) blocks (m + 1) b).card =
        r ⋅ (towerBlocks (k := k) (r := r) blocks m b.2).card
      := rowLift_card (r := r) (i := b.1) (B := towerBlocks blocks m b.2)
    By the induction hypothesis for m,
        (towerBlocks (k := k) (r := r) blocks m b.2).card = r ^ m ⋅ L
      := ihm (b := b.2)
    Hence (towerBlocks (r := r) blocks (m + 1) b).card = r ^ (m + 1) ⋅ L, as desired
      := by rw [‹(towerBlocks (r := r) blocks (m + 1) b).card = _›, this, Arta.Almanac.Naturals.power_succ]; ring

Lemma towerBlocks_nonempty
  Let k, r ∈ ℕ.
  Let I be a set.
  Let K be a set.
  Let blocks : K → Finset I.
  Suppose 0 < r.
  Suppose ∀ b, (blocks b) is nonempty.
  Let n ∈ ℕ.
  Let b : TowerBlockIndex k K n.
  Then (towerBlocks (r := r) blocks n b) is nonempty.
Proof
  We use induction on n, for every b
  Case 0
    Then (towerBlocks (r := r) blocks 0 b) is nonempty, as desired
      := ‹∀ b, (blocks b).Nonempty› b
  Case m + 1
    By the induction hypothesis for m,
        (towerBlocks (k := k) (r := r) blocks m b.2) is nonempty
      := ihm (b := b.2)
    By rowLift_nonempty, (towerBlocks (r := r) blocks (m + 1) b) is nonempty, as desired
      := rowLift_nonempty (i := b.1) (B := _) ‹0 < r› this

Lemma towerBlocks_pairwise
  Let k, r ∈ ℕ.
  Let I be a set.
  Let K be a set.
  Let blocks : K → Finset I.
  Suppose Pairwise fun a b ↦ Disjoint (blocks a) (blocks b).
  Let n ∈ ℕ.
  Then Pairwise fun a b ↦ Disjoint (towerBlocks (k := k) (r := r) blocks n a) (towerBlocks blocks n b).
Proof
  Let disjointBase = fun a b ↦ Disjoint (blocks a) (blocks b)
  We use induction on n
  Case 0
    Then Pairwise disjointBase, as desired
      := ‹Pairwise disjointBase›
  Case m + 1
    By the induction hypothesis for m, Pairwise fun a b ↦ Disjoint
        (towerBlocks (k := k) (r := r) blocks m a) (towerBlocks blocks m b)
      := ihm
    By rowLift_family_disjoint, Pairwise fun a b ↦ Disjoint
        (towerBlocks (k := k) (r := r) blocks (m + 1) a)
        (towerBlocks blocks (m + 1) b), as desired
      := rowLift_family_disjoint (k := k) (r := r) (blocks := towerBlocks blocks m) this

Lemma towerFamily_nested
  Let k, r ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let base : (H : ℕ) → Fin H → (I → Bool) → Bool.
  Let n, H ∈ ℕ.
  Suppose NestedFamily (base (H + n)).
  Then NestedFamily (towerFamily T label base n H).
Proof
  We use induction on n, for every H
  Case 0
    Then NestedFamily (towerFamily T label base 0 H), as desired
      := ‹NestedFamily (base (H + 0))›
  Case m + 1
    Note (H + 1) + m = H + (m + 1)
      := by omega
    By the induction hypothesis for m, NestedFamily (towerFamily T label base m (H + 1))
      := ihm (H := H + 1) (by rw [‹(H + 1) + m = H + (m + 1)›]; exact ‹NestedFamily (base (H + (m + 1)))›)
    By recursiveFamily_nested, NestedFamily (towerFamily T label base (m + 1) H), as desired
      := recursiveFamily_nested (T := T) (label := label) (F := _) this

Lemma towerFamily_zero
  Let k, r ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let base : (H : ℕ) → Fin H → (I → Bool) → Bool.
  Suppose 0 < r.
  Let n, H ∈ ℕ.
  Suppose ∀ q, base (H + n) q (fun _ ↦ false) = false.
  Then ∀ q, towerFamily T label base n H q (fun _ ↦ false) = false.
Proof
  We use induction on n, for every H
  Case 0
    Then ∀ q, towerFamily T label base 0 H q (fun _ ↦ false) = false, as desired
      := ‹∀ q, base (H + 0) q (fun _ ↦ false) = false›
  Case m + 1
    Note (H + 1) + m = H + (m + 1)
      := by omega
    By the induction hypothesis for m, ∀ q, towerFamily T label base m (H + 1) q (fun _ ↦ false) = false
      := ihm (H := H + 1) (by rw [‹(H + 1) + m = H + (m + 1)›]; exact ‹∀ q, base (H + (m + 1)) q (fun _ ↦ false) = false›)
    By recursiveFamily_zero,
        ∀ q, towerFamily T label base (m + 1) H q (fun _ ↦ false) = false, as desired
      := recursiveFamily_zero (T := T) (label := label) (F := _) ‹0 < r› this

Lemma towerFamily_blocks
  Let k, r ∈ ℕ.
  Let I be a set.
  Let K be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let base : (H : ℕ) → Fin H → (I → Bool) → Bool.
  Let blocks : K → Finset I.
  Suppose 0 < r.
  Let n, H ∈ ℕ.
  Suppose ∀ q, base (H + n) q (fun _ ↦ false) = false.
  Suppose ∀ b q, base (H + n) q (flip (fun _ ↦ false) (blocks b)) = true.
  Then ∀ b q, towerFamily T label base n H q
        (flip (fun _ ↦ false) (towerBlocks blocks n b)) = true.
Proof
  We use induction on n, for every H
  Case 0
    Then ∀ b q, towerFamily T label base 0 H q
        (flip (fun _ ↦ false) (towerBlocks blocks 0 b)) = true, as desired
      := ‹∀ b q, base (H + 0) q (flip (fun _ ↦ false) (blocks b)) = true›
  Case m + 1
    Note (H + 1) + m = H + (m + 1), and call this height
      := by omega
    By height, ∀ q, base ((H + 1) + m) q (fun _ ↦ false) = false, and call this baseZero
      := by rw [height]; exact ‹∀ q, base (H + (m + 1)) q (fun _ ↦ false) = false›
    By height, baseZero and the induction hypothesis for m,
        ∀ b q, towerFamily T label base m (H + 1) q
        (flip (fun _ ↦ false) (towerBlocks blocks m b)) = true
      := ihm (H := H + 1) baseZero (by rw [height]; exact
        ‹∀ b q, base (H + (m + 1)) q (flip (fun _ ↦ false) (blocks b)) = true›)
    By towerFamily_zero and baseZero, ∀ q, towerFamily T label base m (H + 1) q (fun _ ↦ false) = false
      := towerFamily_zero (T := T) (label := label) (base := base) (n := m) (H := H + 1) ‹0 < r› baseZero
    Let b ∈ TowerBlockIndex k K (m + 1)
    Let q ∈ Fin H
    Because ∀ b q, towerFamily T label base m (H + 1) q (flip (fun _ ↦ false) (towerBlocks blocks m b)) = true, ∀ q',
        towerFamily T label base m (H + 1) q'
        (flip (fun _ ↦ false) (towerBlocks blocks m b.2)) = true
      := ‹∀ b q, towerFamily T label base m (H + 1) q (flip (fun _ ↦ false) (towerBlocks blocks m b)) = true› b.2
    Because ∀ q, towerFamily T label base m (H + 1) q (fun _ ↦ false) = false, towerFamily T label base (m + 1) H q
          (flip (fun _ ↦ false) (towerBlocks blocks (m + 1) b)) = true, as desired using recursiveFamily_rowLift
      := recursiveFamily_rowLift (T := T) (label := label) (F := _)
        (B := towerBlocks blocks m b.2) (i := b.1) (q := q) ‹∀ q, towerFamily T label base m (H + 1) q (fun _ ↦ false) = false› this

end Paper320

end

end OAI
