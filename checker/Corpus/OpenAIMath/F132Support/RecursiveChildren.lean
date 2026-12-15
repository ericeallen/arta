-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.RecursiveDefinitions

import ArtaReader

open scoped Arta.Almanac.Functions

namespace OAI

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums

def rowChildren {k r : ℕ} (T : Tournament k) (label : Fin k → Fin k → Fin r)
    (i : Fin k) : Finset (Fin k × Fin r) :=
  Finset.univ.image (fun c : Fin r ↦ (i, c)) ∪
    (Finset.univ.filter (T.Adj i)).image (fun j ↦ (j, label i j))

Lemma rowChildren_disjoint
  Let k, r ∈ ℕ.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let i : Fin k.
  Then Disjoint (Finset.univ.image fun c : Fin r ↦ (i, c))
        ((Finset.univ.filter (T.Adj i)).image fun j ↦ (j, label i j)).
Proof
  It suffices to show that
      ∀ p ∈ Finset.univ.image (fun c : Fin r ↦ (i, c)),
        p ∉ (Finset.univ.filter (T.Adj i)).image (fun j ↦ (j, label i j))
    := (disjoint_iff _ _).mpr
  Let p ∈ Finset.univ.image (fun c : Fin r ↦ (i, c))
  Suppose p ∈ (Finset.univ.filter (T.Adj i)).image (fun j ↦ (j, label i j))
  By member_image, ∃ c : Fin r, c ∈ Finset.univ ∧ (i, c) = p
    := (member_image _ _ _).mp ‹p ∈ Finset.univ.image (fun c : Fin r ↦ (i, c))›
  By member_image, choose j such that j ∈ Finset.univ.filter (T.Adj i) ∧ (j, label i j) = p
    := (member_image _ _ _).mp ‹p ∈ (Finset.univ.filter (T.Adj i)).image (fun j ↦ (j, label i j))›
  Because ∃ c : Fin r, c ∈ Finset.univ ∧ (i, c) = p, p.1 = i
    := (congrArg Prod.fst ‹∃ c : Fin r, c ∈ Finset.univ ∧ (i, c) = p›.choose_spec.2).symm
  Hence j = i
    := by rw [← ‹p.1 = i›]; exact congrArg Prod.fst ‹j ∈ Finset.univ.filter (T.Adj i) ∧ (j, label i j) = p›.2
  Because j ∈ Finset.univ.filter (T.Adj i) ∧ (j, label i j) = p, T.Adj i j using member_filter
    := ((member_filter (S := _) (p := _) (x := _)).mp ‹j ∈ Finset.univ.filter (T.Adj i) ∧ (j, label i j) = p›.1).2
  By Tournament.loopless, ¬ T.Adj i i
    := T.loopless i
  Then T.Adj i i, a contradiction
    := (congrArg (T.Adj i) ‹j = i›).mp ‹T.Adj i j›

Lemma rowChildren_card
  Let k, r ∈ ℕ.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let i : Fin k.
  Then (rowChildren T label i).card = r + (Finset.univ.filter (T.Adj i)).card.
Proof
  We have (fun c : Fin r ↦ (i, c)) is injective
    := fun _ _ h ↦ congrArg Prod.snd h
  By card_image_injective and card_univ_fin,
      (Finset.univ.image (fun c : Fin r ↦ (i, c))).card = r
    := by rw [card_image_injective (s := _) (f := _) this, card_univ_fin]
  We have (fun j : Fin k ↦ (j, label i j)) is injective
    := fun _ _ h ↦ congrArg Prod.fst h
  By card_image_injective,
      ((Finset.univ.filter (T.Adj i)).image (fun j ↦ (j, label i j))).card =
        (Finset.univ.filter (T.Adj i)).card
    := card_image_injective (s := _) (f := _) this
  By rowChildren_disjoint and card_disjoint_union,
      (rowChildren T label i).card = r + (Finset.univ.filter (T.Adj i)).card, as desired
    := by
      rw [rowChildren, card_disjoint_union, ‹(Finset.univ.image (fun c : Fin r ↦ (i, c))).card = r›,
        this]
      exact rowChildren_disjoint T label i

Lemma regular_rowChildren_card
  Let M, r ∈ ℕ.
  Let T : RegularTournament M.
  Let label : Fin (2 ⋅ M ^ 2 + 1) → Fin (2 ⋅ M ^ 2 + 1) → Fin r.
  Let i : Fin (2 ⋅ M ^ 2 + 1).
  Then (rowChildren T.toTournament label i).card = r + M ^ 2.
Proof
  By rowChildren_card and RegularTournament.outdegree,
      (rowChildren T.toTournament label i).card = r + M ^ 2, as desired
    := by rw [rowChildren_card, T.outdegree]

end Paper320

end

end OAI
