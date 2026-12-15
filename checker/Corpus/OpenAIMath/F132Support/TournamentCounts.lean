-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.Tournament
import ArtaReader.Almanac.FiniteSets

import ArtaReader
import ArtaReader.Almanac.FiniteSums
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.LeanLibrary.Nat

namespace OAI

arta_book

noncomputable section
open scoped Classical BigOperators

namespace Paper320.Tournament

variable {k : ℕ} (T : Tournament k)

open Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums Arta.Almanac.Naturals

def internalEdges (I : Finset (Fin k)) : Finset (Fin k × Fin k) :=
  (I ×ˢ I).filter fun p ↦ T.Adj p.1 p.2

Lemma card_internalEdges
  Let I : Finset (Fin k).
  Then (T.internalEdges I).card = I.card.choose 2.
Proof
  Let U = T.internalEdges I
  Let V = (I ×ˢ I).filter fun p ↦ T.Adj p.2 p.1
  We claim that ∀ p ∈ U, p ∉ V
    Let p ∈ U
    Suppose p ∈ V
    By member_filter, T.Adj p.1 p.2
      := ((Arta.Almanac.FiniteSets.member_filter (I ×ˢ I)
        (p := fun q ↦ T.Adj q.1 q.2) p).mp ‹p ∈ U›).2
    By not_adj_reverse, ¬ T.Adj p.2 p.1
      := T.not_adj_reverse this
    Because p ∈ V, T.Adj p.2 p.1, a contradiction using member_filter
      := ((Arta.Almanac.FiniteSets.member_filter (I ×ˢ I)
        (p := fun q ↦ T.Adj q.2 q.1) p).mp ‹p ∈ V›).2
  Because ∀ p ∈ U, p ∉ V, Disjoint U V, and call this disjointEdgeFamilies using Arta.Almanac.FiniteSums.disjoint_iff
    := (Arta.Almanac.FiniteSums.disjoint_iff U V).mpr ‹∀ p ∈ U, p ∉ V›
  We claim that ∀ p, p ∈ (U ∪ V) ↔ p ∈ I.offDiag
    Let p
    By adj_or_reverse, p.1 ≠ p.2 → T.Adj p.1 p.2 ∨ T.Adj p.2 p.1
      := T.adj_or_reverse (i := p.1) (j := p.2)
    By ne_of_adj, T.Adj p.1 p.2 → p.1 ≠ p.2
      := T.ne_of_adj (i := p.1) (j := p.2)
    By member_union, member_product, member_off_diagonal and member_filter,
        p ∈ (U ∪ V) ↔ p ∈ I.offDiag, as desired
      := by simp only [U, V, internalEdges, Arta.Almanac.FiniteSums.member_union,
        Arta.Almanac.FiniteSets.member_filter, Arta.Almanac.FiniteSums.member_product,
        Arta.Almanac.FiniteSums.member_off_diagonal]; inspection
  Because ∀ p, p ∈ (U ∪ V) ↔ p ∈ I.offDiag, (U ∪ V) = I.offDiag using finset_ext
    := Arta.Almanac.FiniteSums.finset_ext ‹∀ p, p ∈ (U ∪ V) ↔ p ∈ I.offDiag›
  We claim that ∀ p, p ∈ U ↔ Equiv.prodComm (Fin k) (Fin k) p ∈ V
    Let p
    By swap_apply, member_filter and member_product,
        p ∈ U ↔ Equiv.prodComm (Fin k) (Fin k) p ∈ V, as desired
      := by simp only [Arta.Almanac.FiniteSums.swap_apply, U, V, internalEdges,
        Arta.Almanac.FiniteSets.member_filter, Arta.Almanac.FiniteSums.member_product]; inspection
  Because ∀ p, p ∈ U ↔ Equiv.prodComm (Fin k) (Fin k) p ∈ V, U.card = V.card using card_equiv
    := Arta.Almanac.FiniteSums.card_equiv (e := Equiv.prodComm (Fin k) (Fin k)) ‹∀ p, p ∈ U ↔ Equiv.prodComm (Fin k) (Fin k) p ∈ V›
  Because (U ∪ V) = I.offDiag, U.card + V.card = I.card ⋅ I.card - I.card using card_disjoint_union, card_off_diagonal
      and disjointEdgeFamilies
    := by rw [← Arta.Almanac.FiniteSums.card_disjoint_union disjointEdgeFamilies, ‹(U ∪ V) = I.offDiag›,
      Arta.Almanac.FiniteSums.card_off_diagonal]
  Because U.card = V.card, (T.internalEdges I).card = I.card.choose 2, as desired using choose_two
    := by
      simp only [U] at *
      rw [Arta.Almanac.Naturals.choose_two]
      omega

Lemma sum_outdegree_eq
  Let I : Finset (Fin k).
  Then ∑ i ∈ I, (I.filter (T.Adj i)).card = (T.internalEdges I).card.
Proof
  By count_product_rows, ∑ i ∈ I, (I.filter (T.Adj i)).card =
      (T.internalEdges I).card, as desired
    := Arta.Almanac.FiniteSums.count_product_rows I I T.Adj

Lemma card_le_three_of_outdegree_le_one
  Let I : Finset (Fin k).
  Suppose ∀ i ∈ I, (I.filter (T.Adj i)).card ≤ 1.
  Then I.card ≤ 3.
Proof
  By natural_sum_le,
      ∑ i ∈ I, (I.filter (T.Adj i)).card ≤ ∑ _i ∈ I, 1
    := Arta.Almanac.FiniteSums.natural_sum_le
      ‹∀ i ∈ I, (I.filter (T.Adj i)).card ≤ 1›
  Because ∑ i ∈ I, (I.filter (T.Adj i)).card ≤ ∑ _i ∈ I, 1, I.card.choose 2 ≤ I.card using card_internalEdges,
      sum_outdegree_eq and natural_sum_ones
    := by
      simp only [Arta.Almanac.FiniteSums.natural_sum_ones,
        T.sum_outdegree_eq I, T.card_internalEdges I] at *
      assumption
  Because I.card.choose 2 ≤ I.card, ((I.card : ℝ) ⋅ (I.card - 1)) / 2 ≤ I.card using choose_two_cast and real_cast_le
    := by
      rw [← Arta.Almanac.Naturals.choose_two_cast]
      exact (Arta.Almanac.Naturals.real_cast_le _ _).mpr ‹I.card.choose 2 ≤ I.card›
  Suppose for a contradiction that ¬ I.card ≤ 3
  Note 4 ≤ I.card
    := by omega
  By real_cast_le, (4 : ℝ) ≤ I.card
    := (Arta.Almanac.Naturals.real_cast_le _ _).mpr this
  Because ((I.card : ℝ) ⋅ (I.card - 1)) / 2 ≤ I.card, (I.card : ℝ) ≤ 3
    := by nlinarith
  By real_cast_le, I.card ≤ 3, a contradiction
    := (Arta.Almanac.Naturals.real_cast_le I.card 3).mp this

end Paper320.Tournament

end

end OAI
