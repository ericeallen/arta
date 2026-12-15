-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.Tournament
import ArtaReader.Almanac.Group

import ArtaReader
import ArtaReader.Almanac.FiniteSums
import ArtaReader.Almanac.LeanLibrary.Fin
import ArtaReader.Almanac.LeanLibrary.Nat

namespace OAI

arta_book

noncomputable section
open scoped Classical

namespace Paper320

/-- No position among the next a positions of an odd cycle is the starting vertex. -/
Lemma cyclic_loopless
  Let a ∈ ℕ.
  Let i : Fin (2⋅a+1).
  Then ¬ (0 < (i-i).val ∧ (i-i).val ≤ a).
Proof
  By Arta.Almanac.FiniteSums.subtract_self, ¬ (0 < (i-i).val ∧ (i-i).val ≤ a), as desired
    := by simp only [Arta.Almanac.FiniteSums.subtract_self, Fin.val_zero]; omega

/-- Exactly one direction between distinct positions lies in the next half of an odd cycle. -/
Lemma cyclic_edge_compl
  Let a ∈ ℕ.
  Let i, j : Fin (2⋅a+1).
  Suppose i ≠ j.
  Then (0 < (j-i).val ∧ (j-i).val ≤ a) ↔ ¬ (0 < (i-j).val ∧ (i-j).val ≤ a).
Proof
  By Arta.Almanac.FiniteSums.subtraction_ne_zero, j-i ≠ 0, and call this nonzeroDifference
    := Arta.Almanac.FiniteSums.subtraction_ne_zero ‹i ≠ j›.symm
  By Arta.Almanac.FiniteSums.fin_value_positive and nonzeroDifference, 0 < (j-i).val
    := Arta.Almanac.FiniteSums.fin_value_positive nonzeroDifference
  By Arta.Almanac.FiniteSums.fin_reverse_difference and nonzeroDifference,
      (i-j).val = 2⋅a+1-(j-i).val
    := Arta.Almanac.FiniteSums.fin_reverse_difference nonzeroDifference
  Hence (0 < (j-i).val ∧ (j-i).val ≤ a) ↔ ¬ (0 < (i-j).val ∧ (i-j).val ≤ a), as desired
    := by rw [‹(i-j).val = 2⋅a+1-(j-i).val›]; omega

def cyclicTournament (a : ℕ) : Tournament (2*a+1) where
  Adj i j := 0 < (j-i).val ∧ (j-i).val ≤ a
  loopless i := cyclic_loopless i
  edge_compl := cyclic_edge_compl

Lemma cyclicTournament_outdegree
  Let a ∈ ℕ.
  Let i : Fin (2⋅a+1).
  Then (Finset.univ.filter ((cyclicTournament a).Adj i)).card = a.
Proof
  Let z : Fin (2⋅a+1) = 0
  Let b : Fin (2⋅a+1) = ⟨a, by omega⟩
  We claim that ∀ x, x ∈ Finset.Ioc z b ↔
      Equiv.addLeft i x ∈ Finset.univ.filter ((cyclicTournament a).Adj i)
    Let x
    By Arta.Almanac.FiniteSets.member_filter,
        Equiv.addLeft i x ∈ Finset.univ.filter ((cyclicTournament a).Adj i) ↔
          Equiv.addLeft i x ∈ Finset.univ ∧ (cyclicTournament a).Adj i (i+x)
      := Arta.Almanac.FiniteSets.member_filter Finset.univ (Equiv.addLeft i x)
    By Arta.Almanac.FiniteSets.member_univ, Equiv.addLeft i x ∈ Finset.univ
      := Arta.Almanac.FiniteSets.member_univ (Equiv.addLeft i x)
    Because (Equiv.addLeft i x ∈ Finset.univ.filter ((cyclicTournament a).Adj i) ↔ Equiv.addLeft i x ∈ Finset.univ ∧
        (cyclicTournament a).Adj i (i+x)) ∧ (Equiv.addLeft i x ∈ Finset.univ), Equiv.addLeft i x ∈ Finset.univ.filter
        ((cyclicTournament a).Adj i) ↔
          (cyclicTournament a).Adj i (i+x)
      := by rw [(‹(Equiv.addLeft i x ∈ Finset.univ.filter ((cyclicTournament a).Adj i) ↔ Equiv.addLeft i x ∈ Finset.univ ∧ (cyclicTournament a).Adj i (i+x)) ∧ (Equiv.addLeft i x ∈ Finset.univ)›).1]; inspection
    By Arta.Almanac.FiniteSums.translate_difference, (i+x)-i = x
      := Arta.Almanac.FiniteSums.translate_difference i x
    By definition, (cyclicTournament a).Adj i (i+x) ↔
        0 < ((i+x)-i).val ∧ ((i+x)-i).val ≤ a
      := Iff.rfl
    Because (i+x)-i = x, (cyclicTournament a).Adj i (i+x) ↔
        0 < x.val ∧ x.val ≤ a
      := by rw [‹(i+x)-i = x›] at this; exact this
    By Arta.Almanac.FiniteSums.member_interval, x ∈ Finset.Ioc z b ↔
        0 < x.val ∧ x.val ≤ a
      := Arta.Almanac.FiniteSums.member_interval z b x
    Hence x ∈ Finset.Ioc z b ↔
        Equiv.addLeft i x ∈ Finset.univ.filter ((cyclicTournament a).Adj i), as desired
      := by rw [‹x ∈ Finset.Ioc z b ↔ 0 < x.val ∧ x.val ≤ a›,
        ‹Equiv.addLeft i x ∈ Finset.univ.filter ((cyclicTournament a).Adj i) ↔ (cyclicTournament a).Adj i (i+x)›,
        ‹(cyclicTournament a).Adj i (i+x) ↔ 0 < x.val ∧ x.val ≤ a›]
  Because ∀ x, x ∈ Finset.Ioc z b ↔ Equiv.addLeft i x ∈ Finset.univ.filter ((cyclicTournament a).Adj i), (Finset.Ioc z b).card =
      (Finset.univ.filter ((cyclicTournament a).Adj i)).card using Arta.Almanac.FiniteSums.card_equiv
    := Arta.Almanac.FiniteSums.card_equiv (e := Equiv.addLeft i) ‹∀ x, x ∈ Finset.Ioc z b ↔ Equiv.addLeft i x ∈ Finset.univ.filter ((cyclicTournament a).Adj i)›
  We have z.val ≤ b.val
    := by simp only [z, Fin.val_zero]; exact Nat.zero_le _
  Because z.val ≤ b.val, (Finset.Ioc z b).card = a using Arta.Almanac.FiniteSums.fin_interval_card
    := by
      rw [Arta.Almanac.FiniteSums.fin_interval_card ‹z.val ≤ b.val›]
      simp only [z, b, Fin.val_zero, Nat.sub_zero]
  Because (Finset.Ioc z b).card = (Finset.univ.filter ((cyclicTournament a).Adj i)).card, (Finset.univ.filter
      ((cyclicTournament a).Adj i)).card = a, as desired
    := ‹(Finset.Ioc z b).card = (Finset.univ.filter ((cyclicTournament a).Adj i)).card›.symm.trans this

def regularCyclicTournament (M : ℕ) : RegularTournament M where
  toTournament := cyclicTournament (M^2)
  outdegree := cyclicTournament_outdegree

end Paper320

end

end OAI
