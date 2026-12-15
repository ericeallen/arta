-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.LabelingEvents
import Corpus.OpenAIMath.F132Support.LabelingEstimate
import Corpus.OpenAIMath.F132Support.TournamentCyclic

import ArtaReader
import ArtaReader.Almanac.FiniteSets
import ArtaReader.Almanac.ElementaryFunctions
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.IntegerArithmetic
import ArtaReader.Almanac.LeanLibrary.Nat

open Arta.Almanac.FiniteSets

open scoped Arta.Almanac.Functions

namespace OAI

arta_book


noncomputable section
open scoped Classical

namespace Paper320

namespace Tournament
variable {k r : ℕ} (T : Tournament k)

-- This counting argument uses about 880,000 heartbeats on Lean 4.36.
set_option maxHeartbeats 1600000 in
Lemma goodLabeling_exists_of_power_bound
  Suppose 0 < r.
  Suppose 120 ≤ k⋅k.
  Suppose k^16 < r^104.
  Then Nonempty (GoodLabeling T r).
Proof
  Note k^16⋅r^16 < r^104⋅r^16
    := Nat.mul_lt_mul_of_pos_right ‹k^16 < r^104› (by positivity)
  Note k^16⋅r^16⋅r^(k⋅k-120) < r^104⋅r^16⋅r^(k⋅k-120)
    := Nat.mul_lt_mul_of_pos_right this (by positivity)
  Note r^104⋅r^16⋅r^(k⋅k-120) = r^(104+16+(k⋅k-120))
    := by rw [Arta.Almanac.Naturals.power_add, Arta.Almanac.Naturals.power_add]
  Note 104+16+(k⋅k-120) = k⋅k
    := by omega
  Hence r^(104+16+(k⋅k-120)) = r^(k⋅k)
    := congrArg (fun n : ℕ ↦ r ^ n) this
  By card_badLabelings_le, (T.badLabelings 16 r).card ≤ k^16⋅r^16⋅r^(k⋅k-120)
    := T.card_badLabelings_le (r := r) (n := 16)
  Hence (T.badLabelings 16 r).card < r^(k⋅k)
    := by omega
  By Arta.Almanac.FiniteSets.card_fin_pair_function, (T.badLabelings 16 r).card <
      (Finset.univ : Finset ((Fin k × Fin k) → Fin r)).card
    := by rw [Arta.Almanac.FiniteSets.card_fin_pair_function]; exact this
  Choose A ∈ ((Fin k × Fin k) → Fin r) such that
      A ∈ Finset.univ ∧ A ∉ T.badLabelings 16 r
    := Arta.Almanac.FiniteSets.exists_outside_of_card_lt (s := T.badLabelings 16 r) (t := Finset.univ) this
  Because A ∈ Finset.univ ∧ A ∉ T.badLabelings 16 r, A ∉ T.badLabelings 16 r
    := ‹A ∈ Finset.univ ∧ A ∉ T.badLabelings 16 r›.2
  Let labels = fun i j ↦ A (i,j)
  We claim that ∀ I : Finset (Fin k), I.card = 16 → ∀ m : Fin k → Fin r,
      ∃ i ∈ I, ∃ j ∈ I, T.Adj i j ∧ labels i j ≠ m j
    Let I ∈ Finset (Fin k)
    Suppose I.card = 16
    Let m ∈ Fin k → Fin r
    Suppose not
    By Arta.Almanac.FiniteSets.enumerate_finset, Nonempty (Fin 16 ≃ I)
      := Arta.Almanac.FiniteSets.enumerate_finset (s := I) (n := 16) ‹I.card = 16›
    Choose e ∈ Fin 16 ≃ I such that e is injective
      := ⟨Classical.choice this, Arta.Almanac.FiniteSets.equiv_injective _⟩
    Let belongs = fun i ↦ i ∈ I
    Let v = fun i ↦ (e i).val
    By Arta.Almanac.Functions.subtype_injective, (Subtype.val : {x // belongs x} → Fin k) is injective
      := Arta.Almanac.Functions.subtype_injective (p := belongs)
    Because e is injective, v is injective using Arta.Almanac.Functions.injective_composition
      := Arta.Almanac.Functions.injective_composition (f := Subtype.val) (g := e) this
        ‹Function.Injective e›
    Let targetLabels = fun i ↦ m (v i)
    We claim that ∀ i j, T.Adj (v i) (v j) → A (v i,v j) = m (v j)
      Let i ∈ Fin 16
      Let j ∈ Fin 16
      Suppose T.Adj (v i) (v j)
      Suppose not
      Note ∃ i ∈ I, ∃ j ∈ I, T.Adj i j ∧ labels i j ≠ m j, a contradiction
        := ⟨v i,(e i).property,v j,(e j).property,‹T.Adj (v i) (v j)›,this⟩
    By mem_labelingEvent_iff, A ∈ T.labelingEvent v targetLabels
      := (T.mem_labelingEvent_iff (v := v) (m := targetLabels) (A := A) ‹Function.Injective v›).mpr this
    By labelingEvent_subset_bad, A ∈ T.badLabelings 16 r, a contradiction
      := T.labelingEvent_subset_bad (v := v) (m := targetLabels) this
  Hence Nonempty (GoodLabeling T r), as desired
    := ⟨⟨labels, this⟩⟩

end Tournament

Lemma goodLabeling_exists
  Let M, r ∈ ℕ.
  Suppose 3 ≤ M.
  Suppose M ≤ r^2.
  Let T : Tournament (2⋅M^2+1).
  Then Nonempty (GoodLabeling T r).
Proof
  Note 0 < r
    := by nlinarith [‹3 ≤ M›, ‹M ≤ r^2›]
  By labeling_space_large, 120 ≤ (2⋅M^2+1)⋅(2⋅M^2+1)
    := labeling_space_large (M := M) ‹3 ≤ M›
  By labeling_power_bound, (2⋅M^2+1)^16 < r^104
    := labeling_power_bound (M := M) (r := r) ‹3 ≤ M› ‹M ≤ r^2›
  Because (0 < r) ∧ (120 ≤ (2⋅M^2+1)⋅(2⋅M^2+1)) ∧ ((2⋅M^2+1)^16 < r^104), Nonempty (GoodLabeling T r), as desired using Tournament.goodLabeling_exists_of_power_bound
    := Tournament.goodLabeling_exists_of_power_bound (k := 2⋅M^2+1) (T := T) (r := r)
      (‹(0 < r) ∧ (120 ≤ (2⋅M^2+1)⋅(2⋅M^2+1)) ∧ ((2⋅M^2+1)^16 < r^104)›).1 (‹(0 < r) ∧ (120 ≤ (2⋅M^2+1)⋅(2⋅M^2+1)) ∧ ((2⋅M^2+1)^16 < r^104)›).2.1 (‹(0 < r) ∧ (120 ≤ (2⋅M^2+1)⋅(2⋅M^2+1)) ∧ ((2⋅M^2+1)^16 < r^104)›).2.2

Lemma regular_goodLabeling_exists
  Let M ∈ ℕ.
  Suppose 3 ≤ M.
  Then Nonempty (GoodLabeling (regularCyclicTournament M).toTournament
        (Nat.ceil (Real.sqrt M))).
Proof
  By le_ceil_sqrt_sq, M ≤ (Nat.ceil (Real.sqrt M))^2
    := le_ceil_sqrt_sq M
  By goodLabeling_exists,
      Nonempty (GoodLabeling (regularCyclicTournament M).toTournament
        (Nat.ceil (Real.sqrt M))), as desired
    := goodLabeling_exists (M := M) (r := Nat.ceil (Real.sqrt M))
      (T := (regularCyclicTournament M).toTournament) ‹3 ≤ M› this

namespace GoodLabeling

Lemma good_on_subset
  Let k, r ∈ ℕ.
  Let T : Tournament k.
  Let A : GoodLabeling T r.
  Let I : Finset (Fin k).
  Suppose I.card = 16.
  Let m : I → Fin r.
  Then ∃ i ∈ I, ∃ j : I,
        T.Adj i j ∧ A.label i j ≠ m j.
Proof
  Note I is nonempty
    := (Arta.Almanac.FiniteSets.card_positive I).mp (by omega)
  Hence Nonempty ↥I
    := ⟨⟨this.choose, this.choose_spec⟩⟩
  Let m' = fun i ↦ if hi : i ∈ I then m ⟨i,hi⟩ else
      m Arta.Almanac.Functions.choose_of_nonempty
  By GoodLabeling.good, ∃ i ∈ I, ∃ b ∈ I, T.Adj i b ∧ A.label i b ≠ m' b
    := A.good I ‹I.card = 16› m'
  Choose i ∈ I such that ∃ b ∈ I, T.Adj i b ∧ A.label i b ≠ m' b, and call this firstVertex
    := this
  By firstVertex, choose b ∈ I such that T.Adj i b ∧ A.label i b ≠ m' b, and call this secondVertex
    := firstVertex.2
  By secondVertex, choose j ∈ ↥I such that j.val = b
    := ⟨⟨b,secondVertex.1⟩,rfl⟩
  Because j.val = b, b = j.val
    := ‹j.val = b›.symm
  Substituting j.val for b
  By secondVertex, A.label i j ≠ m' j
    := secondVertex.2.2
  Hence A.label i j ≠ m j
    := by unfold m' at this; rw [dite_eq_left j.property] at this; exact this
  By firstVertex and secondVertex, ∃ i ∈ I, ∃ j : I, T.Adj i j ∧ A.label i j ≠ m j, as desired
    := ⟨i,firstVertex.1,j,secondVertex.2.1,this⟩

end GoodLabeling
end Paper320

end

end OAI
