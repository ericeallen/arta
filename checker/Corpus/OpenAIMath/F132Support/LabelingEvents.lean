-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.LabelingConstraints
import Corpus.OpenAIMath.F132Support.FixedCoordinates

import ArtaReader
import ArtaReader.Almanac.FiniteSets
import ArtaReader.Almanac.ElementaryFunctions
import ArtaReader.Almanac.IntegerArithmetic
import ArtaReader.Almanac.LeanLibrary.Fin
import ArtaReader.Almanac.LeanLibrary.Nat

open scoped Arta.Almanac.Functions

namespace OAI

arta_book


noncomputable section
open scoped Classical BigOperators

namespace Paper320.Tournament

variable {k r n : ℕ} (T : Tournament k)

def labelingEvent (v : Fin n → Fin k) (m : Fin n → Fin r) :
    Finset ((Fin k × Fin k) → Fin r) :=
  if v is injective then
    Finset.univ.filter fun A ↦ ∀ i j, T.Adj (v i) (v j) → A (v i, v j) = m j
  else ∅

Lemma mem_labelingEvent_iff
  Let v : Fin n → Fin k.
  Let m : Fin n → Fin r.
  Let A : (Fin k × Fin k) → Fin r.
  Suppose v is injective.
  Then A ∈ T.labelingEvent v m ↔ ∀ i j, T.Adj (v i) (v j) → A (v i,v j) = m j.
Proof
  By Arta.Almanac.FiniteSets.member_filter, A ∈ T.labelingEvent v m ↔ ∀ i j, T.Adj (v i) (v j) → A (v i,v j) = m j, as desired
    := by simp only [labelingEvent, ite_eq_left ‹Function.Injective v›, Arta.Almanac.FiniteSets.member_filter, Arta.Almanac.FiniteSets.member_univ, true_and]

Lemma labelingEvent_eq
  Suppose NeZero n.
  Let v : Fin n → Fin k.
  Let m : Fin n → Fin r.
  Suppose v is injective.
  Then T.labelingEvent v m = Finset.univ.filter fun A ↦
        ∀ p ∈ T.internalEdges (Finset.univ.image v), A p = m (Function.invFun v p.2).
Proof
  We claim that ∀ A : (Fin k × Fin k) → Fin r,
      (∀ i j, T.Adj (v i) (v j) → A (v i,v j) = m j) ↔
      ∀ p ∈ T.internalEdges (Finset.univ.image v), A p = m (Function.invFun v p.2)
    Let A ∈ (Fin k × Fin k) → Fin r
    By labelingConstraint_iff, (∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, T.Adj (v i) (v j) → A (v i,v j) = m j) ↔
        ∀ p ∈ T.internalEdges (Finset.univ.image v), A p = m (Function.invFun v p.2)
      := T.labelingConstraint_iff (s := Finset.univ) (v := v) (m := m) ‹Function.Injective v› A
    Hence (∀ i j, T.Adj (v i) (v j) → A (v i,v j) = m j) ↔
        ∀ p ∈ T.internalEdges (Finset.univ.image v), A p = m (Function.invFun v p.2), as desired
      := by simp only [Arta.Almanac.FiniteSets.member_univ, forall_const] at this; exact this
  Hence T.labelingEvent v m = Finset.univ.filter fun A ↦
      ∀ p ∈ T.internalEdges (Finset.univ.image v), A p = m (Function.invFun v p.2), as desired
    := by
      rw [labelingEvent, ite_eq_left ‹Function.Injective v›]
      exact Arta.Almanac.FiniteSets.filter_ext (s := Finset.univ)
        (p := _) (q := _)
        (fun A _ ↦ this A)

Lemma card_labelingEvent
  Suppose NeZero n.
  Let v : Fin n → Fin k.
  Let m : Fin n → Fin r.
  Suppose v is injective.
  Then (T.labelingEvent v m).card = r ^ (k⋅k-n.choose 2).
Proof
  By Arta.Almanac.FiniteSets.card_image_injective,
      (Finset.univ.image v).card = (Finset.univ : Finset (Fin n)).card
    := Arta.Almanac.FiniteSets.card_image_injective (s := Finset.univ) (f := v) ‹Function.Injective v›
  By Arta.Almanac.FiniteSets.card_univ_fin, (Finset.univ : Finset (Fin n)).card = n
    := Arta.Almanac.FiniteSets.card_univ_fin n
  Hence (Finset.univ.image v).card = n
    := ‹(Finset.univ.image v).card = (Finset.univ : Finset (Fin n)).card›.trans this
  By card_internalEdges, (T.internalEdges (Finset.univ.image v)).card = n.choose 2
    := by rw [T.card_internalEdges, ‹(Finset.univ.image v).card = n›]
  Remark: Note n.choose 2 ≤ k⋅k
    := Arta.Almanac.FiniteSets.fin_injective_choose_bound (v := v) ‹Function.Injective v›
  By labelingEvent_eq, T.labelingEvent v m = Finset.univ.filter fun A ↦
      ∀ p ∈ T.internalEdges (Finset.univ.image v), A p = m (Function.invFun v p.2)
    := T.labelingEvent_eq (v := v) (m := m) ‹Function.Injective v›
  By card_fixedCoordinates, (Finset.univ.filter fun A : (Fin k × Fin k) → Fin r ↦
      ∀ p ∈ T.internalEdges (Finset.univ.image v), A p = m (Function.invFun v p.2)).card =
      Fintype.card (Fin r) ^ (Fintype.card (Fin k × Fin k) - (T.internalEdges (Finset.univ.image v)).card)
    := card_fixedCoordinates (s := T.internalEdges (Finset.univ.image v))
      (v := (fun p : Fin k × Fin k ↦ m (Function.invFun v p.2)))
  Hence (T.labelingEvent v m).card = r ^ (k⋅k-n.choose 2), as desired
    := by
      rw [‹T.labelingEvent v m = Finset.univ.filter fun A ↦
        ∀ p ∈ T.internalEdges (Finset.univ.image v), A p = m (Function.invFun v p.2)›]
      simp only [‹(T.internalEdges (Finset.univ.image v)).card = n.choose 2›,
        Arta.Almanac.FiniteSets.card_fin, Arta.Almanac.FiniteSets.card_fin_pair] at this
      exact this

Lemma card_labelingEvent_le
  Suppose NeZero n.
  Let v : Fin n → Fin k.
  Let m : Fin n → Fin r.
  Then, under truncated natural subtraction, (T.labelingEvent v m).card ≤ r ^ (k⋅k-n.choose 2).
Proof
  We consider the cases v is injective and ¬ (v is injective)
    := Classical.em _
  Case v is injective
    By card_labelingEvent, (T.labelingEvent v m).card = r ^ (k⋅k-n.choose 2)
      := T.card_labelingEvent (v := v) (m := m) this
    Hence (T.labelingEvent v m).card ≤ r ^ (k⋅k-n.choose 2), as desired
      := by omega
  Case ¬ (v is injective)
    Note T.labelingEvent v m = ∅
      := by simp only [labelingEvent, ite_eq_right this]
    Hence (T.labelingEvent v m).card ≤ r ^ (k⋅k-n.choose 2), as desired
      := by simp only [this, Arta.Almanac.FiniteSets.card_empty, Nat.zero_le]

def badLabelings (n r : ℕ) : Finset ((Fin k × Fin k) → Fin r) :=
  Finset.univ.biUnion fun v : Fin n → Fin k ↦
    Finset.univ.biUnion fun m : Fin n → Fin r ↦ T.labelingEvent v m

Lemma labelingEvent_subset_bad
  Let v : Fin n → Fin k.
  Let m : Fin n → Fin r.
  Then T.labelingEvent v m ⊆ T.badLabelings n r.
Proof
  Let A ∈ T.labelingEvent v m
  Let events = fun m : Fin n → Fin r ↦ T.labelingEvent v m
  Let unions = fun v : Fin n → Fin k ↦ Finset.univ.biUnion fun m : Fin n → Fin r ↦ T.labelingEvent v m
  We have ∃ m ∈ Finset.univ, A ∈ events m
    := ⟨m, Arta.Almanac.FiniteSets.member_univ _, ‹A ∈ T.labelingEvent v m›⟩
  By Arta.Almanac.FiniteSets.member_biUnion, A ∈ Finset.univ.biUnion events
    := (Arta.Almanac.FiniteSets.member_biUnion (s := Finset.univ) (f := events) (y := A)).mpr this
  We have ∃ v ∈ (Finset.univ : Finset (Fin n → Fin k)), A ∈ unions v
    := ⟨v, Arta.Almanac.FiniteSets.member_univ _, this⟩
  By Arta.Almanac.FiniteSets.member_biUnion, A ∈ T.badLabelings n r, as desired
    := (Arta.Almanac.FiniteSets.member_biUnion (s := Finset.univ) (f := unions) (y := A)).mpr this

Lemma card_badLabelings_le
  Suppose NeZero n.
  Then, under truncated natural subtraction, (T.badLabelings n r).card ≤ k^n ⋅ r^n ⋅ r^(k⋅k-n.choose 2).
Proof
  By card_labelingEvent_le, ∀ v : Fin n → Fin k, ∀ m : Fin n → Fin r,
      (T.labelingEvent v m).card ≤ r^(k⋅k-n.choose 2)
    := fun v m ↦ T.card_labelingEvent_le v m
  We claim that ∀ v : Fin n → Fin k,
      (Finset.univ.biUnion fun m : Fin n → Fin r ↦ T.labelingEvent v m).card ≤ r^n ⋅ r^(k⋅k-n.choose 2)
    Let v ∈ Fin n → Fin k
    By Arta.Almanac.FiniteSets.card_biUnion_le_mul,
        (Finset.univ.biUnion fun m : Fin n → Fin r ↦ T.labelingEvent v m).card ≤
        (Finset.univ : Finset (Fin n → Fin r)).card ⋅ r^(k⋅k-n.choose 2)
      := Arta.Almanac.FiniteSets.card_biUnion_le_mul (A := Finset.univ)
        (B := fun m : Fin n → Fin r ↦ T.labelingEvent v m) (n := r^(k⋅k-n.choose 2))
        (fun m _ ↦ ‹∀ v : Fin n → Fin k, ∀ m : Fin n → Fin r,
          (T.labelingEvent v m).card ≤ r^(k⋅k-n.choose 2)› v m)
    Hence (Finset.univ.biUnion fun m : Fin n → Fin r ↦ T.labelingEvent v m).card ≤ r^n ⋅ r^(k⋅k-n.choose 2), as desired
      := by rw [Arta.Almanac.FiniteSets.card_fin_function] at this; exact this
  By Arta.Almanac.FiniteSets.card_biUnion_le_mul,
      (Finset.univ.biUnion fun v : Fin n → Fin k ↦ Finset.univ.biUnion fun m : Fin n → Fin r ↦ T.labelingEvent v m).card ≤
      (Finset.univ : Finset (Fin n → Fin k)).card ⋅ (r^n ⋅ r^(k⋅k-n.choose 2))
    := Arta.Almanac.FiniteSets.card_biUnion_le_mul (A := Finset.univ)
      (B := fun v : Fin n → Fin k ↦ Finset.univ.biUnion fun m : Fin n → Fin r ↦ T.labelingEvent v m)
      (n := r^n ⋅ r^(k⋅k-n.choose 2)) (fun v _ ↦ this v)
  Hence (T.badLabelings n r).card ≤ k^n ⋅ r^n ⋅ r^(k⋅k-n.choose 2), as desired
    := by rw [Nat.mul_assoc]; rw [Arta.Almanac.FiniteSets.card_fin_function] at this; exact this

end Paper320.Tournament

end

end OAI
