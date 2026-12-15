-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.RecursiveDefinitions
import Corpus.OpenAIMath.F132Support.Basic

import ArtaReader

namespace OAI

open Arta.Almanac.Sets

arta_book

noncomputable section
open scoped Classical

namespace Paper320

Lemma recursiveChild_flip_same
  Let k, r ∈ ℕ.
  Let I be a set.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let j : Fin k.
  Let c : Fin r.
  Let a ∈ I.
  Then recursiveChild (flip x {((j, c), a)}) j c = flip (recursiveChild x j c) {a}.
Proof
  By flip_prod_same, recursiveChild (flip x {((j, c), a)}) j c = flip (recursiveChild x j c) {a}, as
      desired
    := flip_prod_same x (j, c) a

Lemma recursiveChild_flip_other
  Let k, r ∈ ℕ.
  Let I be a set.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let j, j' : Fin k.
  Let c, c' : Fin r.
  Let a ∈ I.
  Suppose (j', c') ≠ (j, c).
  Then recursiveChild (flip x {((j, c), a)}) j' c' = recursiveChild x j' c'.
Proof
  By flip_prod_other, recursiveChild (flip x {((j, c), a)}) j' c' = recursiveChild x j' c', as
      desired
    := flip_prod_other x a ‹(j', c') ≠ (j, c)›

Lemma rowClause_eq_of_conditions
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x, y : ((Fin k × Fin r) × I) → Bool.
  Let i : Fin k.
  Suppose ∀ c, F (Fin.last H) (recursiveChild x i c) =
        F (Fin.last H) (recursiveChild y i c).
  Suppose ∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) =
        F (gateIndex q) (recursiveChild y j (label i j)).
  Then rowClause T label F q x i = rowClause T label F q y i.
Proof
  We have (∀ c, F (Fin.last H) (recursiveChild x i c) = true) ↔ (∀ c, F (Fin.last H) (recursiveChild
      y i c) = true)
    := by simp only [‹∀ c, F (Fin.last H) (recursiveChild x i c) = F (Fin.last H) (recursiveChild y i c)›]
  We claim that (∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) = false) ↔ (∀ j,
      T.Adj i j → F (gateIndex q) (recursiveChild y j (label i j)) = false)
    First suppose ∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) = false
      Let j : Fin k
      Suppose T.Adj i j
      We have F (gateIndex q) (recursiveChild x j (label i j)) =
          F (gateIndex q) (recursiveChild y j (label i j))
        := ‹∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) =
          F (gateIndex q) (recursiveChild y j (label i j))› j ‹T.Adj i j›
      Then F (gateIndex q) (recursiveChild y j (label i j)) = false, as desired
        := by rw [← this]; exact ‹∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) = false› j ‹T.Adj i j›
    Conversely, suppose ∀ j, T.Adj i j → F (gateIndex q) (recursiveChild y j (label i j)) = false
      Let j : Fin k
      Suppose T.Adj i j
      We have F (gateIndex q) (recursiveChild x j (label i j)) =
          F (gateIndex q) (recursiveChild y j (label i j))
        := ‹∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) =
          F (gateIndex q) (recursiveChild y j (label i j))› j ‹T.Adj i j›
      Then F (gateIndex q) (recursiveChild x j (label i j)) = false, as desired
        := by rw [this]; exact ‹∀ j, T.Adj i j → F (gateIndex q) (recursiveChild y j (label i j)) = false› j ‹T.Adj i j›
  Hence rowClause T label F q x i = rowClause T label F q y i, as desired
    := by rw [Bool.eq_iff_iff, rowClause_eq_true_iff, rowClause_eq_true_iff]; exact and_congr ‹(∀ c, F (Fin.last H) (recursiveChild x i c) = true) ↔ (∀ c, F (Fin.last H) (recursiveChild y i c) = true)› ‹(∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) = false) ↔ (∀ j, T.Adj i j → F (gateIndex q) (recursiveChild y j (label i j)) = false)›

Lemma rowClause_flip_eq
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i, j : Fin k.
  Let c : Fin r.
  Let a ∈ I.
  Suppose j = i → F (Fin.last H) (flip (recursiveChild x j c) {a}) =
        F (Fin.last H) (recursiveChild x j c).
  Suppose T.Adj i j → c = label i j →
        F (gateIndex q) (flip (recursiveChild x j c) {a}) =
          F (gateIndex q) (recursiveChild x j c).
  Then rowClause T label F q (flip x {((j, c), a)}) i = rowClause T label F q x i.
Proof
  We claim that ∀ c', F (Fin.last H) (recursiveChild (flip x {((j, c), a)}) i c') = F (Fin.last H)
      (recursiveChild x i c')
    Let c' : Fin r
    We consider the cases of (i, c') = (j, c)
    Case (i, c') = (j, c)
      We have i = j ∧ c' = c
        := Prod.mk.inj ‹(i, c') = (j, c)›
      Because i = j ∧ c' = c, F (Fin.last H) (recursiveChild (flip x {((j, c), a)}) i c') = F
          (Fin.last H) (recursiveChild x i c'), as desired using recursiveChild_flip_same
        := by rw [‹i = j ∧ c' = c›.1, ‹i = j ∧ c' = c›.2, recursiveChild_flip_same]; exact
          ‹j = i → F (Fin.last H) (flip (recursiveChild x j c) {a}) =
            F (Fin.last H) (recursiveChild x j c)› ‹i = j ∧ c' = c›.1.symm
    Case (i, c') ≠ (j, c)
      Then F (Fin.last H) (recursiveChild (flip x {((j, c), a)}) i c') =
          F (Fin.last H) (recursiveChild x i c'), as desired
        := by rw [recursiveChild_flip_other x a ‹(i, c') ≠ (j, c)›]
  We claim that ∀ j', T.Adj i j' → F (gateIndex q) (recursiveChild (flip x {((j, c), a)}) j' (label
      i j')) = F (gateIndex q) (recursiveChild x j' (label i j'))
    Let j' : Fin k
    Suppose T.Adj i j'
    We consider the cases of (j', label i j') = (j, c)
    Case (j', label i j') = (j, c)
      We have j' = j ∧ label i j' = c, and call this matching
        := Prod.mk.inj ‹(j', label i j') = (j, c)›
      By matching, T.Adj i j
        := by rw [← matching.1]; exact ‹T.Adj i j'›
      By matching, c = label i j
        := by rw [← matching.1, matching.2]
      By matching, F (gateIndex q) (recursiveChild (flip x {((j, c), a)}) j' (label i j')) =
          F (gateIndex q) (recursiveChild x j' (label i j')), as desired
        := by
          rw [matching.1, ← ‹c = label i j›, recursiveChild_flip_same]
          exact ‹T.Adj i j → c = label i j → F (gateIndex q) (flip (recursiveChild x j c) {a}) =
            F (gateIndex q) (recursiveChild x j c)› ‹T.Adj i j› ‹c = label i j›
    Case (j', label i j') ≠ (j, c)
      Then F (gateIndex q) (recursiveChild (flip x {((j, c), a)}) j' (label i j')) =
          F (gateIndex q) (recursiveChild x j' (label i j')), as desired
        := by rw [recursiveChild_flip_other x a ‹(j', label i j') ≠ (j, c)›]
  Hence rowClause T label F q (flip x {((j, c), a)}) i = rowClause T label F q x i, as desired
    := rowClause_eq_of_conditions ‹∀ c', F (Fin.last H) (recursiveChild (flip x {((j, c), a)}) i c') = F (Fin.last H) (recursiveChild x i c')› ‹∀ j', T.Adj i j' → F (gateIndex q) (recursiveChild (flip x {((j, c), a)}) j' (label i j')) = F (gateIndex q) (recursiveChild x j' (label i j'))›

Lemma rowClause_flip_change
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i, j : Fin k.
  Let c : Fin r.
  Let a ∈ I.
  Suppose rowClause T label F q (flip x {((j, c), a)}) i ≠ rowClause T label F q x i.
  Then (j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
        F (Fin.last H) (recursiveChild x j c)) ∨
      (T.Adj i j ∧ c = label i j ∧
        F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠
          F (gateIndex q) (recursiveChild x j c)).
Proof
  Suppose for a contradiction that ¬ ((j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
      F (Fin.last H) (recursiveChild x j c)) ∨
      (T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠
        F (gateIndex q) (recursiveChild x j c)))
  We claim that j = i → F (Fin.last H) (flip (recursiveChild x j c) {a}) = F (Fin.last H)
      (recursiveChild x j c)
    Suppose j = i
    Then F (Fin.last H) (flip (recursiveChild x j c) {a}) =
        F (Fin.last H) (recursiveChild x j c), as desired
      := by inspection
  We claim that T.Adj i j → c = label i j → F (gateIndex q) (flip (recursiveChild x j c) {a}) = F
      (gateIndex q) (recursiveChild x j c)
    Suppose T.Adj i j
    Suppose c = label i j
    Then F (gateIndex q) (flip (recursiveChild x j c) {a}) =
        F (gateIndex q) (recursiveChild x j c), as desired
      := by inspection
  Then rowClause T label F q (flip x {((j, c), a)}) i = rowClause T label F q x i, a contradiction
    := rowClause_flip_eq ‹j = i → F (Fin.last H) (flip (recursiveChild x j c) {a}) = F (Fin.last H) (recursiveChild x j c)› ‹T.Adj i j → c = label i j → F (gateIndex q) (flip (recursiveChild x j c) {a}) = F (gateIndex q) (recursiveChild x j c)›

end Paper320

end

end OAI
