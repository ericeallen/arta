import Corpus.Axler.Spaces
import ArtaReader.Almanac.IntegerArithmetic

open Arta.Almanac.Order

namespace Corpus.Axler

arta_book

section OrderedSublists

variable {A : Type*}

Theorem sublist_index_lower_bound
  Let r, N ∈ ℕ and e : Fin r → Fin N.
  Suppose e is strictly increasing.
  Then ∀ t : ℕ, ∀ i : Fin r, i.val = t → i.val ≤ (e i).val.
Proof
  Let t ∈ ℕ
  We use induction on t
  Case 0
    Let i ∈ Fin r
    Suppose i.val = 0
    Then i.val ≤ (e i).val
      := by omega
  Case t + 1
    Let i ∈ Fin r
    Suppose i.val = t + 1
    Choose j ∈ Fin r such that j.val = t
      := ⟨⟨t, by omega⟩, rfl⟩
    By the induction hypothesis, j.val ≤ (e j).val
      := iht j ‹j.val = t›
    We have e j < e i
      := ‹StrictMono e› (by omega)
    Then i.val ≤ (e i).val
      := by omega

Theorem sublist_prefix_position
  Let r, N, m ∈ ℕ and e : Fin r → Fin N.
  Suppose e is strictly increasing.
  Suppose ∀ j : Fin N, j.val < m → j ∈ Set.range e.
  Then ∀ t : ℕ, ∀ i : Fin r, i.val = t → i.val < m → (e i).val = i.val.
Proof
  Let t ∈ ℕ
  We use strong induction on t
  Let i ∈ Fin r
  Suppose i.val = t
  Suppose i.val < m
  By sublist_index_lower_bound, i.val ≤ (e i).val
    := sublist_index_lower_bound ‹StrictMono e› i.val i rfl
  We have (e i).val < N
    := (e i).isLt
  Hence i.val < N
    := Nat.lt_of_le_of_lt ‹i.val ≤ (e i).val› this
  Choose j ∈ Fin N such that j.val = i.val
    := ⟨⟨i.val, this⟩, rfl⟩
  Choose p ∈ Fin r such that e p = j
    := ‹∀ j : Fin N, j.val < m → j ∈ Set.range e› j (by omega)
  By sublist_index_lower_bound, p.val ≤ (e p).val
    := sublist_index_lower_bound ‹StrictMono e› p.val p rfl
  We have p.val ≤ i.val
    := by rw [‹e p = j›] at this; omega
  We consider the cases p.val < i.val and p.val = i.val
    := Nat.lt_or_eq_of_le this
  Case p.val < i.val
    By the induction hypothesis, (e p).val = p.val
      := ih p.val (by omega) p rfl (by omega)
    Then (e i).val = i.val
      := by rw [‹e p = j›] at this; omega
  Case p.val = i.val
    We have p = i
      := Fin.ext this
    We have e i = j
      := by rw [← this]; exact ‹e p = j›
    Then (e i).val = i.val
      := by rw [this]; exact ‹j.val = i.val›

Theorem exists_append_of_keeps
  Let m, n, r ∈ ℕ and u : Fin m → A and w : Fin n → A and e : Fin r → Fin (m + n).
  Suppose e is strictly increasing.
  Suppose ∀ j : Fin (m + n), j.val < m → j ∈ Set.range e.
  Then ∃ r' : ℕ, ∃ w' : Fin r' → A, ∃ f : Fin (m + r') ≃ Fin r,
    Fin.append u w' = (Fin.append u w ∘ e) ∘ f.
Proof
  We claim that m ≤ r
    We consider the cases of m = 0
    Case m = 0
      Then m ≤ r
        := by omega
    Case m ≠ 0
      Choose j ∈ Fin (m + n) such that j.val = m - 1
        := ⟨⟨m - 1, by omega⟩, rfl⟩
      Choose p ∈ Fin r such that e p = j
        := ‹∀ j : Fin (m + n), j.val < m → j ∈ Set.range e› j (by omega)
      By sublist_index_lower_bound, p.val ≤ (e p).val
        := sublist_index_lower_bound ‹StrictMono e› p.val p rfl
      We have p.val < m
        := by rw [‹e p = j›] at this; omega
      By sublist_prefix_position, (e p).val = p.val
        := sublist_prefix_position ‹StrictMono e›
          ‹∀ j : Fin (m + n), j.val < m → j ∈ Set.range e› p.val p rfl this
      We have j.val = p.val
        := by rw [← ‹e p = j›]; exact ‹(e p).val = p.val›
      We have p.val < r
        := p.isLt
      We have m - 1 < r
        := by rw [← ‹j.val = m - 1›, ‹j.val = p.val›]; exact ‹p.val < r›
      We have m - 1 + 1 ≤ r
        := Nat.succ_le_of_lt this
      We have m - 1 + 1 = m
        := Nat.sub_add_cancel (by omega)
      Then m ≤ r
        := by rw [← this]; exact ‹m - 1 + 1 ≤ r›
  Choose r' ∈ ℕ such that m + r' = r
    := ⟨r - m, by omega⟩
  Substituting m + r' for r
    := ‹m + r' = r›.symm
  Define w' = fun j : Fin r' ↦ (Fin.append u w ∘ e) (Fin.natAdd m j)
  Take r'
  Take w'
  Take Equiv.refl (Fin (m + r'))
  We claim that ∀ i : Fin m, Fin.append u w' (Fin.castAdd r' i) =
      (Fin.append u w ∘ e) (Fin.castAdd r' i)
    Let i ∈ Fin m
    By sublist_prefix_position, (e (Fin.castAdd r' i)).val = i.val
      := sublist_prefix_position ‹StrictMono e›
        ‹∀ j : Fin (m + n), j.val < m → j ∈ Set.range e› i.val (Fin.castAdd r' i) rfl i.isLt
    We have e (Fin.castAdd r' i) = Fin.castAdd n i
      := Fin.ext this
    Then Fin.append u w' (Fin.castAdd r' i) = (Fin.append u w ∘ e) (Fin.castAdd r' i)
      := by rw [Function.comp_apply, this, Arta.Almanac.FiniteSets.append_left, Arta.Almanac.FiniteSets.append_left]
  We claim that ∀ j : Fin r', Fin.append u w' (Fin.natAdd m j) =
      (Fin.append u w ∘ e) (Fin.natAdd m j)
    Let j ∈ Fin r'
    Then Fin.append u w' (Fin.natAdd m j) = (Fin.append u w ∘ e) (Fin.natAdd m j)
      := Arta.Almanac.FiniteSets.append_right u w' j
  Then Fin.append u w' = (Fin.append u w ∘ e) ∘ Equiv.refl (Fin (m + r')), as desired
    := funext (fun k ↦ Fin.addCases
      ‹∀ i : Fin m, Fin.append u w' (Fin.castAdd r' i) = (Fin.append u w ∘ e) (Fin.castAdd r' i)›
      ‹∀ j : Fin r', Fin.append u w' (Fin.natAdd m j) = (Fin.append u w ∘ e) (Fin.natAdd m j)› k)

end OrderedSublists

end Corpus.Axler
