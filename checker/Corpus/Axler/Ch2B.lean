import Corpus.Axler.Ch2A
import Corpus.Axler.Lists
import ArtaReader.Almanac.FiniteFamilies

open Arta.Almanac.Order

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open Arta.Almanac.FiniteSets Arta.Almanac.Sets
open Arta.Almanac.FiniteFamilies (exists_append)
open scoped BigOperators Classical

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.
Throughout, let V be a vector space over F.

Definition 2.26 IsBasis (basis)
  Let m ∈ ℕ and v : Fin m → V and U ⊆ V.
  v is a basis of U (plural bases) iff
    v is linearly independent ∧ v spans U.

Theorem 2.28 isBasis_iff_unique (criterion for basis)
  Let n ∈ ℕ and v : Fin n → V.
  Then (v is a basis of V) ↔
    ∀ u : V, ∃! a : Fin n → F, u = ∑ k, a k • v k.
Proof
  First suppose v is a basis of V
    Let u ∈ V
    Because v is a basis of V, v is linearly independent ∧ v spans V
      := ‹IsBasis v Set.univ›
    We have u ∈ span v
      := by rw [‹LinIndep v ∧ Spans v Set.univ›.2]; exact True.intro
    Choose a ∈ Fin n → F such that u = ∑ k, a k • v k
      := ‹u ∈ span v›
    Take a
    Then u = ∑ k, a k • v k, as desired
      := ‹u = ∑ k, a k • v k›
    Let c ∈ Fin n → F
      Suppose u = ∑ k, c k • v k
      We claim that (for all k ∈ Fin n,
          (a k - c k) • v k = a k • v k - c k • v k)
        Let k ∈ Fin n
        By scalar_sub_smul, (a k - c k) • v k = a k • v k - c k • v k
          := scalar_sub_smul (a k) (c k) (v k)
      We have 0 = ∑ k, (a k - c k) • v k using sum_subtract and sum_equal
        := by
          rw [sum_equal (S := Finset.univ) (f := fun k ↦ (a k - c k) • v k)
           (g := fun k ↦ a k • v k - c k • v k) (fun k _ ↦ this k),
            sum_subtract, ← ‹u = ∑ k, a k • v k›, ← ‹u = ∑ k, c k • v k›]
          exact ((sub_eq_zero u u).mpr rfl).symm
      Hence for all k ∈ Fin n, a k - c k = 0
        := ‹LinIndep v ∧ Spans v Set.univ›.1 (fun k ↦ a k - c k) this.symm
      We claim that (for all k ∈ Fin n, a k = c k)
        Let k ∈ Fin n
        We have a k = (a k - c k) + c k
          := by ring
        Hence a k = c k
          := by rw [this, ‹∀ k, a k - c k = 0› k]; ring
      Hence a = c, as desired
        := funext this
  Conversely, suppose ∀ u : V, ∃! a : Fin n → F, u = ∑ k, a k • v k
    We claim that (v spans V)
      We claim that (for all u ∈ V, u ∈ span v)
        Let u ∈ V
        There is a unique a : Fin n → F such that u = ∑ k, a k • v k
          := ‹∀ u : V, ∃! a : Fin n → F, u = ∑ k, a k • v k› u
        Then u ∈ span v
          := Arta.Almanac.Logic.unique_exists this
      Then v spans V
        := Arta.Almanac.Sets.eq_univ_of_forall this
    We claim that (v is linearly independent)
      Let a ∈ Fin n → F
      Suppose (∑ k, a k • v k) = 0
      We claim that (for all k ∈ Fin n, 0 • v k = 0)
        Let k ∈ Fin n
        By 1.30, 0 • v k = 0
          := zero_smul (v k)
      We have 0 = ∑ k, 0 • v k using sum_equal and sum_zero
        := by rw [sum_equal (S := Finset.univ) (f := fun k ↦ (0 : F) • v k)
          (g := fun _ ↦ (0 : V)) (fun k _ ↦ this k), sum_zero (A := V) Finset.univ]
      There is a unique b : Fin n → F such that 0 = ∑ k, b k • v k
        := ‹∀ u : V, ∃! a : Fin n → F, u = ∑ k, a k • v k› 0
      We have a = fun _ ↦ 0 using Arta.Almanac.Logic.unique_equal
        := Arta.Almanac.Logic.unique_equal this
          ‹(∑ k, a k • v k) = 0›.symm ‹0 = ∑ k, 0 • v k›
      Hence ∀ k, a k = 0
        := congrFun this
    Thus v is a basis of V, as desired
      := ⟨this, ‹Spans v Set.univ›⟩

Theorem span_kept
  Let n, r ∈ ℕ and v : Fin n → V and e : Fin r → Fin n.
  Suppose for all j ∈ Fin n, j ∉ Set.range e → v j ∈ span (before v j).
  Then span (v ∘ e) = span v.
Proof
  We claim that (for all t ∈ ℕ, ∀ j : Fin n, j.val = t → v j ∈ span (v ∘ e))
    Let t ∈ ℕ
    We use strong induction on t
    Let j ∈ Fin n
    Suppose j.val = t
    We consider the cases of j ∈ Set.range e
    Case j ∈ Set.range e
      Choose i ∈ Fin r such that e i = j
        := this
      By 2.6, v j ∈ span (v ∘ e)
        := by rw [← ‹e i = j›]; exact (span_smallest (v ∘ e)).2.1 i
    Case ¬ j ∈ Set.range e
      We have v j ∈ span (before v j)
        := ‹∀ j, j ∉ Set.range e → v j ∈ span (before v j)› j this
      We claim that (for all i ∈ Fin ((List.ofFn v).take j.val).length,
          before v j i ∈ span (v ∘ e))
        Let i ∈ Fin ((List.ofFn v).take j.val).length
        Choose q ∈ Fin n such that q < j ∧ before v j i = v q using before_index
          := before_index (k := j) (i := i)
        By the induction hypothesis, v q ∈ span (v ∘ e)
          := ih q.val (by omega) q rfl
        Hence before v j i ∈ span (v ∘ e)
          := by rw [‹q < j ∧ before v j i = v q›.2]; exact this
      By 2.6, (span (v ∘ e)) is a subspace of V
        := (span_smallest (v ∘ e)).1
      By 2.6, span (before v j) ⊆ span (v ∘ e)
        := (span_smallest (before v j)).2.2 _ this
          ‹∀ i, before v j i ∈ span (v ∘ e)›
      Hence v j ∈ span (v ∘ e)
        := this ‹v j ∈ span (before v j)›
  We claim that (for all j ∈ Fin n, v j ∈ span (v ∘ e))
    Let j ∈ Fin n
    Then v j ∈ span (v ∘ e)
      := ‹∀ t : ℕ, ∀ j : Fin n, j.val = t → v j ∈ span (v ∘ e)› j.val j rfl
  By 2.6, (span (v ∘ e)) is a subspace of V
    := (span_smallest (v ∘ e)).1
  By 2.6, span v ⊆ span (v ∘ e)
    := (span_smallest v).2.2 _ this ‹∀ j, v j ∈ span (v ∘ e)›
  We claim that (for all i ∈ Fin r, (v ∘ e) i ∈ span v)
    Let i ∈ Fin r
    By 2.6, (v ∘ e) i ∈ span v
      := (span_smallest v).2.1 (e i)
  By 2.6, (span v) is a subspace of V
    := (span_smallest v).1
  By 2.6, span (v ∘ e) ⊆ span v
    := (span_smallest (v ∘ e)).2.2 (span v) this ‹∀ i, (v ∘ e) i ∈ span v›
  Thus span (v ∘ e) = span v, as desired
    := Arta.Almanac.Sets.subset_antisymm this ‹span v ⊆ span (v ∘ e)›

Theorem reduce_to_basis_in
  Let U ⊆ V and n ∈ ℕ and v : Fin n → V.
  Suppose v spans U.
  Then ∃ r : ℕ, ∃ e : Fin r → Fin n,
    e is strictly increasing ∧
    (∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)) ∧
    (v ∘ e) is a basis of U.
Proof
  Define kept = fun j : Fin n ↦ v j ∉ span (before v j)
  Choose r ∈ ℕ such that ∃ e : Fin r → Fin n,
      e is strictly increasing ∧ ∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)
      using exists_sublist_iff
    := exists_sublist_iff kept
  Choose e ∈ Fin r → Fin n such that
      e is strictly increasing ∧ ∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)
    := ‹∃ e : Fin r → Fin n,
      StrictMono e ∧ ∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)›
  Define B = v ∘ e
  We claim that (for all j ∈ Fin n, j ∉ Set.range e → v j ∈ span (before v j))
    Let j ∈ Fin n
    Suppose j ∉ Set.range e
    Then v j ∈ span (before v j)
      := by
        rw [‹StrictMono e ∧ ∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)›.2 j] at this
        exact Classical.not_not.mp this
  By span_kept, span B = span v
    := span_kept this
  Hence B spans U
    := this.trans ‹Spans v U›
  We claim that (B is linearly independent)
    Suppose for a contradiction that ¬ (B is linearly independent)
    Choose i ∈ Fin r such that B i ∈ span (before B i) using 2.19
      := (linear_dependence_lemma (v := B) this).1
    We claim that (for all k ∈ Fin ((List.ofFn B).take i.val).length,
        before B i k ∈ span (before v (e i)))
      Let k ∈ Fin ((List.ofFn B).take i.val).length
      Choose q ∈ Fin r such that q < i ∧ before B i k = B q using before_index
        := before_index (v := B) (k := i) (i := k)
      We have e q < e i
        := ‹StrictMono e ∧ ∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)›.1
          ‹q < i ∧ before B i k = B q›.1
      Choose p ∈ Fin ((List.ofFn v).take (e i).val).length such that
          before v (e i) p = v (e q) using before_position
        := before_position (v := v) (i := e q) (k := e i) this
      By 2.6, before v (e i) p ∈ span (before v (e i))
        := (span_smallest (before v (e i))).2.1 p
      Hence before B i k ∈ span (before v (e i))
        := by
          rw [‹q < i ∧ before B i k = B q›.2]
          simp only [B, Function.comp_apply]
          rw [← ‹before v (e i) p = v (e q)›]
          exact this
    By 2.6, (span (before v (e i))) is a subspace of V
      := (span_smallest (before v (e i))).1
    By 2.6, span (before B i) ⊆ span (before v (e i))
      := (span_smallest (before B i)).2.2 (span (before v (e i))) this
        ‹∀ k, before B i k ∈ span (before v (e i))›
    Hence v (e i) ∈ span (before v (e i))
      := this ‹B i ∈ span (before B i)›
    We have e i ∈ Set.range e
      := ⟨i, rfl⟩
    Thus v (e i) ∉ span (before v (e i)), a contradiction
      := (‹StrictMono e ∧ ∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)›.2 (e i)).mp this
  Thus ∃ r : ℕ, ∃ e : Fin r → Fin n,
      e is strictly increasing ∧
      (∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)) ∧
      (v ∘ e) is a basis of U, as desired
    := ⟨r, e, ‹StrictMono e ∧ ∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)›.1,
      ‹StrictMono e ∧ ∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)›.2,
      this, ‹Spans B U›⟩

Theorem 2.30 spanning_contains_basis (every spanning list contains a basis)
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v spans V.
  Then ∃ m : ℕ, ∃ e : Fin m → Fin n,
    e is strictly increasing ∧ (v ∘ e) is a basis of V.
Proof
  Choose m ∈ ℕ such that ∃ e : Fin m → Fin n,
      e is strictly increasing ∧
      (∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)) ∧
      (v ∘ e) is a basis of V using reduce_to_basis_in
    := reduce_to_basis_in (U := Set.univ) ‹Spans v Set.univ›
  Choose e ∈ Fin m → Fin n such that
      e is strictly increasing ∧
      (∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)) ∧
      (v ∘ e) is a basis of V
    := ‹∃ e : Fin m → Fin n,
      StrictMono e ∧ (∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)) ∧
      IsBasis (v ∘ e) Set.univ›
  Then ∃ m : ℕ, ∃ e : Fin m → Fin n,
      e is strictly increasing ∧ (v ∘ e) is a basis of V, as desired
    := ⟨m, e, ‹StrictMono e ∧ (∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)) ∧ IsBasis (v ∘ e) Set.univ›.1,
      ‹StrictMono e ∧ (∀ j, j ∈ Set.range e ↔ v j ∉ span (before v j)) ∧ IsBasis (v ∘ e) Set.univ›.2.2⟩

Theorem finite_basis
  Let U ⊆ V.
  Suppose U is finite-dimensional.
  Then ∃ m : ℕ, ∃ v : Fin m → V, v is a basis of U.
Proof
  Choose n ∈ ℕ such that ∃ w : Fin n → V, w spans U
    := ‹IsFiniteDimensional U›
  Choose w ∈ Fin n → V such that w spans U
    := ‹∃ w : Fin n → V, Spans w U›
  Choose m ∈ ℕ such that ∃ e : Fin m → Fin n,
      e is strictly increasing ∧
      (∀ j, j ∈ Set.range e ↔ w j ∉ span (before w j)) ∧
      (w ∘ e) is a basis of U using reduce_to_basis_in
    := reduce_to_basis_in (v := w) ‹Spans w U›
  Choose e ∈ Fin m → Fin n such that
      e is strictly increasing ∧
      (∀ j, j ∈ Set.range e ↔ w j ∉ span (before w j)) ∧
      (w ∘ e) is a basis of U
    := ‹∃ e : Fin m → Fin n,
      StrictMono e ∧ (∀ j, j ∈ Set.range e ↔ w j ∉ span (before w j)) ∧
      IsBasis (w ∘ e) U›
  Define v = w ∘ e
  Hence ∃ m : ℕ, ∃ v : Fin m → V, v is a basis of U, as desired
    := ⟨m, v,
      ‹StrictMono e ∧ (∀ j, j ∈ Set.range e ↔ w j ∉ span (before w j)) ∧ IsBasis (w ∘ e) U›.2.2⟩

Theorem 2.31 exists_basis (basis of finite-dimensional vector space)
  Suppose V is finite-dimensional.
  Then ∃ m : ℕ, ∃ v : Fin m → V, v is a basis of V.
Proof
  By finite_basis, ∃ m : ℕ, ∃ v : Fin m → V, v is a basis of V, as desired
    := finite_basis (U := Set.univ) ‹IsFiniteDimensional V›

Theorem basis_of_eq_comp_equiv
  Let U ⊆ V and r, s ∈ ℕ and u : Fin s → V and v : Fin r → V.
  Let e : Fin s ≃ Fin r.
  Suppose v is a basis of U.
  Suppose u = v ∘ e.
  Then u is a basis of U.
Proof
  We claim that (u is linearly independent)
    Let a ∈ Fin s → F
    Suppose (∑ i, a i • u i) = 0
    Define b = fun j : Fin r ↦ a (e.symm j)
    We claim that (for all i ∈ Fin s, a i • u i = b (e i) • v (e i))
      Let i ∈ Fin s
      Then a i • u i = b (e i) • v (e i) using inverse_apply
        := by
          simp only [b, inverse_apply]
          rw [‹u = v ∘ e›, Function.comp_apply]
    We have (∑ i, a i • u i) = ∑ j, b j • v j using sum_equal and sum_reindex
      := by
        rw [sum_equal (S := Finset.univ) (fun i _ ↦ this i)]
        exact sum_reindex e (fun j ↦ b j • v j)
    Hence (∑ j, b j • v j) = 0
      := this.symm.trans ‹(∑ i, a i • u i) = 0›
    Hence for all j ∈ Fin r, b j = 0
      := ‹IsBasis v U›.1 b this
    Let i ∈ Fin s
    We have b (e i) = 0
      := ‹∀ j, b j = 0› (e i)
    Hence a i = 0 using inverse_apply
      := by simp only [b, inverse_apply] at this; exact this
  We claim that (for all i ∈ Fin s, u i ∈ span v)
    Let i ∈ Fin s
    By 2.6, u i ∈ span v
      := by rw [‹u = v ∘ e›, Function.comp_apply]; exact (span_smallest v).2.1 (e i)
  By 2.6, (span v) is a subspace of V
    := (span_smallest v).1
  By 2.6, span u ⊆ span v
    := (span_smallest u).2.2 (span v) this ‹∀ i, u i ∈ span v›
  We claim that (for all j ∈ Fin r, v j ∈ span u)
    Let j ∈ Fin r
    By 2.6, u (e.symm j) ∈ span u
      := (span_smallest u).2.1 (e.symm j)
    We have u (e.symm j) = v j using apply_inverse
      := by rw [‹u = v ∘ e›, Function.comp_apply, apply_inverse]
    Hence v j ∈ span u
      := by rw [← this]; exact ‹u (e.symm j) ∈ span u›
  By 2.6, (span u) is a subspace of V
    := (span_smallest u).1
  By 2.6, span v ⊆ span u
    := (span_smallest v).2.2 (span u) this ‹∀ j, v j ∈ span u›
  We have span u = span v
    := Arta.Almanac.Sets.subset_antisymm ‹span u ⊆ span v› this
  Hence u spans U
    := this.trans ‹IsBasis v U›.2
  Thus u is a basis of U, as desired
    := ⟨‹LinIndep u›, this⟩

Theorem extend_basis_in
  Let U ⊆ V.
  Suppose U is finite-dimensional.
  Let m ∈ ℕ and u : Fin m → V.
  Suppose u is linearly independent.
  Suppose ∀ k, u k ∈ U.
  Then ∃ n : ℕ, ∃ w : Fin n → V,
    (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) is a basis of U.
Proof
  Choose n ∈ ℕ such that ∃ w : Fin n → V, w spans U
    := ‹IsFiniteDimensional U›
  Choose w ∈ Fin n → V such that w spans U
    := ‹∃ w : Fin n → V, Spans w U›
  We claim that (for all k ∈ Fin n, w k ∈ span (Fin.append u w))
    Let k ∈ Fin n
    By 2.6, w k ∈ span (Fin.append u w)
      := by rw [← append_right u w k]; exact (span_smallest (Fin.append u w)).2.1 (Fin.natAdd m k)
  By 2.6, (span (Fin.append u w)) is a subspace of V
    := (span_smallest (Fin.append u w)).1
  By 2.6, span w ⊆ span (Fin.append u w)
    := (span_smallest w).2.2 (span (Fin.append u w)) this
      ‹∀ k, w k ∈ span (Fin.append u w)›
  We claim that (for all k ∈ Fin (m + n), Fin.append u w k ∈ U)
    We claim that (for all k ∈ Fin m, Fin.append u w (Fin.castAdd n k) ∈ U)
      Let k ∈ Fin m
      Then Fin.append u w (Fin.castAdd n k) ∈ U using append_left
        := by rw [append_left]; exact ‹∀ k, u k ∈ U› k
    We claim that (for all k ∈ Fin n, Fin.append u w (Fin.natAdd m k) ∈ U)
      Let k ∈ Fin n
      By 2.6, Fin.append u w (Fin.natAdd m k) ∈ U using append_right
        := by rw [append_right, ← ‹Spans w U›]; exact (span_smallest w).2.1 k
    Then ∀ k : Fin (m + n), Fin.append u w k ∈ U
      := Fin.addCases ‹∀ k : Fin m, Fin.append u w (Fin.castAdd n k) ∈ U› this
  By 2.6, U is a subspace of V
    := by rw [← ‹Spans w U›]; exact (span_smallest w).1
  By 2.6, span (Fin.append u w) ⊆ U
    := (span_smallest (Fin.append u w)).2.2 U this
      ‹∀ k : Fin (m + n), Fin.append u w k ∈ U›
  We have (Fin.append u w) spans U
    := Arta.Almanac.Sets.subset_antisymm this (by rw [← ‹Spans w U›]; exact ‹span w ⊆ span (Fin.append u w)›)
  Choose r ∈ ℕ such that ∃ e : Fin r → Fin (m + n),
      e is strictly increasing ∧
      (∀ j, j ∈ Set.range e ↔ Fin.append u w j ∉ span (before (Fin.append u w) j)) ∧
      (Fin.append u w ∘ e) is a basis of U using reduce_to_basis_in
    := reduce_to_basis_in (v := Fin.append u w) this
  Choose e ∈ Fin r → Fin (m + n) such that
      e is strictly increasing ∧
      (∀ j, j ∈ Set.range e ↔ Fin.append u w j ∉ span (before (Fin.append u w) j)) ∧
      (Fin.append u w ∘ e) is a basis of U
    := ‹∃ e : Fin r → Fin (m + n),
      StrictMono e ∧
      (∀ j, j ∈ Set.range e ↔ Fin.append u w j ∉ span (before (Fin.append u w) j)) ∧
      IsBasis (Fin.append u w ∘ e) U›
  We claim that (for all j ∈ Fin (m + n), j.val < m → j ∈ Set.range e)
    Let j ∈ Fin (m + n)
    Suppose j.val < m
    By independent_not_mem_before_append, Fin.append u w j ∉ span (before (Fin.append u w) j)
      := independent_not_mem_before_append (w := w) ‹LinIndep u› this
    Hence j ∈ Set.range e
      := (‹StrictMono e ∧ (∀ j, j ∈ Set.range e ↔ Fin.append u w j ∉ span (before (Fin.append u w) j)) ∧ IsBasis (Fin.append u w ∘ e) U›.2.1 j).mpr this
  Choose r' ∈ ℕ such that ∃ w' : Fin r' → V, ∃ e' : Fin (m + r') ≃ Fin r,
      Fin.append u w' = (Fin.append u w ∘ e) ∘ e' using exists_append_of_keeps
    := exists_append_of_keeps (u := u) (w := w)
      ‹StrictMono e ∧ (∀ j, j ∈ Set.range e ↔ Fin.append u w j ∉ span (before (Fin.append u w) j)) ∧ IsBasis (Fin.append u w ∘ e) U›.1 this
  Choose w' ∈ Fin r' → V such that ∃ e' : Fin (m + r') ≃ Fin r,
      Fin.append u w' = (Fin.append u w ∘ e) ∘ e'
    := ‹∃ w' : Fin r' → V, ∃ e' : Fin (m + r') ≃ Fin r,
      Fin.append u w' = (Fin.append u w ∘ e) ∘ e'›
  Choose e' ∈ Fin (m + r') ≃ Fin r such that
      Fin.append u w' = (Fin.append u w ∘ e) ∘ e'
    := ‹∃ e' : Fin (m + r') ≃ Fin r,
      Fin.append u w' = (Fin.append u w ∘ e) ∘ e'›
  By basis_of_eq_comp_equiv, (Fin.append u w') is a basis of U
    := basis_of_eq_comp_equiv (u := Fin.append u w') (v := Fin.append u w ∘ e) (e := e')
      ‹StrictMono e ∧ (∀ j, j ∈ Set.range e ↔ Fin.append u w j ∉ span (before (Fin.append u w) j)) ∧ IsBasis (Fin.append u w ∘ e) U›.2.2
      ‹Fin.append u w' = (Fin.append u w ∘ e) ∘ e'›
  Thus ∃ n : ℕ, ∃ w : Fin n → V,
      (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) is a basis of U, as desired
    := ⟨r', w', this⟩

Theorem 2.32 extend_to_basis (every linearly independent list extends to a basis)
  Suppose V is finite-dimensional.
  Let m ∈ ℕ and u : Fin m → V.
  Suppose u is linearly independent.
  Then ∃ n : ℕ, ∃ w : Fin n → V,
    (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) is a basis of V.
Proof
  We claim that (for all k ∈ Fin m, u k ∈ V)
    Let k ∈ Fin m
    Then u k ∈ V
      := True.intro
  By extend_basis_in, ∃ n : ℕ, ∃ w : Fin n → V,
      (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) is a basis of V, as desired
    := extend_basis_in (U := Set.univ) ‹IsFiniteDimensional V›
      ‹LinIndep u› this

Theorem 2.33 exists_direct_complement (every subspace of V is part of a direct sum equal to V)
  Suppose V is finite-dimensional.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Then ∃ W : Set V, (W is a subspace of V) ∧
    sum_space ![U, W] = Set.univ ∧ (![U, W] is a direct sum).
Proof
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
  Choose m ∈ ℕ such that ∃ u : Fin m → V, u is a basis of U using finite_basis
    := finite_basis this
  Choose u ∈ Fin m → V such that u is a basis of U
    := ‹∃ u : Fin m → V, IsBasis u U›
  Because u is a basis of U, u is linearly independent
    := ‹IsBasis u U›.1
  Choose n ∈ ℕ such that ∃ w : Fin n → V,
      (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) is a basis of V using 2.32
    := extend_to_basis ‹IsFiniteDimensional V› this
  Choose w ∈ Fin n → V such that
      (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) is a basis of V
    := ‹∃ w : Fin n → V, IsBasis (Fin.append u w) Set.univ›
  Define W = span w
  By 2.6, W is a subspace of V
    := (span_smallest w).1
  We claim that (sum_space ![U, W] = Set.univ)
    We claim that (for all x ∈ V, x ∈ sum_space ![U, W])
      Let x ∈ V
      We have x ∈ span (the list u 0, …, u (m - 1), w 0, …, w (n - 1))
        := by rw [‹IsBasis (Fin.append u w) Set.univ›.2]; exact True.intro
      Choose c ∈ Fin (m + n) → F such that
          x = ∑ k, c k • (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) k
        := ‹x ∈ span (Fin.append u w)›
      By exists_append, choose a ∈ Fin m → F and b ∈ Fin n → F such that
          c = the list a 0, …, a (m - 1), b 0, …, b (n - 1)
        := exists_append c
      We have x = (∑ k, a k • u k) + ∑ k, b k • w k using sum_append_coefficients
        := by
          rw [‹x = ∑ k, c k • Fin.append u w k›, ‹c = Fin.append a b›]
          exact sum_append_coefficients u w a b
      We have ∑ k, a k • u k ∈ U
        := by rw [← ‹IsBasis u U›.2]; exact ⟨a, rfl⟩
      We have ∑ k, b k • w k ∈ W
        := ⟨b, rfl⟩
      Define z = (![∑ j, a j • u j, ∑ j, b j • w j] : Fin 2 → V)
      We have ∀ k : Fin 2,
          z k ∈ ![U, W] k using forall_two
        := (forall_two _).mpr ⟨‹∑ k, a k • u k ∈ U›, this⟩
      We have x = ∑ k : Fin 2, z k using sum_two
        := by rw [sum_two]; exact ‹x = (∑ k, a k • u k) + ∑ k, b k • w k›
      Hence x ∈ sum_space ![U, W]
        := ⟨z, ‹∀ k : Fin 2, z k ∈ ![U, W] k›, this⟩
    Thus sum_space ![U, W] = Set.univ
      := Arta.Almanac.Sets.eq_univ_of_forall this
  We claim that (for all x ∈ U ∩ W, x = 0)
    Let x ∈ U ∩ W
    We have x ∈ span u
      := by rw [‹IsBasis u U›.2]; exact ‹x ∈ U ∩ W›.1
    Choose a ∈ Fin m → F such that x = ∑ k, a k • u k
      := ‹x ∈ span u›
    Choose b ∈ Fin n → F such that x = ∑ k, b k • w k
      := ‹x ∈ U ∩ W›.2
    We have (∑ k, a k • u k) - ∑ k, b k • w k = 0
      := by
        rw [← ‹x = ∑ k, a k • u k›, ← ‹x = ∑ k, b k • w k›]
        exact (sub_eq_zero x x).mpr rfl
    Define c = the list a 0, …, a (m - 1), -b 0, …, -b (n - 1)
    We have ∑ k, c k • (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) k = 0 using sum_append_coefficients and combination_neg
      := by
        rw [show (∑ k, c k • Fin.append u w k) = _ from
          sum_append_coefficients u w a (fun k ↦ -b k), combination_neg]
        exact ‹(∑ k, a k • u k) - ∑ k, b k • w k = 0›
    Hence for all k ∈ Fin (m + n), c k = 0
      := ‹IsBasis (Fin.append u w) Set.univ›.1 c this
    We claim that (for all k ∈ Fin m, a k = 0)
      Let k ∈ Fin m
      Then a k = 0 using append_left
        := by rw [← append_left a (fun k ↦ -b k) k]; exact ‹∀ k, c k = 0› (Fin.castAdd n k)
    We claim that (for all k ∈ Fin m, a k • u k = 0)
      Let k ∈ Fin m
      By 1.30, a k • u k = 0
        := by rw [‹∀ k, a k = 0› k]; exact zero_smul (u k)
    Thus x = 0 using sum_equal and sum_zero
      := by rw [‹x = ∑ k, a k • u k›,
        sum_equal (S := Finset.univ) (f := fun k ↦ a k • u k)
          (g := fun _ ↦ (0 : V)) (fun k _ ↦ this k), sum_zero]
  By 1.34, 0 ∈ U
    := ((subspace_iff U).mp ‹Subspace U›).1
  By 1.34, 0 ∈ W
    := ((subspace_iff W).mp ‹Subspace W›).1
  We have 0 ∈ U ∩ W
    := ⟨‹0 ∈ U›, ‹0 ∈ W›⟩
  We have U ∩ W = {0} using equal_singleton
    := (equal_singleton (U ∩ W) 0).mpr ⟨this, ‹∀ x ∈ U ∩ W, x = 0›⟩
  By 1.46, ![U, W] is a direct sum
    := (direct_sum_two_iff ‹Subspace U› ‹Subspace W›).mpr this
  Thus ∃ W : Set V, (W is a subspace of V) ∧
      sum_space ![U, W] = Set.univ ∧ (![U, W] is a direct sum), as desired
    := ⟨W, ‹Subspace W›, ‹sum_space ![U, W] = Set.univ›, this⟩

end Corpus.Axler
