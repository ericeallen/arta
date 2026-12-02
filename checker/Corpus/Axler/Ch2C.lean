import Corpus.Axler.Ch2B

open Arta.Almanac.Order

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open Arta.Almanac.FiniteSets
open Arta.Almanac.Sets
open scoped BigOperators Classical

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.
Throughout, let V be a vector space over F.

Theorem 2.34 basis_length_eq (basis length does not depend on basis)
  Suppose V is finite-dimensional.
  Let m, n ∈ ℕ and u : Fin m → V and v : Fin n → V.
  Suppose u is a basis of V and v is a basis of V.
  Then m = n.
Proof
  Thus u is linearly independent ∧ v spans V
    := ⟨‹IsBasis u V›.1, ‹IsBasis v V›.2⟩
  By 2.22, m ≤ n
    := length_le_length ‹IsFiniteDimensional V› (w := v) this.1 this.2
  Thus v is linearly independent ∧ u spans V
    := ⟨‹IsBasis v V›.1, ‹IsBasis u V›.2⟩
  By 2.22, n ≤ m
    := length_le_length ‹IsFiniteDimensional V› (u := v) (w := u) this.1 this.2
  Thus m = n, as desired
    := by omega

Definition 2.35 dim (dimension)
  Let U ⊆ V.
  Define dim U to be the unique d ∈ ℕ such that
    ((U is finite-dimensional) ∧ ∃ v : Fin d → V, v is a basis of U) ∨
    (¬ (U is finite-dimensional) ∧ d = 0).
Proof of existence and uniqueness
  We consider the cases of U is finite-dimensional
  Case U is finite-dimensional
    Choose m ∈ ℕ such that ∃ v : Fin m → V, v is a basis of U using finite_basis
      := finite_basis ‹IsFiniteDimensional U›
    Choose v ∈ Fin m → V such that v is a basis of U
      := ‹∃ v : Fin m → V, IsBasis v U›
    Take m
    Then ((U is finite-dimensional) ∧ ∃ v : Fin m → V, v is a basis of U) ∨
        (¬ (U is finite-dimensional) ∧ m = 0), as desired
      := Or.inl ⟨‹IsFiniteDimensional U›, v, ‹IsBasis v U›⟩
    Let d ∈ ℕ
      Suppose ((U is finite-dimensional) ∧ ∃ v : Fin d → V, v is a basis of U) ∨
        (¬ (U is finite-dimensional) ∧ d = 0)
      We have ∃ w : Fin d → V, w is a basis of U
        := by inspection
      Choose w ∈ Fin d → V such that w is a basis of U
        := this
      We claim that (∀ i, w i ∈ span v)
        Let i ∈ Fin d
        By 2.6, w i ∈ span v
          := by rw [‹IsBasis v U›.2, ← ‹IsBasis w U›.2]; exact (span_smallest w).2.1 i
      By independent_length_le_span, d ≤ m
        := independent_length_le_span (u := w) (w := v) ‹IsBasis w U›.1 this
      We claim that (∀ i, v i ∈ span w)
        Let i ∈ Fin m
        By 2.6, v i ∈ span w
          := by rw [‹IsBasis w U›.2, ← ‹IsBasis v U›.2]; exact (span_smallest v).2.1 i
      By independent_length_le_span, m ≤ d
        := independent_length_le_span (u := v) ‹IsBasis v U›.1 this
      Thus d = m, as desired
        := by omega
  Case ¬ (U is finite-dimensional)
    Take 0
    Then ((U is finite-dimensional) ∧ ∃ v : Fin 0 → V, v is a basis of U) ∨
        (¬ (U is finite-dimensional) ∧ 0 = 0), as desired
      := Or.inr ⟨‹¬ IsFiniteDimensional U›, rfl⟩
    Let d ∈ ℕ
      Suppose ((U is finite-dimensional) ∧ ∃ v : Fin d → V, v is a basis of U) ∨
        (¬ (U is finite-dimensional) ∧ d = 0)
      Thus d = 0, as desired
        := by inspection

Theorem dim_eq_length
  Let U ⊆ V and m ∈ ℕ and v ∈ Fin m → V.
  Suppose v is a basis of U.
  Then dim U = m.
Proof
  Thus U is finite-dimensional
    := ⟨m, v, ‹IsBasis v U›.2⟩
  By 2.35, m = dim U
    := dim_unique U m (Or.inl ⟨this, v, ‹IsBasis v U›⟩)

Theorem 2.37 dim_le (dimension of a subspace)
  Suppose V is finite-dimensional.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Then dim U ≤ dim V.
Proof
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
  Choose m ∈ ℕ such that ∃ u : Fin m → V, u is a basis of U using finite_basis
    := finite_basis this
  Choose u ∈ Fin m → V such that u is a basis of U
    := ‹∃ u : Fin m → V, IsBasis u U›
  Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V using 2.31
    := exists_basis ‹IsFiniteDimensional V›
  Choose v ∈ Fin n → V such that v is a basis of V
    := ‹∃ v : Fin n → V, IsBasis v V›
  Thus u is linearly independent ∧ v spans V
    := ⟨‹IsBasis u U›.1, ‹IsBasis v V›.2⟩
  By 2.22, m ≤ n
    := length_le_length ‹IsFiniteDimensional V› (w := v) this.1 this.2
  By dim_eq_length, dim U = m
    := dim_eq_length (v := u) ‹IsBasis u U›
  By dim_eq_length, dim V = n
    := dim_eq_length (U := V) ‹IsBasis v V›
  Thus dim U ≤ dim V, as desired
    := by rw [this, ‹dim U = m›]; exact ‹m ≤ n›

Theorem 2.38 isBasis_of_linIndep (linearly independent list of the right length is a basis)
  Suppose V is finite-dimensional.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose n = dim V and v is linearly independent.
  Then v is a basis of V.
Proof
  Choose k ∈ ℕ such that ∃ w : Fin k → V,
      (the list v 0, …, v (n - 1), w 0, …, w (k - 1)) is a basis of V using 2.32
    := extend_to_basis ‹IsFiniteDimensional V› (u := v)
      ‹LinIndep v›
  Choose w ∈ Fin k → V such that
      (the list v 0, …, v (n - 1), w 0, …, w (k - 1)) is a basis of V
    := ‹∃ w : Fin k → V, IsBasis (Fin.append v w) V›
  By dim_eq_length, dim V = n + k
    := dim_eq_length (U := V) (v := Fin.append v w) ‹IsBasis (Fin.append v w) V›
  Hence k = 0
    := by omega
  Substituting 0 for k
    := this
  We have Fin.append v w = v
    := funext (fun i ↦ append_left v w i)
  Thus v is a basis of V, as desired
    := by rw [← this]; exact ‹IsBasis (Fin.append v w) V›

Theorem 2.39 eq_univ_of_dim_eq (subspace of full dimension equals the whole space)
  Suppose V is finite-dimensional.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose dim U = dim V.
  Then U = Set.univ.
Proof
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
  Choose n ∈ ℕ such that ∃ u : Fin n → V, u is a basis of U using finite_basis
    := finite_basis this
  Choose u ∈ Fin n → V such that u is a basis of U
    := ‹∃ u : Fin n → V, IsBasis u U›
  By dim_eq_length, n = dim U
    := (dim_eq_length (v := u) ‹IsBasis u U›).symm
  Hence n = dim V
    := this.trans ‹dim U = dim V›
  Thus u is linearly independent
    := ‹IsBasis u U›.1
  By 2.38, u is a basis of V
    := isBasis_of_linIndep ‹IsFiniteDimensional V› (v := u)
      ‹n = dim V› this
  In particular, span u = Set.univ
    := this.2
  Thus U = Set.univ, as desired
    := ‹IsBasis u U›.2.symm.trans this

Theorem 2.42 isBasis_of_span (spanning list of the right length is a basis)
  Suppose V is finite-dimensional.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v spans V and n = dim V.
  Then v is a basis of V.
Proof
  Choose r ∈ ℕ such that ∃ e : Fin r → Fin n,
      e is strictly increasing ∧ (v ∘ e) is a basis of V using 2.30
    := spanning_contains_basis ‹Spans v V›
  Choose e ∈ Fin r → Fin n such that e is strictly increasing ∧ (v ∘ e) is a basis of V
    := ‹∃ e : Fin r → Fin n, StrictMono e ∧ IsBasis (v ∘ e) V›
  By dim_eq_length, dim V = r
    := dim_eq_length (U := V) (v := v ∘ e)
      ‹StrictMono e ∧ IsBasis (v ∘ e) V›.2
  Hence r = n
    := by omega
  Substituting n for r
    := this
  By strictMono_fin_self, e = id
    := strictMono_fin_self ‹StrictMono e ∧ IsBasis (v ∘ e) V›.1
  We have v ∘ e = v
    := by rw [‹e = id›]; exact rfl
  Thus v is a basis of V, as desired
    := by rw [← this]; exact ‹StrictMono e ∧ IsBasis (v ∘ e) V›.2

Theorem basis_vectors_mem
  Let U ⊆ V and m ∈ ℕ and v ∈ Fin m → V.
  Suppose v is a basis of U.
  Then ∀ i, v i ∈ U.
Proof
  Let i ∈ Fin m
  By 2.6, v i ∈ span v
    := (span_smallest v).2.1 i
  Thus v i ∈ U, as desired
    := by rw [← ‹IsBasis v U›.2]; exact this

Theorem linIndep_append_coefficients
  Let m, n ∈ ℕ.
  Let u ∈ Fin m → V.
  Let w ∈ Fin n → V.
  Suppose (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) is linearly independent.
  Let a ∈ Fin m → F.
  Let b ∈ Fin n → F.
  Suppose (∑ i, a i • u i) + ∑ i, b i • w i = 0.
  Then (∀ i, a i = 0) ∧ (∀ i, b i = 0).
Proof
  We have ∑ i, (the list a 0, …, a (m - 1), b 0, …, b (n - 1)) i •
      (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) i = 0 using sum_append_coefficients
    := by rw [sum_append_coefficients u w a b]; exact ‹(∑ i, a i • u i) + ∑ i, b i • w i = 0›
  Hence ∀ i, (the list a 0, …, a (m - 1), b 0, …, b (n - 1)) i = 0
    := ‹LinIndep (Fin.append u w)› (Fin.append a b) this
  We claim that (∀ i, a i = 0)
    Let i ∈ Fin m
    Then a i = 0
      := by rw [← append_left a b i]; exact ‹∀ i, Fin.append a b i = 0› (Fin.castAdd n i)
  We claim that (∀ i, b i = 0)
    Let i ∈ Fin n
    Then b i = 0
      := by rw [← append_right a b i]; exact ‹∀ i, Fin.append a b i = 0› (Fin.natAdd m i)
  Thus (∀ i, a i = 0) ∧ (∀ i, b i = 0), as desired
    := ⟨‹∀ i, a i = 0›, this⟩

Theorem 2.43 dim_sum (dimension of a sum)
  Suppose V is finite-dimensional.
  Let V₁, V₂ ⊆ V.
  Suppose V₁ is a subspace of V and V₂ is a subspace of V.
  Then dim (sum_space ![V₁, V₂]) =
    dim V₁ + (dim V₂ : ℤ) - dim (V₁ ∩ V₂).
Proof
  We claim that ((V₁ ∩ V₂) is a subspace of V)
    By 1.34, 0 ∈ V₁
      := ((subspace_iff V₁).mp ‹Subspace V₁›).1
    By 1.34, 0 ∈ V₂
      := ((subspace_iff V₂).mp ‹Subspace V₂›).1
    Thus 0 ∈ V₁ ∩ V₂
      := ⟨‹0 ∈ V₁›, this⟩
    We claim that (for all x, y ∈ V₁ ∩ V₂, x + y ∈ V₁ ∩ V₂)
      Let x, y ∈ V₁ ∩ V₂
      By 1.34, ∀ s ∈ V₁, ∀ t ∈ V₁, s + t ∈ V₁
        := ((subspace_iff V₁).mp ‹Subspace V₁›).2.1
      Hence x + y ∈ V₁
        := this x ‹x ∈ V₁ ∩ V₂›.1 y ‹y ∈ V₁ ∩ V₂›.1
      By 1.34, ∀ s ∈ V₂, ∀ t ∈ V₂, s + t ∈ V₂
        := ((subspace_iff V₂).mp ‹Subspace V₂›).2.1
      Hence x + y ∈ V₂
        := this x ‹x ∈ V₁ ∩ V₂›.2 y ‹y ∈ V₁ ∩ V₂›.2
      Thus x + y ∈ V₁ ∩ V₂
        := ⟨‹x + y ∈ V₁›, this⟩
    We claim that (for all a ∈ F and x ∈ V₁ ∩ V₂, a • x ∈ V₁ ∩ V₂)
      Let a ∈ F
      Let x ∈ V₁ ∩ V₂
      By 1.34, for all c ∈ F and s ∈ V₁, c • s ∈ V₁
        := ((subspace_iff V₁).mp ‹Subspace V₁›).2.2
      Hence a • x ∈ V₁
        := this a x ‹x ∈ V₁ ∩ V₂›.1
      By 1.34, for all c ∈ F and s ∈ V₂, c • s ∈ V₂
        := ((subspace_iff V₂).mp ‹Subspace V₂›).2.2
      Hence a • x ∈ V₂
        := this a x ‹x ∈ V₁ ∩ V₂›.2
      Thus a • x ∈ V₁ ∩ V₂
        := ⟨‹a • x ∈ V₁›, this⟩
    By 1.34, (V₁ ∩ V₂) is a subspace of V
      := (subspace_iff (V₁ ∩ V₂)).mpr ⟨‹(0 : V) ∈ V₁ ∩ V₂›,
        ‹∀ x ∈ V₁ ∩ V₂, ∀ y ∈ V₁ ∩ V₂, x + y ∈ V₁ ∩ V₂›, this⟩
  By 2.25, (V₁ ∩ V₂) is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› (U := V₁ ∩ V₂) this
  Choose m ∈ ℕ such that ∃ v : Fin m → V, v is a basis of (V₁ ∩ V₂) using finite_basis
    := finite_basis (U := V₁ ∩ V₂) this
  Choose v ∈ Fin m → V such that v is a basis of (V₁ ∩ V₂)
    := ‹∃ v : Fin m → V, IsBasis v (V₁ ∩ V₂)›
  By dim_eq_length, dim (V₁ ∩ V₂) = m
    := dim_eq_length (U := V₁ ∩ V₂) ‹IsBasis v (V₁ ∩ V₂)›
  By basis_vectors_mem, ∀ i, v i ∈ V₁ ∩ V₂
    := basis_vectors_mem (U := V₁ ∩ V₂) ‹IsBasis v (V₁ ∩ V₂)›
  Thus v is linearly independent
    := ‹IsBasis v (V₁ ∩ V₂)›.1
  By 2.25, V₁ is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› (U := V₁)
      ‹Subspace V₁›
  Choose j ∈ ℕ such that ∃ u : Fin j → V,
      (the list v 0, …, v (m - 1), u 0, …, u (j - 1)) is a basis of V₁ using extend_basis_in
    := extend_basis_in (U := V₁) this (u := v) ‹LinIndep v›
      (fun i ↦ (‹∀ i, v i ∈ V₁ ∩ V₂› i).1)
  Choose u ∈ Fin j → V such that
      (the list v 0, …, v (m - 1), u 0, …, u (j - 1)) is a basis of V₁
    := ‹∃ u : Fin j → V, IsBasis (Fin.append v u) V₁›
  By dim_eq_length, dim V₁ = m + j
    := dim_eq_length (U := V₁) (v := Fin.append v u) ‹IsBasis (Fin.append v u) V₁›
  By 2.25, V₂ is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› (U := V₂)
      ‹Subspace V₂›
  Choose k ∈ ℕ such that ∃ w : Fin k → V,
      (the list v 0, …, v (m - 1), w 0, …, w (k - 1)) is a basis of V₂ using extend_basis_in
    := extend_basis_in (U := V₂) this (u := v) ‹LinIndep v›
      (fun i ↦ (‹∀ i, v i ∈ V₁ ∩ V₂› i).2)
  Choose w ∈ Fin k → V such that
      (the list v 0, …, v (m - 1), w 0, …, w (k - 1)) is a basis of V₂
    := ‹∃ w : Fin k → V, IsBasis (Fin.append v w) V₂›
  By dim_eq_length, dim V₂ = m + k
    := dim_eq_length (U := V₂) (v := Fin.append v w) ‹IsBasis (Fin.append v w) V₂›
  Define z = the list v 0, …, v (m - 1), u 0, …, u (j - 1), w 0, …, w (k - 1)
  We claim that ((z is a basis of (sum_space ![V₁, V₂])) →
      dim (sum_space ![V₁, V₂]) =
        dim V₁ + (dim V₂ : ℤ) - dim (V₁ ∩ V₂))
    Suppose z is a basis of (sum_space ![V₁, V₂])
    By dim_eq_length, dim (sum_space ![V₁, V₂]) = m + j + k
      := dim_eq_length (U := sum_space ![V₁, V₂]) (v := z) this
    Hence (dim (sum_space ![V₁, V₂]) : ℤ) = ((m + j + k : ℕ) : ℤ)
      := congrArg (fun d : ℕ ↦ (d : ℤ)) this
    We have ((m + j + k : ℕ) : ℤ) = ((m + j : ℕ) : ℤ) + ((m + k : ℕ) : ℤ) - (m : ℤ)
      := by omega
    Thus dim (sum_space ![V₁, V₂]) =
        dim V₁ + (dim V₂ : ℤ) - dim (V₁ ∩ V₂)
      := by
        rw [‹dim V₁ = m + j›, ‹dim V₂ = m + k›, ‹dim (V₁ ∩ V₂) = m›]
        exact ‹(dim (sum_space ![V₁, V₂]) : ℤ) = ((m + j + k : ℕ) : ℤ)›.trans this
  It suffices to show that z is a basis of (sum_space ![V₁, V₂])
    := this
  By basis_vectors_mem, ∀ i, Fin.append v u i ∈ V₁
    := basis_vectors_mem (U := V₁) (v := Fin.append v u) ‹IsBasis (Fin.append v u) V₁›
  By basis_vectors_mem, ∀ i, Fin.append v w i ∈ V₂
    := basis_vectors_mem (U := V₂) (v := Fin.append v w) ‹IsBasis (Fin.append v w) V₂›
  We claim that (∀ i, u i ∈ V₁)
    Let i ∈ Fin j
    Then u i ∈ V₁
      := by rw [← append_right v u i]; exact ‹∀ i, Fin.append v u i ∈ V₁› (Fin.natAdd m i)
  We claim that (∀ i, w i ∈ V₂)
    Let i ∈ Fin k
    Then w i ∈ V₂
      := by rw [← append_right v w i]; exact ‹∀ i, Fin.append v w i ∈ V₂› (Fin.natAdd m i)
  We claim that (∀ i : Fin (m + j), z (Fin.castAdd k i) ∈ V₁ ∪ V₂)
    Let i ∈ Fin (m + j)
    We have z (Fin.castAdd k i) ∈ V₁
      := by simp only [z, append_left]; exact ‹∀ i, Fin.append v u i ∈ V₁› i
    Then z (Fin.castAdd k i) ∈ V₁ ∪ V₂
      := Or.inl this
  We claim that (∀ i : Fin k, z (Fin.natAdd (m + j) i) ∈ V₁ ∪ V₂)
    Let i ∈ Fin k
    We have z (Fin.natAdd (m + j) i) ∈ V₂
      := by simp only [z, append_right]; exact ‹∀ i, w i ∈ V₂› i
    Then z (Fin.natAdd (m + j) i) ∈ V₁ ∪ V₂
      := Or.inr this
  We have ∀ i, z i ∈ V₁ ∪ V₂
    := Fin.addCases ‹∀ i : Fin (m + j), z (Fin.castAdd k i) ∈ V₁ ∪ V₂›
      ‹∀ i : Fin k, z (Fin.natAdd (m + j) i) ∈ V₁ ∪ V₂›
  We have for all i ∈ Fin 2, (![V₁, V₂] i) is a subspace of V using forall_two
    := (forall_two _).mpr ⟨‹Subspace V₁›, ‹Subspace V₂›⟩
  By 1.40, (sum_space ![V₁, V₂]) is a subspace of V
    := (sum_smallest (U := ![V₁, V₂]) ‹∀ i : Fin 2, Subspace (![V₁, V₂] i)›).1
  We claim that (∀ i, z i ∈ sum_space ![V₁, V₂])
    Let i ∈ Fin (m + j + k)
    We consider the cases z i ∈ V₁ and z i ∈ V₂
      := ‹∀ i, z i ∈ V₁ ∪ V₂› i
    Case z i ∈ V₁
      By 1.40, z i ∈ sum_space ![V₁, V₂]
        := (sum_smallest (U := ![V₁, V₂]) ‹∀ i : Fin 2, Subspace (![V₁, V₂] i)›).2.1 0 this
    Case z i ∈ V₂
      By 1.40, z i ∈ sum_space ![V₁, V₂]
        := (sum_smallest (U := ![V₁, V₂]) ‹∀ i : Fin 2, Subspace (![V₁, V₂] i)›).2.1 1 this
  By 2.6, span z ⊆ sum_space ![V₁, V₂]
    := (span_smallest z).2.2 (sum_space ![V₁, V₂]) ‹Subspace (sum_space ![V₁, V₂])› this
  By 2.6, (span z) is a subspace of V
    := (span_smallest z).1
  We claim that (V₁ ⊆ span z)
    We claim that (∀ i, Fin.append v u i ∈ span z)
      Let i ∈ Fin (m + j)
      By 2.6, Fin.append v u i ∈ span z
        := by rw [← append_left (Fin.append v u) w i]; exact (span_smallest z).2.1 (Fin.castAdd k i)
    By 2.6, span (Fin.append v u) ⊆ span z
      := (span_smallest (Fin.append v u)).2.2 (span z) ‹Subspace (span z)› this
    Thus V₁ ⊆ span z
      := by rw [← ‹IsBasis (Fin.append v u) V₁›.2]; exact this
  We claim that (V₂ ⊆ span z)
    We claim that (∀ i : Fin m, Fin.append v w (Fin.castAdd k i) ∈ span z)
      Let i ∈ Fin m
      By 2.6, Fin.append v w (Fin.castAdd k i) ∈ span z
        := by
          rw [append_left, ← append_left v u i, ← append_left (Fin.append v u) w]
          exact (span_smallest z).2.1 (Fin.castAdd k (Fin.castAdd j i))
    We claim that (∀ i : Fin k, Fin.append v w (Fin.natAdd m i) ∈ span z)
      Let i ∈ Fin k
      By 2.6, Fin.append v w (Fin.natAdd m i) ∈ span z
        := by
          rw [append_right, ← append_right (Fin.append v u) w i]
          exact (span_smallest z).2.1 (Fin.natAdd (m + j) i)
    We have ∀ i, Fin.append v w i ∈ span z
      := Fin.addCases ‹∀ i : Fin m, Fin.append v w (Fin.castAdd k i) ∈ span z›
        ‹∀ i : Fin k, Fin.append v w (Fin.natAdd m i) ∈ span z›
    By 2.6, span (Fin.append v w) ⊆ span z
      := (span_smallest (Fin.append v w)).2.2 (span z) ‹Subspace (span z)› this
    Thus V₂ ⊆ span z
      := by rw [← ‹IsBasis (Fin.append v w) V₂›.2]; exact this
  We have for all i ∈ Fin 2, ![V₁, V₂] i ⊆ span z using forall_two
    := (forall_two _).mpr ⟨‹V₁ ⊆ span z›, ‹V₂ ⊆ span z›⟩
  By 1.40, sum_space ![V₁, V₂] ⊆ span z
    := (sum_smallest (U := ![V₁, V₂]) ‹∀ i : Fin 2, Subspace (![V₁, V₂] i)›).2.2
      (span z) ‹Subspace (span z)› this
  Hence span z = sum_space ![V₁, V₂]
    := Arta.Almanac.Sets.subset_antisymm ‹span z ⊆ sum_space ![V₁, V₂]› this
  It suffices to show that z is linearly independent
    := fun h ↦ ⟨h, this⟩
  Let t ∈ Fin (m + j + k) → F
  Suppose ∑ i, t i • z i = 0
  Define a = fun i : Fin m ↦ t (Fin.castAdd k (Fin.castAdd j i))
  Define b = fun i : Fin j ↦ t (Fin.castAdd k (Fin.natAdd m i))
  Define c = fun i : Fin k ↦ t (Fin.natAdd (m + j) i)
  Define ab = fun q : Fin (m + j) ↦ t (Fin.castAdd k q)
  We have (∑ i, t i • z i) =
      (∑ q, ab q • Fin.append v u q) + ∑ i, c i • w i using sum_append_smul
    := sum_append_smul (u := Fin.append v u) (w := w) (a := t)
  We have (∑ q, ab q • Fin.append v u q) =
      (∑ i, a i • v i) + ∑ i, b i • u i using sum_append_smul
    := sum_append_smul (u := v) (w := u) (a := ab)
  Hence (∑ i, t i • z i) = (∑ i, a i • v i) + (∑ i, b i • u i) + ∑ i, c i • w i
    := by rw [‹(∑ i, t i • z i) =
      (∑ q, ab q • Fin.append v u q) + ∑ i, c i • w i›, this]
  Hence (∑ i, a i • v i) + (∑ i, b i • u i) + ∑ i, c i • w i = 0
    := this.symm.trans ‹∑ i, t i • z i = 0›
  By 1.28, ∑ i, c i • w i = -((∑ i, a i • v i) + ∑ i, b i • u i), and call this hsum
    := neg_unique ((∑ i, a i • v i) + ∑ i, b i • u i) _ this
  We claim that (∀ i, a i • v i ∈ V₁)
    Let i ∈ Fin m
    We have v i ∈ V₁
      := (‹∀ i, v i ∈ V₁ ∩ V₂› i).1
    By 1.34, for all c ∈ F and s ∈ V₁, c • s ∈ V₁
      := ((subspace_iff V₁).mp ‹Subspace V₁›).2.2
    Hence a i • v i ∈ V₁
      := this (a i) (v i) ‹v i ∈ V₁›
  By subspace_sum, ∑ i, a i • v i ∈ V₁
    := subspace_sum (U := V₁) (w := fun i ↦ a i • v i) ‹Subspace V₁› this
  We claim that (∀ i, b i • u i ∈ V₁)
    Let i ∈ Fin j
    We have u i ∈ V₁
      := ‹∀ i, u i ∈ V₁› i
    By 1.34, for all c ∈ F and s ∈ V₁, c • s ∈ V₁
      := ((subspace_iff V₁).mp ‹Subspace V₁›).2.2
    Hence b i • u i ∈ V₁
      := this (b i) (u i) ‹u i ∈ V₁›
  By subspace_sum, ∑ i, b i • u i ∈ V₁
    := subspace_sum (U := V₁) (w := fun i ↦ b i • u i) ‹Subspace V₁› this
  By 1.34, ∀ s ∈ V₁, ∀ t ∈ V₁, s + t ∈ V₁
    := ((subspace_iff V₁).mp ‹Subspace V₁›).2.1
  Hence (∑ i, a i • v i) + ∑ i, b i • u i ∈ V₁
    := this _ ‹∑ i, a i • v i ∈ V₁› _ ‹∑ i, b i • u i ∈ V₁›
  By subspace_neg and hsum, ∑ i, c i • w i ∈ V₁
    := by rw [hsum]; exact subspace_neg ‹Subspace V₁› this
  We claim that (∀ i, c i • w i ∈ V₂)
    Let i ∈ Fin k
    We have w i ∈ V₂
      := ‹∀ i, w i ∈ V₂› i
    By 1.34, for all d ∈ F and s ∈ V₂, d • s ∈ V₂
      := ((subspace_iff V₂).mp ‹Subspace V₂›).2.2
    Hence c i • w i ∈ V₂
      := this (c i) (w i) ‹w i ∈ V₂›
  By subspace_sum, ∑ i, c i • w i ∈ V₂
    := subspace_sum (U := V₂) (w := fun i ↦ c i • w i) ‹Subspace V₂› this
  Hence ∑ i, c i • w i ∈ V₁ ∩ V₂
    := ⟨‹∑ i, c i • w i ∈ V₁›, this⟩
  Because v is a basis of (V₁ ∩ V₂), ∑ i, c i • w i ∈ span v
    := by rw [‹IsBasis v (V₁ ∩ V₂)›.2]; exact this
  Choose d ∈ Fin m → F such that ∑ i, c i • w i = ∑ i, d i • v i
    := this
  We have (∑ i, (-d i) • v i) + ∑ i, c i • w i = 0 using combination_neg
    := by rw [combination_neg, ‹∑ i, c i • w i = ∑ i, d i • v i›,
      VectorSpace.commutativity, inverse_equation]
  Because (Fin.append v w) is a basis of V₂, (Fin.append v w) is linearly independent
    := ‹IsBasis (Fin.append v w) V₂›.1
  By linIndep_append_coefficients, ∀ i, c i = 0
    := (linIndep_append_coefficients (u := v) (w := w) this (a := fun i ↦ -d i) (b := c)
      ‹(∑ i, (-d i) • v i) + ∑ i, c i • w i = 0›).2
  We claim that (∀ i, c i • w i = 0)
    Let i ∈ Fin k
    By 1.30, c i • w i = 0
      := by rw [‹∀ i, c i = 0› i, zero_smul]
  We have ∑ i, c i • w i = ∑ _i : Fin k, 0 using sum_equal
    := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  Hence ∑ i, c i • w i = 0 using sum_zero
    := by rw [this, sum_zero (A := V) Finset.univ]
  Hence (∑ i, a i • v i) + ∑ i, b i • u i = 0
    := by rw [← ‹(∑ i, a i • v i) + (∑ i, b i • u i) + ∑ i, c i • w i = 0›,
      this, VectorSpace.additive_identity]
  By linIndep_append_coefficients, (∀ i, a i = 0) ∧ (∀ i, b i = 0)
    := linIndep_append_coefficients (u := v) (w := u) ‹IsBasis (Fin.append v u) V₁›.1 (a := a) (b := b) this
  Hence for all q ∈ Fin (m + j), t (Fin.castAdd k q) = 0
    := Fin.addCases ‹(∀ i, a i = 0) ∧ (∀ i, b i = 0)›.1 ‹(∀ i, a i = 0) ∧ (∀ i, b i = 0)›.2
  Thus ∀ i, t i = 0, as desired
    := Fin.addCases this ‹∀ i, c i = 0›

end Corpus.Axler
