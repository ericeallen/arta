import Corpus.Axler.Ch3D
import Corpus.Axler.QuotientCarriers

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open scoped BigOperators Classical

namespace Corpus.Axler

/-- A family of sets indexed by I, all in one universe. -/
abbrev SetFamily (I : Type*) := I → Type*

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.
Definition 3.87 productSpace (product of vector spaces)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Define productSpace X = (k : Fin m) → X k.

attribute [reducible] productSpace

section ProductOperations

Theorem 3.87(b) product_addition (addition on a product)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let u, v ∈ productSpace X.
  Then u + v = fun k ↦ u k + v k.
Proof
  Then u + v = fun k ↦ u k + v k, as desired
    := rfl

Theorem 3.87(c) product_scalar_multiplication (scalar multiplication on a product)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let a ∈ F and v ∈ productSpace X.
  Then a • v = fun k ↦ a • v k.
Proof
  Then a • v = fun k ↦ a • v k, as desired
    := rfl

Theorem 3.89 product_vector_space (product of vector spaces is a vector space)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Then (productSpace X), with the additive identity, addition and scalar multiplication,
    is a vector space over F.
Proof
  We claim that (∀ u v : productSpace X, u + v = v + u)
    Let u, v ∈ productSpace X
    We claim that (∀ k : Fin m, u k + v k = v k + u k)
      Let k ∈ Fin m
      Then u k + v k = v k + u k
        := VectorSpace.commutativity (u k) (v k)
    Then u + v = v + u
      := funext this
  We claim that (∀ u v w : productSpace X, (u + v) + w = u + (v + w))
    Let u, v, w ∈ productSpace X
    We claim that (∀ k : Fin m, (u k + v k) + w k = u k + (v k + w k))
      Let k ∈ Fin m
      Then (u k + v k) + w k = u k + (v k + w k)
        := VectorSpace.associativity (u k) (v k) (w k)
    Then (u + v) + w = u + (v + w)
      := funext this
  We claim that (∀ a b : F, ∀ v : productSpace X, (a ⋅ b) • v = a • (b • v))
    Let a, b ∈ F
    Let v ∈ productSpace X
    We claim that (∀ k : Fin m, (a ⋅ b) • v k = a • (b • v k))
      Let k ∈ Fin m
      Then (a ⋅ b) • v k = a • (b • v k)
        := VectorSpace.scalar_associativity a b (v k)
    Then (a ⋅ b) • v = a • (b • v)
      := funext this
  We claim that (∀ v : productSpace X, v + 0 = v)
    Let v ∈ productSpace X
    We claim that (∀ k : Fin m, v k + 0 = v k)
      Let k ∈ Fin m
      Then v k + 0 = v k
        := VectorSpace.additive_identity (v k)
    Then v + 0 = v
      := funext this
  We claim that (∀ v : productSpace X, ∃ w : productSpace X, v + w = 0)
    Let v ∈ productSpace X
    We claim that (∀ k : Fin m, v k + -v k = 0)
      Let k ∈ Fin m
      By inverse_equation, v k + -v k = 0
        := inverse_equation (v k)
    Take fun k ↦ -v k
    Then v + (fun k ↦ -v k) = 0
      := funext this
  We claim that (∀ v : productSpace X, 1 • v = v)
    Let v ∈ productSpace X
    We claim that (∀ k : Fin m, 1 • v k = v k)
      Let k ∈ Fin m
      Then 1 • v k = v k
        := VectorSpace.multiplicative_identity (v k)
    Then 1 • v = v
      := funext this
  We claim that (∀ a : F, ∀ u v : productSpace X, a • (u + v) = a • u + a • v)
    Let a ∈ F
    Let u, v ∈ productSpace X
    We claim that (∀ k : Fin m, a • (u k + v k) = a • u k + a • v k)
      Let k ∈ Fin m
      Then a • (u k + v k) = a • u k + a • v k
        := VectorSpace.distributivity_over_vectors a (u k) (v k)
    Then a • (u + v) = a • u + a • v
      := funext this
  We claim that (∀ a b : F, ∀ v : productSpace X, (a + b) • v = a • v + b • v)
    Let a, b ∈ F
    Let v ∈ productSpace X
    We claim that (∀ k : Fin m, (a + b) • v k = a • v k + b • v k)
      Let k ∈ Fin m
      Then (a + b) • v k = a • v k + b • v k
        := VectorSpace.distributivity_over_scalars a b (v k)
    Then (a + b) • v = a • v + b • v
      := funext this
  Then (productSpace X), with the additive identity, addition and scalar multiplication,
    is a vector space over F, as desired
    := ⟨‹∀ u v : productSpace X, u + v = v + u›,
        ‹∀ u v w : productSpace X, (u + v) + w = u + (v + w)›,
        ‹∀ a b : F, ∀ v : productSpace X, (a ⋅ b) • v = a • (b • v)›,
        ‹∀ v : productSpace X, v + 0 = v›,
        ‹∀ v : productSpace X, ∃ w : productSpace X, v + w = 0›,
        ‹∀ v : productSpace X, (1 : F) • v = v›,
        ‹∀ a : F, ∀ u v : productSpace X, a • (u + v) = a • u + a • v›, this⟩

Theorem 3.92 dim_product (dimension of a product is the sum of dimensions)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Suppose ∀ k, (Set.univ : Set (X k)) is finite-dimensional.
  Then (Set.univ : Set (productSpace X)) is finite-dimensional ∧
    dim (Set.univ : Set (productSpace X)) =
      ∑ k, dim (Set.univ : Set (X k)).
Proof
  Define d = fun k ↦ dim (Set.univ : Set (X k))
  We claim that (∀ k : Fin m, ∃ b : Fin (d k) → X k, b is a basis of (Set.univ : Set (X k)))
    Let k ∈ Fin m
    We have (Set.univ : Set (X k)) is finite-dimensional
      := ‹∀ k, IsFiniteDimensional (Set.univ : Set (X k))› k
    Choose n ∈ ℕ such that ∃ b : Fin n → X k, b is a basis of (Set.univ : Set (X k)) using 2.31
      := exists_basis this
    Choose b ∈ Fin n → X k such that b is a basis of (Set.univ : Set (X k))
      := ‹∃ b : Fin n → X k, IsBasis b Set.univ›
    By dim_eq_length, d k = n
      := dim_eq_length (U := Set.univ) (v := b) ‹IsBasis b Set.univ›
    Then ∃ b : Fin (d k) → X k, b is a basis of (Set.univ : Set (X k))
      := by rw [this]; exact ⟨b, ‹IsBasis b Set.univ›⟩
  Choose e ∈ (k : Fin m) → Fin (d k) → X k such that
      ∀ k, (e k) is a basis of (Set.univ : Set (X k))
    := Classical.axiomOfChoice this
  Define u = concat (fun k j ↦ Pi.single k (e k j))
  We claim that (∀ k : Fin m, ∀ a : F, a • (0 : X k) = 0)
    Let k ∈ Fin m
    Let a ∈ F
    By 1.31, a • (0 : X k) = 0
      := smul_zero a
  We claim that (∀ a : Fin (∑ k, d k) → F, ∀ k : Fin m,
      (∑ i, a i • u i) k = ∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • e k j)
    Let a ∈ Fin (∑ k, d k) → F
    Let k ∈ Fin m
    By sum_single_slots, (∑ i, a i • u i) k = ∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • e k j
      := sum_single_slots (b := e) (a := a) (k := k) ‹∀ k : Fin m, ∀ a : F, a • (0 : X k) = 0›
  We claim that u is linearly independent
    Let a ∈ Fin (∑ k, d k) → F
    Suppose (∑ i, a i • u i) = 0
    We claim that (∀ k : Fin m, ∀ j : Fin (d k), a (finSigmaFinEquiv ⟨k, j⟩) = 0)
      Let k ∈ Fin m
      We have (∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • e k j) = 0
        := by
          rw [← ‹∀ a : Fin (∑ k, d k) → F, ∀ k : Fin m,
            (∑ i, a i • u i) k = ∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • e k j› a k]
          exact congrFun ‹(∑ i, a i • u i) = 0› k
      Then ∀ j : Fin (d k), a (finSigmaFinEquiv ⟨k, j⟩) = 0
        := (‹∀ k, IsBasis (e k) (Set.univ : Set (X k))› k).1 _ this
    Let i ∈ Fin (∑ k, d k)
    Then a i = 0
      := by
        rw [← Arta.Almanac.FiniteSets.apply_inverse finSigmaFinEquiv i]
        exact ‹∀ k : Fin m, ∀ j : Fin (d k), a (finSigmaFinEquiv ⟨k, j⟩) = 0›
          (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2
  We claim that (∀ x : productSpace X, x ∈ span u)
    Let x ∈ productSpace X
    We claim that (∀ k : Fin m, ∃ c : Fin (d k) → F, x k = ∑ j, c j • e k j)
      Let k ∈ Fin m
      We have x k ∈ span (e k)
        := by rw [(‹∀ k, IsBasis (e k) (Set.univ : Set (X k))› k).2]; exact True.intro
      Then ∃ c : Fin (d k) → F, x k = ∑ j, c j • e k j
        := this
    Choose c ∈ (k : Fin m) → Fin (d k) → F such that ∀ k, x k = ∑ j, c k j • e k j
      := Classical.axiomOfChoice this
    Define a = concat c
    We claim that (∀ k : Fin m, x k = (∑ i, a i • u i) k)
      Let k ∈ Fin m
      We claim that (∀ j : Fin (d k), a (finSigmaFinEquiv ⟨k, j⟩) • e k j = c k j • e k j)
        Let j ∈ Fin (d k)
        By concat_at, a (finSigmaFinEquiv ⟨k, j⟩) = c k j
          := concat_at c j
        Hence a (finSigmaFinEquiv ⟨k, j⟩) • e k j = c k j • e k j
          := by rw [this]
      We have (∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • e k j) = ∑ j, c k j • e k j using sum_equal
        := sum_equal (S := Finset.univ) (fun j _ ↦ this j)
      We have (∑ i, a i • u i) k = ∑ j, c k j • e k j
        := by
          rw [‹∀ a : Fin (∑ k, d k) → F, ∀ k : Fin m,
            (∑ i, a i • u i) k = ∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • e k j› a k]
          exact this
      Hence x k = (∑ i, a i • u i) k
        := by rw [‹∀ k, x k = ∑ j, c k j • e k j› k, this]
    Then x ∈ span u
      := ⟨a, funext this⟩
  By Arta.Almanac.Sets.eq_univ_of_forall, span u = Set.univ
    := Arta.Almanac.Sets.eq_univ_of_forall this
  Then u is a basis of (Set.univ : Set (productSpace X))
    := ⟨‹LinIndep u›, this⟩
  By dim_eq_length, dim (Set.univ : Set (productSpace X)) = ∑ k, d k
    := dim_eq_length (U := Set.univ) (v := u) this
  Define N = ∑ k, d k
  Then (Set.univ : Set (productSpace X)) is finite-dimensional ∧
    dim (Set.univ : Set (productSpace X)) =
      ∑ k, dim (Set.univ : Set (X k)), as desired
    := ⟨⟨N, u, ‹IsBasis u (Set.univ : Set (productSpace X))›.2⟩, this⟩

end ProductOperations

section AmbientSpaces

Throughout, let V be a vector space over F.
Throughout, let W be a vector space over F.

section DirectSums

Throughout, let m ∈ ℕ.
Throughout, let U : Fin m → Set V, and suppose for all k ∈ Fin m, (U k) is a subspace of V.

Theorem sum_function_additive
  Let f ∈ SubspaceProduct U → SumSpaceType U.
  Suppose ∀ v : SubspaceProduct U, f v = ∑ k, (v k : V).
  Then ∀ u v : SubspaceProduct U, f (u + v) = f u + f v.
Proof
  Define P = SubspaceProduct U
  Define underlying = fun v : P ↦ fun k ↦ (v k : V)
  Let u, v ∈ P
  We have (∑ k, (u + v) k) = (∑ k, (u k : V)) + ∑ k, v k using sum_add_distrib
    := sum_add_distrib Finset.univ (underlying u) (underlying v)
  Hence (f (u + v) : V) = (f u : V) + (f v : V)
    := by rw [‹∀ v : P, (f v : V) = ∑ k, v k› (u + v),
      ‹∀ v : P, (f v : V) = ∑ k, v k› u,
      ‹∀ v : P, (f v : V) = ∑ k, v k› v]; exact this
  Then f (u + v) = f u + f v
    := Subtype.ext this

Theorem sum_function_homogeneous
  Let f ∈ SubspaceProduct U → SumSpaceType U.
  Suppose ∀ v : SubspaceProduct U, f v = ∑ k, (v k : V).
  Then ∀ a : F, ∀ v : SubspaceProduct U, f (a • v) = a • f v.
Proof
  Define P = SubspaceProduct U
  Define underlying = fun v : P ↦ fun k ↦ (v k : V)
  Let a ∈ F
  Let v ∈ P
  We have a • (0 : V) = 0 using 1.31
    := smul_zero a
  We have a • (∑ k, v k) = ∑ k, a • (v k : V) using sum_map
    := sum_map Finset.univ (f := fun x : V ↦ a • x) (underlying v) this
      (fun x y ↦ VectorSpace.distributivity_over_vectors a x y)
  Hence (f (a • v) : V) = a • (f v : V)
    := by rw [‹∀ v : P, (f v : V) = ∑ k, v k› (a • v),
      ‹∀ v : P, (f v : V) = ∑ k, v k› v]; exact this.symm
  Then f (a • v) = a • f v
    := Subtype.ext this

Theorem sum_map_exists
  ∃ T : LinearMap (SubspaceProduct U) (SumSpaceType U),
    ∀ v : SubspaceProduct U, T v = ∑ k, (v k : V).
Proof
  We claim that (∀ v : SubspaceProduct U, (∑ k, v k) ∈ sum_space U)
    Let v ∈ SubspaceProduct U
    Define w = fun k ↦ (v k : V)
    We claim that (∀ k : Fin m, w k ∈ U k)
      Let k ∈ Fin m
      Then w k ∈ U k
        := (v k).property
    Then (∑ k, v k) ∈ sum_space U
      := ⟨w, this, rfl⟩
  Define total = fun v : SubspaceProduct U ↦ ∑ k, (v k : V)
  Choose f ∈ SubspaceProduct U → SumSpaceType U such that
      ∀ v : SubspaceProduct U, f v = ∑ k, (v k : V)
    := ⟨fun v ↦ ⟨total v, ‹∀ v : SubspaceProduct U, (∑ k, (v k : V)) ∈ sum_space U› v⟩,
      fun _ ↦ rfl⟩
  We have ∀ v : SubspaceProduct U, f v = ∑ k, (v k : V), and call this values
    := ‹∀ v : SubspaceProduct U, f v = ∑ k, (v k : V)›
  Take ⟨f, sum_function_additive (m := m) (U := U) ‹∀ k, (U k) is a subspace of V› values,
    sum_function_homogeneous (m := m) (U := U) ‹∀ k, (U k) is a subspace of V› values⟩
  Then ∀ v : SubspaceProduct U, f v = ∑ k, (v k : V), as desired
    := values

Definition Γ (3.93 sum map)
  Define Γ to be the unique T ∈ LinearMap (SubspaceProduct U) (SumSpaceType U) such that
    ∀ v : SubspaceProduct U, (T v : V) = ∑ k, v k.
Proof of existence and uniqueness
  Define P = SubspaceProduct U
  Define Q = SumSpaceType U
  Choose T ∈ LinearMap P Q such that
      ∀ v : P, T v = ∑ k, (v k : V) using sum_map_exists
    := sum_map_exists (m := m) (U := U) ‹∀ k, Subspace (U k)›
  Take T
  Then ∀ v : P, T v = ∑ k, (v k : V), as desired
    := ‹∀ v : P, (T v : V) = ∑ k, v k›
  Let S ∈ LinearMap P Q
    Suppose ∀ v : P, S v = ∑ k, (v k : V)
    We claim that (∀ v : P, S v = T v)
      Let v ∈ P
      We have (S v : V) = (T v : V)
        := by rw [‹∀ v : P, (S v : V) = ∑ k, v k› v, ‹∀ v : P, (T v : V) = ∑ k, v k› v]
      Then S v = T v
        := Subtype.ext this
    By linear_map_ext, S = T, as desired
      := linear_map_ext this


noncomputable def sumMap {K : RealOrComplex} {Y : Type*} [VectorSpace Y K]
    [Arta.Standing.Scalars Y K] {n : ℕ} (S : Fin n → Set Y)
    (hS : ∀ k, Subspace (S k) := by assumption) :
    LinearMap (F := K) (SubspaceProduct S hS) (SumSpaceType S hS) :=
  _root_.Corpus.Axler.Γ (F := K) (V := Y) (m := n) S hS

Theorem sumMap_apply
  Let v ∈ SubspaceProduct U.
  Then (sumMap U) v = ∑ k, (v k : V).
Proof
  By Γ_spec, (sumMap U : SubspaceProduct U → SumSpaceType U) v = ∑ k, (v k : V)
    := Γ_spec (m := m) (U := U) ‹∀ k, Subspace (U k)› v

Theorem sumMap_surjective
  (sumMap U) is surjective.
Proof
  Let x ∈ SumSpaceType U
  Choose w ∈ Fin m → V such that (∀ k, w k ∈ U k) ∧ x = ∑ k, w k
    := x.property
  Choose v ∈ SubspaceProduct U such that ∀ k, v k = w k
    := ⟨fun k ↦ ⟨w k, ‹(∀ k, w k ∈ U k) ∧ (x : V) = ∑ k, w k›.1 k⟩,
      fun _ ↦ rfl⟩
  We have (∑ k, v k) = ∑ k, w k using sum_equal
    := sum_equal (S := Finset.univ) (fun k _ ↦ ‹∀ k, v k = w k› k)
  Take v
  By sumMap_apply, ((sumMap U) v : V) = (x : V)
    := by rw [sumMap_apply (m := m) (U := U) ‹∀ k, Subspace (U k)› v,
      ‹(∑ k, v k) = ∑ k, w k›, ‹(∀ k, w k ∈ U k) ∧ (x : V) = ∑ k, w k›.2]
  Hence (sumMap U) v = x
    := Subtype.ext this

Theorem 3.93 direct_sum_iff_injective (products and direct sums)
  (U is a direct sum) ↔ ((sumMap U) is injective).
Proof
  Define P = SubspaceProduct U
  Define Q = SumSpaceType U
  Define T = (sumMap U : LinearMap P Q)
  First suppose U is a direct sum
    By 1.45, ∀ w : Fin m → V, (∀ k, w k ∈ U k) → (∑ k, w k) = 0 → ∀ k, w k = 0
      := (direct_sum_iff ‹∀ k, Subspace (U k)›).mp this
    We claim that (∀ v ∈ null T, v = 0)
      Let v ∈ null T
      Define w = fun k ↦ (v k : V)
      We claim that (∀ k : Fin m, w k ∈ U k)
        Let k ∈ Fin m
        Then w k ∈ U k
          := (v k).property
      We have (T v : V) = 0
        := congrArg (fun x : Q ↦ (x : V)) ‹v ∈ null T›
      By sumMap_apply, (∑ k, w k) = 0
        := by rw [← this]; exact (sumMap_apply (m := m) (U := U) ‹∀ k, Subspace (U k)› v).symm
      Hence ∀ k, w k = 0
        := ‹∀ w : Fin m → V, (∀ k, w k ∈ U k) → (∑ k, w k) = 0 → ∀ k, w k = 0›
          w ‹∀ k, w k ∈ U k› this
      We claim that (∀ k : Fin m, v k = 0)
        Let k ∈ Fin m
        We have w k = 0
          := ‹∀ k, w k = 0› k
        Then v k = 0
          := Subtype.ext this
      Then v = 0
        := funext this
    By 3.10, (0 : P) ∈ null T
      := linear_map_zero T
    By Arta.Almanac.Sets.equal_singleton, null T = {0}
      := (Arta.Almanac.Sets.equal_singleton (null T) 0).mpr
        ⟨this, ‹∀ v ∈ null T, v = 0›⟩
    By 3.15, T is injective, as desired
      := (injective_iff_null T).mpr this
  Conversely, suppose T is injective
    It suffices to show ∀ w : Fin m → V,
        (∀ k, w k ∈ U k) → (∑ k, w k) = 0 → ∀ k, w k = 0 using 1.45
      := (direct_sum_iff ‹∀ k, Subspace (U k)›).mpr
    Let w ∈ Fin m → V
    Suppose ∀ k, w k ∈ U k
    Suppose (∑ k, w k) = 0
    Choose v ∈ P such that ∀ k, v k = w k
      := ⟨fun k ↦ ⟨w k, ‹∀ k, w k ∈ U k› k⟩, fun _ ↦ rfl⟩
    We have (∑ k, v k) = ∑ k, w k using sum_equal
      := sum_equal (S := Finset.univ) (fun k _ ↦ ‹∀ k, v k = w k› k)
    By sumMap_apply, ((sumMap U) v : V) = 0
      := by rw [sumMap_apply (m := m) (U := U) ‹∀ k, Subspace (U k)› v, this, ‹(∑ k, w k) = 0›]
    Hence T v = 0
      := Subtype.ext this
    By 3.10, T v =
        T 0
      := by rw [this]; exact (linear_map_zero T).symm
    Hence v = 0
      := ‹Function.Injective T› this
    Let k ∈ Fin m
    We have v k = 0
      := congrFun ‹v = 0› k
    Then w k = 0
      := by
        rw [← ‹∀ k, v k = w k› k]
        exact congrArg (fun x : SubspaceFactor U k ↦ (x : V)) this

end DirectSums

Theorem 3.94 direct_sum_iff_dim (a sum is a direct sum iff dimensions add up)
  Suppose V is finite-dimensional.
  Let m ∈ ℕ and U : Fin m → Set V.
  Suppose for all k ∈ Fin m, (U k) is a subspace of V.
  Then (U is a direct sum) ↔ dim (sum_space U) = ∑ k, dim (U k).
Proof
  Define T = (sumMap U : LinearMap (SubspaceProduct U) (SumSpaceType U))
  Define X = fun k : Fin m ↦ SubspaceFactor U k
  We claim that (∀ k : Fin m, (U k) is finite-dimensional)
    Let k ∈ Fin m
    We have (U k) is a subspace of V
      := ‹∀ k, Subspace (U k)› k
    By 2.25, (U k) is finite-dimensional
      := subspace_finite_dimensional ‹IsFiniteDimensional V› (U := U k) this
  We claim that (∀ k : Fin m, (Set.univ : Set (X k)) is finite-dimensional)
    Let k ∈ Fin m
    We have (U k) is a subspace of V
      := ‹∀ k, Subspace (U k)› k
    We have (U k) is finite-dimensional
      := ‹∀ k, IsFiniteDimensional (U k)› k
    By restricted_space_finite_dimension, (Set.univ : Set (X k)) is finite-dimensional
      := (restricted_space_finite_dimension (U := U k) ‹Subspace (U k)› this).1
  By 3.92, (Set.univ : Set (SubspaceProduct U)) is finite-dimensional ∧
      dim (Set.univ : Set (SubspaceProduct U)) =
        ∑ k, dim (Set.univ : Set (X k))
    := @dim_product F m X
      (fun k ↦ subspaceVectorSpace (U k) (‹∀ k, Subspace (U k)› k)) this
  We have (Set.univ : Set (SubspaceProduct U)) is finite-dimensional
    := this.1
  We claim that (∀ k : Fin m, dim (Set.univ : Set (X k)) = dim (U k))
    Let k ∈ Fin m
    We have (U k) is a subspace of V
      := ‹∀ k, Subspace (U k)› k
    We have (U k) is finite-dimensional
      := ‹∀ k, IsFiniteDimensional (U k)› k
    By restricted_space_finite_dimension, dim (Set.univ : Set (X k)) = dim (U k)
      := (restricted_space_finite_dimension (U := U k) ‹Subspace (U k)› this).2
  Hence dim (Set.univ : Set (SubspaceProduct U)) = ∑ k, dim (U k) using sum_equal
    := by
      rw [‹IsFiniteDimensional (Set.univ : Set (SubspaceProduct U)) ∧
        dim (Set.univ : Set (SubspaceProduct U)) =
          ∑ k, dim (Set.univ : Set (X k))›.2]
      exact sum_equal (S := Finset.univ) (fun k _ ↦ this k)
  By 1.40, (sum_space U) is a subspace of V
    := (sum_smallest ‹∀ k, Subspace (U k)›).1
  By 2.25, (sum_space U) is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› (U := sum_space U) this
  By restricted_space_finite_dimension, dim (Set.univ : Set (SumSpaceType U)) = dim (sum_space U)
    := (restricted_space_finite_dimension (U := sum_space U) ‹Subspace (sum_space U)› this).2
  By sumMap_surjective, T is surjective
    := sumMap_surjective (m := m) (U := U) ‹∀ k, Subspace (U k)›
  By range_eq_univ, range T = Set.univ
    := (range_eq_univ T).mp this
  By 3.21, dim (Set.univ : Set (SubspaceProduct U)) =
      dim (null T) + dim (range T)
    := (fundamental_theorem ‹IsFiniteDimensional (Set.univ : Set (SubspaceProduct U))› T).2
  Hence (∑ k, dim (U k)) = dim (null T) + dim (sum_space U)
    := by
      rw [‹dim (Set.univ : Set (SubspaceProduct U)) = ∑ k, dim (U k)›,
        ‹range T = Set.univ›,
        ‹dim (Set.univ : Set (SumSpaceType U)) = dim (sum_space U)›] at this
      exact this
  By 3.13, (null T) is a subspace of (SubspaceProduct U)
    := null_subspace T
  By 2.25, (null T) is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional (Set.univ : Set (SubspaceProduct U))›
      (U := null T) this
  By dimension_zero_iff, dim (null T) = 0 ↔ null T = {0}
    := dimension_zero_iff (U := null T) ‹Subspace (null T)› this
  By 3.93 and 3.15, (U is a direct sum) ↔ dim (null T) = 0
    := by
      rw [direct_sum_iff_injective (m := m) (U := U) ‹∀ k, Subspace (U k)›, this]
      exact injective_iff_null T
  Hence (U is a direct sum) ↔ dim (sum_space U) = ∑ k, dim (U k), as desired
    := by rw [this]; omega

Definition 3.95 translate (sum of a vector and a subset)
  Let v ∈ V and U ⊆ V.
  Define translate v U = {x : V | ∃ u ∈ U, x = v + u}.

Definition 3.97 IsTranslate (translate)
  Let S, U ⊆ V.
  S is a translate of U iff ∃ v : V, S = translate v U.

Definition 3.99 quotient_space (quotient space)
  Let U ⊆ V.
  Define quotient_space U = {S : Set V | ∃ v : V, S = translate v U}.

end AmbientSpaces

namespace QuotientNotation

Definition quotientCarrier (carrier of the quotient space)
  Let V be a vector space over F.
  Let U ⊆ V.
  Define V / U = {S : Set V // ∃ v : V, S = {x : V | ∃ u ∈ U, x = v + u}}.

attribute [reducible] quotientCarrier

end QuotientNotation

-- A second reading of `/` would change how later chapters' divisions take their casts.
open scoped QuotientNotation

def coset {F : RealOrComplex} {V : Type*} [VectorSpace V F]
    [Arta.Standing.Scalars V F] (U : Set V) (v : V) : V / U :=
  ⟨{x : V | ∃ u ∈ U, x = v + u}, ⟨v, rfl⟩⟩

abbrev NullQuotientType {F : RealOrComplex} {V W : Type*} [VectorSpace V F] [VectorSpace W F]
    (T : LinearMap V W) := V / null T

def nullCoset {F : RealOrComplex} {V W : Type*} [VectorSpace V F] [VectorSpace W F]
    (T : LinearMap V W) (v : V) : NullQuotientType T :=
  ⟨{x : V | ∃ u ∈ null T, x = v + u}, ⟨v, rfl⟩⟩

section QuotientOperations

Throughout, let V be a vector space over F.
Throughout, let W be a vector space over F.

section QuotientSpaces

Throughout, let U ⊆ V, and suppose U is a subspace of V.

Theorem translate_subset
  Let v, w ∈ V.
  Suppose v - w ∈ U.
  Then translate v U ⊆ translate w U.
Proof
  Let x ∈ translate v U
  Choose u ∈ V such that u ∈ U ∧ x = v + u
    := ‹x ∈ translate v U›
  By 1.34, ∀ y₁ ∈ U, ∀ y₂ ∈ U, y₁ + y₂ ∈ U
    := ((subspace_iff U).mp ‹Subspace U›).2.1
  Hence (v - w) + u ∈ U
    := this (v - w) ‹v - w ∈ U› u ‹u ∈ U ∧ x = v + u›.1
  By rearrange_difference, x = w + ((v - w) + u)
    := by rw [‹u ∈ U ∧ x = v + u›.2, rearrange_difference v w u]
  Then x ∈ translate w U
    := ⟨(v - w) + u, ‹(v - w) + u ∈ U›, this⟩

Theorem 3.101 translates_equal_or_disjoint (two translates of a subspace are equal or disjoint)
  Let v, w ∈ V.
  Then the following are equivalent:
    (a) v - w ∈ U;
    (b) translate v U = translate w U;
    (c) translate v U ∩ translate w U ≠ ∅.
Proof
  First suppose (a) holds
    By translate_subset, translate v U ⊆ translate w U
      := translate_subset (U := U) ‹Subspace U› this
    By subspace_neg, -(v - w) ∈ U
      := subspace_neg ‹Subspace U› ‹v - w ∈ U›
    By reverse_difference, w - v ∈ U
      := by rw [reverse_difference]; exact this
    By translate_subset, translate w U ⊆ translate v U
      := translate_subset (U := U) ‹Subspace U› (v := w) (w := v) this
    By Arta.Almanac.Sets.subset_antisymm, translate v U = translate w U,
        proving that (a) implies (b)
      := Arta.Almanac.Sets.subset_antisymm ‹translate v U ⊆ translate w U› this
  Now suppose (b) holds
    By 1.34, 0 ∈ U
      := ((subspace_iff U).mp ‹Subspace U›).1
    We have w ∈ translate w U
      := ⟨0, this, (VectorSpace.additive_identity w).symm⟩
    Hence w ∈ translate v U
      := by rw [‹translate v U = translate w U›]; exact this
    Hence w ∈ translate v U ∩ translate w U
      := ⟨this, ‹w ∈ translate w U›⟩
    By Arta.Almanac.Sets.nonempty_iff_ne_empty, translate v U ∩ translate w U ≠ ∅, proving that (b) implies (c)
      := (Arta.Almanac.Sets.nonempty_iff_ne_empty _).mp ⟨w, this⟩
  Now suppose (c) holds
    By Arta.Almanac.Sets.nonempty_iff_ne_empty, ∃ x : V, x ∈ translate v U ∩ translate w U
      := (Arta.Almanac.Sets.nonempty_iff_ne_empty _).mpr this
    Choose x ∈ V such that x ∈ translate v U ∩ translate w U
      := this
    Choose u₁ ∈ V such that u₁ ∈ U ∧ x = v + u₁
      := ‹x ∈ translate v U ∩ translate w U›.1
    Choose u₂ ∈ V such that u₂ ∈ U ∧ x = w + u₂
      := ‹x ∈ translate v U ∩ translate w U›.2
    We have v + u₁ = w + u₂
      := ‹u₁ ∈ U ∧ x = v + u₁›.2.symm.trans ‹u₂ ∈ U ∧ x = w + u₂›.2
    By difference_of_equal_sums, v - w = u₂ - u₁
      := difference_of_equal_sums this
    By subspace_sub, u₂ - u₁ ∈ U
      := subspace_sub ‹Subspace U› ‹u₂ ∈ U ∧ x = w + u₂›.1
        ‹u₁ ∈ U ∧ x = v + u₁›.1
    Hence v - w ∈ U, proving that (c) implies (a)
      := by rw [‹v - w = u₂ - u₁›]; exact this
  This completes the proof

Theorem scalar_difference
  Let a ∈ F and v, w ∈ V.
  Then a • (v - w) = a • v - a • w.
Proof
  We have a • w + a • (-w) = a • (w + -w)
    := (VectorSpace.distributivity_over_vectors a w (-w)).symm
  By inverse_equation and 1.31, a • w + a • (-w) = 0
    := by rw [this, inverse_equation w, smul_zero a]
  By 1.28, a • (-w) = -(a • w)
    := neg_unique (a • w) (a • (-w)) this
  Then a • (v - w) = a • v + a • (-w)
                     := VectorSpace.distributivity_over_vectors a v (-w)
                   = a • v - a • w
                     := congrArg (fun z : V ↦ a • v + z) this

Theorem translate_add
  Let v₁, v₂, w₁, w₂ ∈ V.
  Suppose translate v₁ U = translate v₂ U and translate w₁ U = translate w₂ U.
  Then translate (v₁ + w₁) U = translate (v₂ + w₂) U.
Proof
  By 3.101, v₁ - v₂ ∈ U
    := (translates_equal_or_disjoint (U := U) ‹Subspace U› v₁ v₂).1.mpr ‹translate v₁ U = translate v₂ U›
  By 3.101, w₁ - w₂ ∈ U
    := (translates_equal_or_disjoint (U := U) ‹Subspace U› w₁ w₂).1.mpr ‹translate w₁ U = translate w₂ U›
  By 1.34, ∀ y₁ ∈ U, ∀ y₂ ∈ U, y₁ + y₂ ∈ U
    := ((subspace_iff U).mp ‹Subspace U›).2.1
  Hence (v₁ - v₂) + (w₁ - w₂) ∈ U
    := this (v₁ - v₂) ‹v₁ - v₂ ∈ U› (w₁ - w₂) ‹w₁ - w₂ ∈ U›
  By difference_of_sums, (v₁ + w₁) - (v₂ + w₂) ∈ U
    := by rw [difference_of_sums]; exact this
  By 3.101, translate (v₁ + w₁) U = translate (v₂ + w₂) U
    := (translates_equal_or_disjoint (U := U) ‹Subspace U› (v₁ + w₁) (v₂ + w₂)).1.mp this

Theorem translate_smul
  Let a ∈ F and v, w ∈ V.
  Suppose translate v U = translate w U.
  Then translate (a • v) U = translate (a • w) U.
Proof
  By 3.101, v - w ∈ U
    := (translates_equal_or_disjoint (U := U) ‹Subspace U› v w).1.mpr ‹translate v U = translate w U›
  By 1.34, for all c ∈ F and y ∈ U, c • y ∈ U
    := ((subspace_iff U).mp ‹Subspace U›).2.2
  Hence a • (v - w) ∈ U
    := this a (v - w) ‹v - w ∈ U›
  By scalar_difference, a • v - a • w ∈ U
    := by rw [← scalar_difference]; exact this
  By 3.101, translate (a • v) U = translate (a • w) U
    := (translates_equal_or_disjoint (U := U) ‹Subspace U› (a • v) (a • w)).1.mp this

Theorem translate_zero
  translate 0 U = U.
Proof
  We claim that translate 0 U ⊆ U
    Let x ∈ translate 0 U
    Choose u ∈ V such that u ∈ U ∧ x = 0 + u
      := ‹x ∈ translate (0 : V) U›
    We have x = u
      := by rw [‹u ∈ U ∧ x = 0 + u›.2, VectorSpace.commutativity 0 u, VectorSpace.additive_identity u]
    Then x ∈ U
      := by rw [this]; exact ‹u ∈ U ∧ x = 0 + u›.1
  We claim that U ⊆ translate 0 U
    Let x ∈ U
    We have x = 0 + x
      := by rw [VectorSpace.commutativity 0 x, VectorSpace.additive_identity x]
    Then x ∈ translate 0 U
      := ⟨x, ‹x ∈ U›, this⟩
  By Arta.Almanac.Sets.subset_antisymm, translate 0 U = U
    := Arta.Almanac.Sets.subset_antisymm ‹translate (0 : V) U ⊆ U› this

Definition 3.102 quotient_addition (addition on the quotient space)
  Let x, y ∈ (V / U).
  Define quotient_addition x y to be the unique z ∈ (V / U) such that
    ∀ v w : V, (x : Set V) = translate v U → (y : Set V) = translate w U →
      (z : Set V) = translate (v + w) U.
Proof of existence and uniqueness
  Choose v ∈ V such that x = translate v U
    := x.property
  Choose w ∈ V such that y = translate w U
    := y.property
  Choose z ∈ (V / U) such that z = translate (v + w) U
    := ⟨⟨translate (v + w) U, ⟨v + w, rfl⟩⟩, rfl⟩
  We claim that (∀ v' w' : V, x = translate v' U → y = translate w' U →
      z = translate (v' + w') U)
    Let v', w' ∈ V
    Suppose x = translate v' U
    Suppose y = translate w' U
    We have translate v U = translate v' U
      := ‹(x : Set V) = translate v U›.symm.trans ‹(x : Set V) = translate v' U›
    We have translate w U = translate w' U
      := ‹(y : Set V) = translate w U›.symm.trans ‹(y : Set V) = translate w' U›
    By translate_add, translate (v + w) U = translate (v' + w') U
      := translate_add (U := U) ‹Subspace U› ‹translate v U = translate v' U› this
    Then z = translate (v' + w') U
      := ‹(z : Set V) = translate (v + w) U›.trans this
  Take z
  Then ∀ v w : V, x = translate v U → y = translate w U →
      z = translate (v + w) U, as desired
    := this
  Let z' ∈ (V / U)
    Suppose ∀ v w : V, x = translate v U → y = translate w U →
      z' = translate (v + w) U
    We have (z' : Set V) = (z : Set V)
      := by rw [this v w ‹(x : Set V) = translate v U› ‹(y : Set V) = translate w U›,
        ‹(z : Set V) = translate (v + w) U›]
    Then z' = z, as desired
      := Subtype.ext this

Definition 3.102(b) quotient_scalar_multiplication (scalar multiplication on the quotient space)
  Let a ∈ F and x ∈ (V / U).
  Define quotient_scalar_multiplication a x to be the unique y ∈ (V / U) such that
    ∀ v : V, (x : Set V) = translate v U → (y : Set V) = translate (a • v) U.
Proof of existence and uniqueness
  Choose v ∈ V such that x = translate v U
    := x.property
  Choose y ∈ (V / U) such that y = translate (a • v) U
    := ⟨⟨translate (a • v) U, ⟨a • v, rfl⟩⟩, rfl⟩
  We claim that (∀ w : V, x = translate w U → y = translate (a • w) U)
    Let w ∈ V
    Suppose x = translate w U
    We have translate v U = translate w U
      := ‹(x : Set V) = translate v U›.symm.trans this
    By translate_smul, translate (a • v) U = translate (a • w) U
      := translate_smul (U := U) ‹Subspace U› a this
    Then y = translate (a • w) U
      := ‹(y : Set V) = translate (a • v) U›.trans this
  Take y
  Then ∀ v : V, x = translate v U → y = translate (a • v) U, as desired
    := this
  Let y' ∈ (V / U)
    Suppose ∀ v : V, x = translate v U → y' = translate (a • v) U
    We have (y' : Set V) = (y : Set V)
      := by rw [this v ‹(x : Set V) = translate v U›, ‹(y : Set V) = translate (a • v) U›]
    Then y' = y, as desired
      := Subtype.ext this

Definition quotient_zero (3.103 additive identity of the quotient space)
  Define quotient_zero to be the unique x ∈ (V / U) such that x = U.
Proof of existence and uniqueness
  Choose x ∈ (V / U) such that x = translate 0 U
    := ⟨⟨translate (0 : V) U, ⟨0, rfl⟩⟩, rfl⟩
  By translate_zero, x = U
    := by rw [‹(x : Set V) = translate (0 : V) U›, translate_zero (U := U) ‹Subspace U›]
  Take x
  Then x = U, as desired
    := this
  Let y ∈ (V / U)
    Suppose y = U
    We have (y : Set V) = (x : Set V)
      := by rw [this, ‹x = U›]
    Then y = x, as desired
      := Subtype.ext this

@[inherits_structure, instance_reducible]
noncomputable def quotientZero : Zero (V / U) :=
  ⟨_root_.Corpus.Axler.quotient_zero U ‹Subspace U›⟩

@[inherits_structure, instance_reducible]
noncomputable def quotientAdd : Add (V / U) :=
  ⟨_root_.Corpus.Axler.quotient_addition U ‹Subspace U›⟩

@[inherits_structure, instance_reducible]
noncomputable def quotientSMul : SMul F (V / U) :=
  ⟨_root_.Corpus.Axler.quotient_scalar_multiplication U ‹Subspace U›⟩

Theorem quotient_coset_add
  Let v, w ∈ V.
  Then coset U v + coset U w = coset U (v + w).
Proof
  By quotient_addition_spec, ((coset U v + coset U w : (V / U)) : Set V) = translate (v + w) U
    := quotient_addition_spec U ‹Subspace U› (coset U v) (coset U w) v w rfl rfl
  Hence coset U v + coset U w = coset U (v + w)
    := Subtype.ext this

Theorem quotient_coset_smul
  Let a ∈ F.
  Let v ∈ V.
  Then a • coset U v = coset U (a • v).
Proof
  By quotient_scalar_multiplication_spec, ((a • coset U v : (V / U)) : Set V) = translate (a • v) U
    := quotient_scalar_multiplication_spec U ‹Subspace U› a (coset U v) v rfl
  Hence a • coset U v = coset U (a • v)
    := Subtype.ext this

Theorem quotient_coset_zero
  coset U 0 = 0.
Proof
  By quotient_zero_spec, ((0 : (V / U)) : Set V) = U
    := quotient_zero_spec U ‹Subspace U›
  By translate_zero, ((coset U 0 : (V / U)) : Set V) = ((0 : (V / U)) : Set V)
    := by rw [this]; exact translate_zero (U := U) ‹Subspace U›
  Hence coset U 0 = 0
    := Subtype.ext this

Theorem quotient_representative
  Let x ∈ (V / U).
  Then ∃ v : V, x = coset U v.
Proof
  Choose v ∈ V such that x = translate v U
    := x.property
  Then ∃ v : V, x = coset U v
    := ⟨v, Subtype.ext ‹(x : Set V) = translate v U›⟩

Theorem 3.103 quotient_vector_space (quotient space is a vector space)
  (V / U), with the additive identity, addition and scalar multiplication,
    is a vector space over F.
Proof
  We claim that (∀ x y : (V / U), x + y = y + x)
    Let x, y ∈ (V / U)
    Choose v ∈ V such that x = coset U v using quotient_representative
      := quotient_representative (U := U) ‹Subspace U› x
    Choose w ∈ V such that y = coset U w using quotient_representative
      := quotient_representative (U := U) ‹Subspace U› y
    By quotient_coset_add, x + y = y + x
      := by rw [‹x = coset U v›, ‹y = coset U w›, quotient_coset_add (U := U) ‹Subspace U›, quotient_coset_add (U := U) ‹Subspace U›, VectorSpace.commutativity]
  We claim that (∀ x y z : (V / U), (x + y) + z = x + (y + z))
    Let x, y, z ∈ (V / U)
    Choose v ∈ V such that x = coset U v using quotient_representative
      := quotient_representative (U := U) ‹Subspace U› x
    Choose w ∈ V such that y = coset U w using quotient_representative
      := quotient_representative (U := U) ‹Subspace U› y
    Choose r ∈ V such that z = coset U r using quotient_representative
      := quotient_representative (U := U) ‹Subspace U› z
    By quotient_coset_add, (x + y) + z = x + (y + z)
      := by rw [‹x = coset U v›, ‹y = coset U w›, ‹z = coset U r›, quotient_coset_add (U := U) ‹Subspace U›, quotient_coset_add (U := U) ‹Subspace U›, quotient_coset_add (U := U) ‹Subspace U›, quotient_coset_add (U := U) ‹Subspace U›, VectorSpace.associativity]
  We claim that (∀ a b : F, ∀ x : (V / U), (a ⋅ b) • x = a • (b • x))
    Let a, b ∈ F
    Let x ∈ (V / U)
    Choose v ∈ V such that x = coset U v using quotient_representative
      := quotient_representative (U := U) ‹Subspace U› x
    By quotient_coset_smul, (a ⋅ b) • x = a • (b • x)
      := by rw [‹x = coset U v›, quotient_coset_smul (U := U) ‹Subspace U›, quotient_coset_smul (U := U) ‹Subspace U›, quotient_coset_smul (U := U) ‹Subspace U›, VectorSpace.scalar_associativity]
  We claim that (∀ x : (V / U), x + 0 = x)
    Let x ∈ (V / U)
    Choose v ∈ V such that x = coset U v using quotient_representative
      := quotient_representative (U := U) ‹Subspace U› x
    By quotient_coset_add and quotient_coset_zero, x + 0 = x
      := by rw [‹x = coset U v›, ← quotient_coset_zero (U := U) ‹Subspace U›, quotient_coset_add (U := U) ‹Subspace U›, VectorSpace.additive_identity]
  We claim that (∀ x : (V / U), ∃ y : (V / U), x + y = 0)
    Let x ∈ (V / U)
    Choose v ∈ V such that x = coset U v using quotient_representative
      := quotient_representative (U := U) ‹Subspace U› x
    Take coset U (-v)
    By quotient_coset_add and quotient_coset_zero, x + coset U (-v) = 0
      := by rw [‹x = coset U v›, quotient_coset_add (U := U) ‹Subspace U›, inverse_equation, quotient_coset_zero (U := U) ‹Subspace U›]
  We claim that (∀ x : (V / U), (1 : F) • x = x)
    Let x ∈ (V / U)
    Choose v ∈ V such that x = coset U v using quotient_representative
      := quotient_representative (U := U) ‹Subspace U› x
    By quotient_coset_smul, (1 : F) • x = x
      := by rw [‹x = coset U v›, quotient_coset_smul (U := U) ‹Subspace U›, VectorSpace.multiplicative_identity]
  We claim that (∀ a : F, ∀ x y : (V / U), a • (x + y) = a • x + a • y)
    Let a ∈ F
    Let x, y ∈ (V / U)
    Choose v ∈ V such that x = coset U v using quotient_representative
      := quotient_representative (U := U) ‹Subspace U› x
    Choose w ∈ V such that y = coset U w using quotient_representative
      := quotient_representative (U := U) ‹Subspace U› y
    By quotient_coset_add and quotient_coset_smul, a • (x + y) = a • x + a • y
      := by rw [‹x = coset U v›, ‹y = coset U w›, quotient_coset_add (U := U) ‹Subspace U›, quotient_coset_smul (U := U) ‹Subspace U›, quotient_coset_smul (U := U) ‹Subspace U›, quotient_coset_smul (U := U) ‹Subspace U›, quotient_coset_add (U := U) ‹Subspace U›, VectorSpace.distributivity_over_vectors]
  We claim that (∀ a b : F, ∀ x : (V / U), (a + b) • x = a • x + b • x)
    Let a, b ∈ F
    Let x ∈ (V / U)
    Choose v ∈ V such that x = coset U v using quotient_representative
      := quotient_representative (U := U) ‹Subspace U› x
    By quotient_coset_add and quotient_coset_smul, (a + b) • x = a • x + b • x
      := by rw [‹x = coset U v›, quotient_coset_smul (U := U) ‹Subspace U›, quotient_coset_smul (U := U) ‹Subspace U›, quotient_coset_smul (U := U) ‹Subspace U›, quotient_coset_add (U := U) ‹Subspace U›, VectorSpace.distributivity_over_scalars]
  Then (V / U), with the additive identity, addition and scalar multiplication,
    is a vector space over F, as desired
    := ⟨‹∀ x y : (V / U), x + y = y + x›,
        ‹∀ x y z : (V / U), (x + y) + z = x + (y + z)›,
        ‹∀ a b : F, ∀ x : (V / U), (a ⋅ b) • x = a • (b • x)›,
        ‹∀ x : (V / U), x + 0 = x›,
        ‹∀ x : (V / U), ∃ y : (V / U), x + y = 0›,
        ‹∀ x : (V / U), (1 : F) • x = x›,
        ‹∀ a : F, ∀ x y : (V / U), a • (x + y) = a • x + a • y›,
        ‹∀ a b : F, ∀ x : (V / U), (a + b) • x = a • x + b • x›⟩

@[inherits_structure, instance_reducible]
noncomputable def quotientInheritedStructure (S : Set V) (hS : Subspace S) :
    VectorSpace (V / S) F := by
  letI : Arta.Structures.Holds (Subspace S) := ⟨hS⟩
  exact _root_.Corpus.Axler.quotient_vector_space (U := S)

/-- The null space is a subspace by 3.13, so its quotient has the proved operations. -/
noncomputable instance nullQuotientVectorSpace {K : RealOrComplex} {Y Z : Type*}
    [VectorSpace Y K] [VectorSpace Z K] (T : LinearMap (F := K) Y Z) :
    VectorSpace (Y / null T) K :=
  quotientInheritedStructure (null T) (null_subspace T)

Definition 3.104 π (quotient map)
  Define π to be the unique T ∈ LinearMap V (V / U) such that
    ∀ v : V, (T v : Set V) = translate v U.
Proof of existence and uniqueness
  We claim that (∀ v w : V, coset U (v + w) = coset U v + coset U w)
    Let v, w ∈ V
    By quotient_coset_add, coset U (v + w) = coset U v + coset U w
      := (quotient_coset_add (U := U) ‹Subspace U› v w).symm
  We claim that (∀ a : F, ∀ v : V, coset U (a • v) = a • coset U v)
    Let a ∈ F
    Let v ∈ V
    By quotient_coset_smul, coset U (a • v) = a • coset U v
      := (quotient_coset_smul (U := U) ‹Subspace U› a v).symm
  Choose P ∈ LinearMap V (V / U) such that
      ∀ v : V, P v = translate v U
    := ⟨⟨coset U, ‹∀ v w : V, coset U (v + w) = coset U v + coset U w›,
      ‹∀ a : F, ∀ v : V, coset U (a • v) = a • coset U v›⟩, fun _ ↦ rfl⟩
  Take P
  Then ∀ v : V, P v = translate v U, as desired
    := ‹∀ v : V, (P v : Set V) = translate v U›
  Let T ∈ LinearMap V (V / U)
    Suppose ∀ v : V, T v = translate v U
    We claim that (∀ v : V, T v = P v)
      Let v ∈ V
      We have (T v : Set V) = (P v : Set V)
        := by rw [‹∀ v : V, (T v : Set V) = translate v U› v, ‹∀ v : V, (P v : Set V) = translate v U› v]
      Then T v = P v
        := Subtype.ext this
    By linear_map_ext, T = P, as desired
      := linear_map_ext this

noncomputable def quotientMap {K : RealOrComplex} {Y : Type*} [VectorSpace Y K]
    [Arta.Standing.Scalars Y K] (S : Set Y) (hS : Subspace S := by all_goals assumption) :
    LinearMap (F := K) Y (Y / S) :=
  _root_.Corpus.Axler.π (F := K) (V := Y) S hS

Theorem quotient_map_apply
  Let v ∈ V.
  Then (quotientMap U) v = coset U v.
Proof
  By π_spec, ((quotientMap U) v : Set V) = translate v U
    := π_spec U ‹Subspace U› v
  Hence (quotientMap U) v = coset U v
    := Subtype.ext this

Theorem quotient_map_null
  null (quotientMap U) = U.
Proof
  We claim that (∀ v : V, v ∈ null (quotientMap U) ↔ v ∈ U)
    Let v ∈ V
    First suppose v ∈ null (quotientMap U)
      By quotient_map_apply and quotient_coset_zero, coset U v = coset U 0
        := by
          rw [← quotient_map_apply (U := U) ‹Subspace U› v, quotient_coset_zero (U := U) ‹Subspace U›]
          exact this
      We have translate v U = translate 0 U
        := congrArg Subtype.val this
      By 3.101, v - 0 ∈ U
        := (translates_equal_or_disjoint (U := U) ‹Subspace U› v 0).1.mpr this
      By subtract_zero, v ∈ U, as desired
        := by rw [subtract_zero] at this; exact this
    Conversely, suppose v ∈ U
      By subtract_zero, v - 0 ∈ U
        := by rw [subtract_zero]; exact this
      By 3.101, translate v U = translate 0 U
        := (translates_equal_or_disjoint (U := U) ‹Subspace U› v 0).1.mp this
      We have coset U v = coset U 0
        := Subtype.ext this
      By quotient_map_apply and quotient_coset_zero, (quotientMap U) v = 0
        := by rw [quotient_map_apply (U := U) ‹Subspace U› v, this,
          quotient_coset_zero (U := U) ‹Subspace U›]
      Hence v ∈ null (quotientMap U), as desired
        := this
  We claim that (∀ v : V, (v ∈ null (quotientMap U)) = (v ∈ U))
    Let v ∈ V
    We have v ∈ null (quotientMap U) ↔ v ∈ U
      := ‹∀ v : V, v ∈ null (quotientMap U) ↔ v ∈ U› v
    Then (v ∈ null (quotientMap U)) = (v ∈ U)
      := propext this
  Then null (quotientMap U) = U
    := Arta.Almanac.Sets.equal_of_membership_eq this

Theorem quotient_map_range
  range (quotientMap U) = Set.univ.
Proof
  It suffices to show (∀ x : (V / U), x ∈ range (quotientMap U)) using Arta.Almanac.Sets.eq_univ_of_forall
    := Arta.Almanac.Sets.eq_univ_of_forall
  Let x ∈ (V / U)
  Choose v ∈ V such that x = coset U v using quotient_representative
    := quotient_representative (U := U) ‹Subspace U› x
  By quotient_map_apply, x ∈ range (quotientMap U)
    := ⟨v, by rw [quotient_map_apply (U := U) ‹Subspace U› v, ‹x = coset U v›]⟩

Theorem 3.105 dim_quotient (dimension of quotient space)
  Suppose V is finite-dimensional.
  Then (V / U) is finite-dimensional ∧
    dim (V / U) =
      (dim V : ℤ) - dim U.
Proof
  By quotient_map_null, null (quotientMap U) = U
    := quotient_map_null (U := U) ‹Subspace U›
  By quotient_map_range, range (quotientMap U) = Set.univ
    := quotient_map_range (U := U) ‹Subspace U›
  By 3.21, (range (quotientMap U)) is finite-dimensional
    := (fundamental_theorem ‹IsFiniteDimensional V› (quotientMap U)).1
  Hence (V / U) is finite-dimensional
    := by rw [‹range (quotientMap U) = Set.univ›] at this; exact this
  By 3.21, dim V = dim (null (quotientMap U)) + dim (range (quotientMap U))
    := (fundamental_theorem ‹IsFiniteDimensional V› (quotientMap U)).2
  Hence dim V = dim U + dim (V / U)
    := by rw [‹null (quotientMap U) = U›, ‹range (quotientMap U) = Set.univ›] at this; exact this
  Then (V / U) is finite-dimensional ∧
      dim (V / U) =
        (dim V : ℤ) - dim U, as desired
    := ⟨‹IsFiniteDimensional (V / U)›, by omega⟩

end QuotientSpaces

noncomputable def nullQuotientMap (T : LinearMap V W) :
    LinearMap V (NullQuotientType T) :=
  _root_.Corpus.Axler.π (null T) (null_subspace T)

Theorem tilde_well_defined
  Let T be a linear map from V to W.
  Let u, v ∈ V.
  Suppose nullCoset T u = nullCoset T v.
  Then T u = T v.
Proof
  By 3.13, (null T) is a subspace of V
    := null_subspace T
  We have translate u (null T) = translate v (null T)
    := congrArg Subtype.val ‹nullCoset T u = nullCoset T v›
  By 3.101, u - v ∈ null T
    := (translates_equal_or_disjoint (U := null T) ‹Subspace (null T)› u v).1.mpr this
  By linear_map_sub, T u - T v = 0
    := by rw [← linear_map_sub T u v]; exact this
  By sub_eq_zero, T u = T v
    := (sub_eq_zero (T u) (T v)).mp this

Definition 3.106 tilde (linear map induced on the quotient by the null space)
  Let T be a linear map from V to W.
  Define tilde T to be the unique S ∈ LinearMap (NullQuotientType T) W such that
    ∀ v : V, S (nullCoset T v) = T v.
Proof of existence and uniqueness
  By 3.13, (null T) is a subspace of V
    := null_subspace T
  We claim that (∀ x : NullQuotientType T, ∃ w : W, ∀ v : V, x = nullCoset T v → w = T v)
    Let x ∈ NullQuotientType T
    Choose u ∈ V such that x = nullCoset T u using quotient_representative
      := quotient_representative (U := null T) ‹Subspace (null T)› x
    Take T u
    Let v ∈ V
    Suppose x = nullCoset T v
    We have nullCoset T u = nullCoset T v
      := ‹x = nullCoset T u›.symm.trans this
    By tilde_well_defined, T u = T v
      := tilde_well_defined this
  Choose f ∈ NullQuotientType T → W such that ∀ x : NullQuotientType T, ∀ v : V,
      x = nullCoset T v → f x = T v
    := Classical.axiomOfChoice this
  We claim that (∀ x y : NullQuotientType T, f (x + y) = f x + f y)
    Let x, y ∈ NullQuotientType T
    Choose v ∈ V such that x = nullCoset T v using quotient_representative
      := quotient_representative (U := null T) ‹Subspace (null T)› x
    Choose w ∈ V such that y = nullCoset T w using quotient_representative
      := quotient_representative (U := null T) ‹Subspace (null T)› y
    By quotient_coset_add, x + y = nullCoset T (v + w)
      := by rw [‹x = nullCoset T v›, ‹y = nullCoset T w›]; exact quotient_coset_add (U := null T) ‹Subspace (null T)› v w
    We have f (x + y) = T (v + w)
      := ‹∀ x : NullQuotientType T, ∀ v : V, x = nullCoset T v → f x = T v› (x + y) (v + w) this
    We have f x = T v
      := ‹∀ x : NullQuotientType T, ∀ v : V, x = nullCoset T v → f x = T v› x v ‹x = nullCoset T v›
    We have f y = T w
      := ‹∀ x : NullQuotientType T, ∀ v : V, x = nullCoset T v → f x = T v› y w ‹y = nullCoset T w›
    Then f (x + y) = f x + f y
      := by rw [‹f (x + y) = T (v + w)›, ‹f x = T v›, this]; exact T.additivity v w
  We claim that (∀ a : F, ∀ x : NullQuotientType T, f (a • x) = a • f x)
    Let a ∈ F
    Let x ∈ NullQuotientType T
    Choose v ∈ V such that x = nullCoset T v using quotient_representative
      := quotient_representative (U := null T) ‹Subspace (null T)› x
    By quotient_coset_smul, a • x = nullCoset T (a • v)
      := by rw [‹x = nullCoset T v›]; exact quotient_coset_smul (U := null T) ‹Subspace (null T)› a v
    We have f (a • x) = T (a • v)
      := ‹∀ x : NullQuotientType T, ∀ v : V, x = nullCoset T v → f x = T v› (a • x) (a • v) this
    We have f x = T v
      := ‹∀ x : NullQuotientType T, ∀ v : V, x = nullCoset T v → f x = T v› x v ‹x = nullCoset T v›
    Then f (a • x) = a • f x
      := by rw [‹f (a • x) = T (a • v)›, this]; exact T.homogeneity a v
  Choose S ∈ LinearMap (NullQuotientType T) W such that ∀ v : V, S (nullCoset T v) = T v
    := ⟨⟨f, ‹∀ x y : NullQuotientType T, f (x + y) = f x + f y›,
      ‹∀ a : F, ∀ x : NullQuotientType T, f (a • x) = a • f x›⟩,
      fun v ↦ ‹∀ x : NullQuotientType T, ∀ v : V, x = nullCoset T v → f x = T v› _ v rfl⟩
  Take S
  Then ∀ v : V, S (nullCoset T v) = T v, as desired
    := ‹∀ v : V, S (nullCoset T v) = T v›
  Let R ∈ LinearMap (NullQuotientType T) W
    Suppose ∀ v : V, R (nullCoset T v) = T v
    We claim that (∀ x : NullQuotientType T, R x = S x)
      Let x ∈ NullQuotientType T
      Choose v ∈ V such that x = nullCoset T v using quotient_representative
        := quotient_representative (U := null T) ‹Subspace (null T)› x
      Then R x = S x
        := by rw [‹x = nullCoset T v›, ‹∀ v : V, R (nullCoset T v) = T v› v,
          ‹∀ v : V, S (nullCoset T v) = T v› v]
    By linear_map_ext, R = S, as desired
      := linear_map_ext this

Theorem tilde_injective
  Let T be a linear map from V to W.
  Then (tilde T) is injective.
Proof
  By 3.13, (null T) is a subspace of V
    := null_subspace T
  We claim that (∀ x ∈ null (tilde T), x = 0)
    Let x ∈ null (tilde T)
    Choose v ∈ V such that x = nullCoset T v using quotient_representative
      := quotient_representative (U := null T) ‹Subspace (null T)› x
    By tilde_spec, T v = 0
      := by rw [← tilde_spec T v, ← ‹x = nullCoset T v›]; exact ‹x ∈ null (tilde T)›
    By subtract_zero, v - 0 ∈ null T
      := by rw [subtract_zero]; exact this
    By 3.101, translate v (null T) = translate 0 (null T)
      := (translates_equal_or_disjoint (U := null T) ‹Subspace (null T)› v 0).1.mp this
    We have nullCoset T v = nullCoset T 0
      := Subtype.ext this
    By quotient_coset_zero, x = 0
      := by
        rw [‹x = nullCoset T v›, this]
        exact quotient_coset_zero (U := null T) ‹Subspace (null T)›
  By 3.10, 0 ∈ null (tilde T)
    := linear_map_zero (tilde T)
  By Arta.Almanac.Sets.equal_singleton, null (tilde T) = {0}
    := (Arta.Almanac.Sets.equal_singleton (null (tilde T)) 0).mpr
      ⟨this, ‹∀ x ∈ null (tilde T), x = 0›⟩
  By 3.15, (tilde T : NullQuotientType T → W) is injective
    := (injective_iff_null (tilde T)).mpr this

Theorem range_tilde
  Let T be a linear map from V to W.
  Then range (tilde T) = range T.
Proof
  By 3.13, (null T) is a subspace of V
    := null_subspace T
  We claim that range (tilde T) ⊆ range T
    Let w ∈ range (tilde T)
    Choose x ∈ NullQuotientType T such that tilde T x = w
      := ‹w ∈ range (tilde T)›
    Choose v ∈ V such that x = nullCoset T v using quotient_representative
      := quotient_representative (U := null T) ‹Subspace (null T)› x
    By tilde_spec, T v = w
      := by rw [← tilde_spec T v, ← ‹x = nullCoset T v›, ‹tilde T x = w›]
    Then w ∈ range T
      := ⟨v, this⟩
  We claim that range T ⊆ range (tilde T)
    Let w ∈ range T
    Choose v ∈ V such that T v = w
      := ‹w ∈ range T›
    By tilde_spec, w ∈ range (tilde T)
      := ⟨nullCoset T v, by rw [tilde_spec T v, ‹T v = w›]⟩
  By Arta.Almanac.Sets.subset_antisymm, range (tilde T) = range T
    := Arta.Almanac.Sets.subset_antisymm ‹range (tilde T) ⊆ range T› this

Theorem 3.107 tilde_properties (null space and range of the induced map)
  Let T be a linear map from V to W.
  Then the following hold:
    (a) tilde T ⋅ nullQuotientMap T = T;
    (b) ((tilde T : NullQuotientType T → W) is injective);
    (c) range (tilde T) = range T;
    (d) ∃ S : LinearMap (NullQuotientType T) (RangeType T), (S is invertible).
Proof
  By 3.13, (null T) is a subspace of V
    := null_subspace T
  We claim that (∀ v : V, (tilde T ⋅ nullQuotientMap T) v = T v)
    Let v ∈ V
    By quotient_map_apply, nullQuotientMap T v = nullCoset T v
      := quotient_map_apply (U := null T) ‹Subspace (null T)› v
    By map_comp_spec and tilde_spec, (tilde T ⋅ nullQuotientMap T) v = T v
      := by rw [map_comp_spec (tilde T) (nullQuotientMap T) v, this, tilde_spec T v]
  By linear_map_ext, tilde T ⋅ nullQuotientMap T = T
    := linear_map_ext this
  We have ((tilde T) is injective) using tilde_injective
    := tilde_injective T
  We have range (tilde T) = range T using range_tilde
    := range_tilde T
  It suffices to show ∃ S : LinearMap (NullQuotientType T) (RangeType T), S is invertible
    := fun h ↦ ⟨‹tilde T ⋅ nullQuotientMap T = T›, ‹Function.Injective (tilde T)›,
      ‹range (tilde T) = range T›, h⟩
  We claim that (∀ x : NullQuotientType T, tilde T x ∈ range T)
    Let x ∈ NullQuotientType T
    We have tilde T x ∈ range T
      := by rw [← ‹range (tilde T) = range T›]; exact ⟨x, rfl⟩
  Choose f ∈ NullQuotientType T → RangeType T such that ∀ x, f x = tilde T x
    := ⟨fun x ↦ ⟨tilde T x, ‹∀ x : NullQuotientType T, tilde T x ∈ range T› x⟩, fun _ ↦ rfl⟩
  We claim that (∀ x y : NullQuotientType T, f (x + y) = f x + f y)
    Let x, y ∈ NullQuotientType T
    We have (f (x + y) : W) = (f x : W) + (f y : W)
      := by rw [‹∀ x, (f x : W) = tilde T x› (x + y), ‹∀ x, (f x : W) = tilde T x› x,
        ‹∀ x, (f x : W) = tilde T x› y]; exact (tilde T).additivity x y
    Then f (x + y) = f x + f y
      := Subtype.ext this
  We claim that (∀ a : F, ∀ x : NullQuotientType T, f (a • x) = a • f x)
    Let a ∈ F
    Let x ∈ NullQuotientType T
    We have (f (a • x) : W) = a • (f x : W)
      := by
        rw [‹∀ x, (f x : W) = tilde T x› (a • x), ‹∀ x, (f x : W) = tilde T x› x]
        exact (tilde T).homogeneity a x
    Then f (a • x) = a • f x
      := Subtype.ext this
  Choose S ∈ LinearMap (NullQuotientType T) (RangeType T) such that
      ∀ x, S x = tilde T x
    := ⟨⟨f, ‹∀ x y : NullQuotientType T, f (x + y) = f x + f y›,
      ‹∀ a : F, ∀ x : NullQuotientType T, f (a • x) = a • f x›⟩,
      ‹∀ x, (f x : W) = tilde T x›⟩
  We claim that S is injective
    Let x, y ∈ NullQuotientType T
    Suppose S x = S y
    We have tilde T x = tilde T y
      := by rw [← ‹∀ x, (S x : W) = tilde T x› x, ← ‹∀ x, (S x : W) = tilde T x› y, this]
    Then x = y
      := ‹Function.Injective (tilde T)› this
  We claim that S is surjective
    Let y ∈ RangeType T
    We have (y : W) ∈ range (tilde T)
      := by rw [‹range (tilde T) = range T›]; exact y.property
    Choose x ∈ NullQuotientType T such that tilde T x = y
      := this
    Take x
    We have (S x : W) = (y : W)
      := by rw [‹∀ x, (S x : W) = tilde T x› x, ‹tilde T x = (y : W)›]
    Then S x = y
      := Subtype.ext this
  Take S
  By 3.63, S is an isomorphism, as desired
    := (invertible_iff S).mpr ⟨‹Function.Injective S›, this⟩

end QuotientOperations

end Corpus.Axler
