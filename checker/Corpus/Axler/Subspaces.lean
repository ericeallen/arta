import Corpus.Axler.Ch2C

namespace Corpus.Axler

arta_book source Axler2024

/-- A subspace inherits the operations closed by its stated predicate. -/
@[inherits_structure, instance_reducible]
def subspaceVectorSpace {F : RealOrComplex} {V : Type*} [VectorSpace V F]
    (U : Set V) (h : Subspace U) : VectorSpace U F where
  add u v := ⟨u.val + v.val, h.1 _ u.property _ v.property⟩
  smul a u := ⟨a • u.val, h.2.1 a _ u.property⟩
  zero := ⟨0, h.2.2.1⟩
  commutativity u v := Subtype.ext (VectorSpace.commutativity u.val v.val)
  associativity u v w := Subtype.ext (VectorSpace.associativity u.val v.val w.val)
  scalar_associativity a b v := Subtype.ext (VectorSpace.scalar_associativity a b v.val)
  additive_identity v := Subtype.ext (VectorSpace.additive_identity v.val)
  additive_inverse v := ⟨⟨-v.val, subspace_neg h v.property⟩,
    Subtype.ext (inverse_equation v.val)⟩
  multiplicative_identity v := Subtype.ext (VectorSpace.multiplicative_identity v.val)
  distributivity_over_vectors a u v :=
    Subtype.ext (VectorSpace.distributivity_over_vectors a u.val v.val)
  distributivity_over_scalars a b v :=
    Subtype.ext (VectorSpace.distributivity_over_scalars a b v.val)

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums Arta.Almanac.Sets
open scoped BigOperators Classical

arta_book source Axler2024

section SubspaceDimensions

Throughout, let F be ℝ or ℂ.
Throughout, let V be a vector space over F.

Theorem subspace_sum_coe
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Let n ∈ ℕ and w : Fin n → U.
  Then (∑ i, w i).val = ∑ i, (w i : V).
Proof
  We have ((0 : U) : V) = 0
    := rfl
  We claim that ∀ u v : U, (u + v : U) = (u : V) + v
    Let u, v : U
    Then (u + v : U) = (u : V) + v
      := rfl
  By sum_map, (∑ i, w i).val = ∑ i, (w i : V), as desired
    := sum_map Finset.univ (f := fun u : U ↦ (u : V)) w
      ‹((0 : U) : V) = 0› this

Theorem subspace_combination_coe
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Let n ∈ ℕ and w : Fin n → U and a : Fin n → F.
  Then (∑ i, a i • w i).val = ∑ i, a i • (w i : V).
Proof
  By subspace_sum_coe, (∑ i, a i • w i).val = ∑ i, a i • (w i : V), as desired
    := subspace_sum_coe ‹Subspace U› (fun i ↦ a i • w i)

Theorem subspace_basis_lift
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Let n ∈ ℕ and v : Fin n → V and w : Fin n → U.
  Suppose v is a basis of U.
  Suppose ∀ i, w i = v i.
  Then w is a basis of U.
Proof
  We claim that ∀ a : Fin n → F, (∑ i, a i • w i).val = ∑ i, a i • v i
    Let a ∈ Fin n → F
    By subspace_combination_coe, (∑ i, a i • w i).val = ∑ i, a i • (w i : V)
      := subspace_combination_coe ‹Subspace U› w a
    We claim that ∀ i : Fin n, a i • w i = a i • v i
      Let i ∈ Fin n
      Because w i = v i, a i • w i = a i • v i
        := by rw [‹(w i : V) = v i›]
    By sum_equal, (∑ i, a i • (w i : V)) = ∑ i, a i • v i
      := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    Then (∑ i, a i • w i).val = ∑ i, a i • v i
      := by rw [‹(∑ i, a i • w i).val = ∑ i, a i • (w i : V)›, this]
  We have ∀ a : Fin n → F, (∑ i, a i • w i).val = ∑ i, a i • v i,
      and call this combinations
    := this
  We claim that w is linearly independent
    Let a ∈ Fin n → F
    Suppose (∑ i, a i • w i) = 0
    We have (∑ i, a i • w i).val = 0
      := congrArg (fun u : U ↦ (u : V)) this
    We have (∑ i, a i • v i) = 0 using combinations
      := by rw [← combinations a]; exact this
    Because v is a basis of U, ∀ i, a i = 0
      := ‹IsBasis v U›.1 a this
  We claim that ∀ u : U, u ∈ span w
    Let u : U
    We have (u : V) ∈ U
      := u.property
    Because v is a basis of U, (u : V) ∈ span v
      := by rw [‹IsBasis v U›.2]; exact this
    Choose a ∈ Fin n → F such that u = ∑ i, a i • v i
      := this
    We have u = (∑ i, a i • w i).val using combinations
      := by rw [combinations a]; exact this
    By Subtype.ext, u = ∑ i, a i • w i
      := Subtype.ext this
    Then u ∈ span w
      := ⟨a, this⟩
  By Arta.Almanac.Sets.eq_univ_of_forall, span w = (Set.univ : Set U)
    := Arta.Almanac.Sets.eq_univ_of_forall this
  Then w is a basis of U, as desired
    := ⟨‹LinIndep w›, this⟩

Theorem restricted_space_finite_dimension
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is finite-dimensional.
  Then (Set.univ : Set U) is finite-dimensional ∧
    dim (Set.univ : Set U) = dim U.
Proof
  Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of U using finite_basis
    := finite_basis ‹IsFiniteDimensional U›
  Choose v ∈ Fin n → V such that v is a basis of U
    := this
  By basis_vectors_mem, ∀ i, v i ∈ U
    := basis_vectors_mem ‹IsBasis v U›
  Choose w ∈ Fin n → U such that ∀ i, w i = v i
    := ⟨fun i ↦ ⟨v i, this i⟩, fun _ ↦ rfl⟩
  By subspace_basis_lift, w is a basis of U
    := subspace_basis_lift ‹Subspace U› ‹IsBasis v U› this
  We have (Set.univ : Set U) is finite-dimensional
    := ⟨n, w, this.2⟩
  By dim_eq_length, dim (Set.univ : Set U) = n
    := dim_eq_length ‹IsBasis w U›
  By dim_eq_length, dim U = n
    := dim_eq_length ‹IsBasis v U›
  Hence dim (Set.univ : Set U) = dim U
    := by rw [‹dim (Set.univ : Set U) = n›, this]
  Then (Set.univ : Set U) is finite-dimensional ∧
      dim (Set.univ : Set U) = dim U, as desired
    := ⟨‹IsFiniteDimensional (Set.univ : Set U)›, this⟩

end SubspaceDimensions

/-- Each member of a stated family carries its inherited operations. -/
@[inherits_structure, instance_reducible]
def subspaceFamilyVectorSpace {F : RealOrComplex} {V : Type*} [VectorSpace V F]
    {ι : Type*} (U : ι → Set V) (h : ∀ k, Subspace (U k)) (k : ι) :
    VectorSpace (U k) F := subspaceVectorSpace (U k) (h k)

/-- The sum of a stated family carries the operations proved closed in 1.40. -/
@[inherits_structure, instance_reducible]
def sumSubspaceVectorSpace {F : RealOrComplex} {V : Type*} [VectorSpace V F]
    {m : ℕ} (U : Fin m → Set V) (h : ∀ k, Subspace (U k)) :
    VectorSpace (sum_space U) F := subspaceVectorSpace (sum_space U) (sum_smallest h).1

/-- A product of a stated family uses the pointwise vector-space structure. -/
@[inherits_structure, instance_reducible]
def productSubspaceVectorSpace {F : RealOrComplex} {V : Type*} [VectorSpace V F]
    {ι : Type*} (U : ι → Set V) (h : ∀ k, Subspace (U k)) :
    VectorSpace ((k : ι) → U k) F :=
  @functionVectorSpace F ι (fun k ↦ U k) (fun k ↦ subspaceVectorSpace (U k) (h k))

end Corpus.Axler
