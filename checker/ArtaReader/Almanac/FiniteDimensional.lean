import ArtaReader.Almanac.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Arta.Almanac.FiniteDimensional

open Arta.Almanac.Functions

open Arta.Almanac.Sets

arta_chunk

open Arta.Almanac.Field Arta.Almanac.VectorSpace

section Families

Throughout, let F be a field, and let V be a vector space over F.

Definition independent
  Let I be a set.
  Let v : I → V.
  v is linearly independent iff LinearIndependent F v.

Definition basis
  Let I be a set.
  Let v : I → V.
  v is a basis (plural bases) iff
    v is linearly independent ∧ Submodule.span F (Set.range v) = ⊤.

Theorem basis_independent
  Let I be a set.
  Let v : I → V.
  Suppose v is a basis.
  Then v is linearly independent.
Proof
  Because v is a basis, v is linearly independent, as desired
    := (‹v is a basis›).1

Theorem independent_injective
  Let I be a set.
  Let v : I → V.
  Suppose v is linearly independent.
  Then v is injective.
Proof
  Because v is linearly independent, v is injective, as desired
    := LinearIndependent.injective (‹v is linearly independent›)

Theorem basis_spans
  Let I be a set.
  Let v : I → V.
  Suppose v is a basis.
  Then Submodule.span F (Set.range v) = ⊤.
Proof
  Because v is a basis, Submodule.span F (Set.range v) = ⊤, as desired
    := (‹v is a basis›).2

end Families

section FiniteSpaces

attribute [local instance] Arta.Almanac.Field.toMathlib
run_cmd Lean.Elab.Command.liftTermElabM do
  Arta.Standing.registerStructureInstance ``Arta.Almanac.VectorSpace.toAddCommGroup .local
attribute [local instance] Arta.Almanac.VectorSpace.toModule

/-- A vector space with a finite basis, retaining its own vector operations. -/
Definition FiniteVectorSpace (finite dimensional vector space)
  Let F be a field.
  A finite dimensional vector space over F is a vector space V over F such that
    (finite basis) ∃ (n : ℕ) (v : Fin n → V),
      v is linearly independent ∧ Submodule.span F (Set.range v) = ⊤.

@[standing_adaptor, instance_reducible]
def toAddCommGroup {F V : Type*} [ScalarField F] [FiniteVectorSpace V F] : AddCommGroup V :=
  Arta.Almanac.VectorSpace.toAddCommGroup (F := F)

@[standing_adaptor, instance_reducible]
noncomputable def toModule {F V : Type*} [ScalarField F] [FiniteVectorSpace V F] :
    @Module F V inferInstance (toAddCommGroup (F := F) (V := V)).toAddCommMonoid :=
  Arta.Almanac.VectorSpace.toModule

@[standing_adaptor]
Theorem toMathlib
  Let F be a field.
  Let V be a finite dimensional vector space over F.
  Then _root_.FiniteDimensional F V.
Proof
  Choose n ∈ ℕ such that ∃ v : Fin n → V,
      v is linearly independent ∧ Submodule.span F (Set.range v) = ⊤
    := FiniteVectorSpace.finite_basis (V := V) (F := F)
  Choose v ∈ (Fin n → V) such that v is linearly independent ∧ Submodule.span F (Set.range v) = ⊤
    := ‹∃ v : Fin n → V, LinearIndependent F v ∧ Submodule.span F (Set.range v) = ⊤›
  Then _root_.FiniteDimensional F V, as desired
    := Module.Finite.of_basis (Module.Basis.mk
      ‹LinearIndependent F v ∧ Submodule.span F (Set.range v) = ⊤›.1
      ‹LinearIndependent F v ∧ Submodule.span F (Set.range v) = ⊤›.2.ge)

section Dimension

Throughout, let F be a field, and let V be a finite dimensional vector space over F.

Definition dimension
  Define dimension = Module.finrank F V.

Theorem dimension_of_basis
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is a basis.
  Then dimension (F := F) (V := V) = n.
Proof
  Because v is a basis, dimension (F := F) (V := V) = n, as desired
    := by rw [dimension, Module.finrank_eq_card_basis (Module.Basis.mk (‹v is a basis›).1 (‹v is a basis›).2.ge), Fintype.card_fin]

end Dimension

end FiniteSpaces

end Arta.Almanac.FiniteDimensional
