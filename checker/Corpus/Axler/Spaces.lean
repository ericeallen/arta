import Corpus.Axler.Ch1C

namespace Corpus.Axler

arta_book source Axler2024

-- On the scalar carrier, prefer the field's operations to the generic vector instances.
attribute [scoped instance 50] neg.instance sub.instance
attribute [instance 50] vectorAddCommGroup

noncomputable instance scalarVectorSpace {F : RealOrComplex} : VectorSpace F F where
  commutativity := Arta.Almanac.RealOrComplex.addition_commutative
  associativity := Arta.Almanac.RealOrComplex.addition_associative
  scalar_associativity := Arta.Almanac.RealOrComplex.multiplication_associative
  additive_identity := Arta.Almanac.RealOrComplex.addition_zero
  additive_inverse := fun v ↦ ⟨-v, Arta.Almanac.RealOrComplex.addition_negation v⟩
  multiplicative_identity := Arta.Almanac.RealOrComplex.one_multiplication
  distributivity_over_vectors := Arta.Almanac.RealOrComplex.multiplication_distributes
  distributivity_over_scalars := Arta.Almanac.RealOrComplex.multiplication_distributes_right

-- The plain carrier keeps its generic instance key; expose the two concrete keys
-- with exactly the same vector-space structures.
noncomputable instance realScalarVectorSpace : VectorSpace ℝ RealOrComplex.real :=
  scalarVectorSpace (F := RealOrComplex.real)

noncomputable instance complexScalarVectorSpace : VectorSpace ℂ RealOrComplex.complex :=
  scalarVectorSpace (F := RealOrComplex.complex)

instance functionVectorSpace {F : RealOrComplex} {X : Type*} {V : X → Type*} [∀ x, VectorSpace (V x) F] : VectorSpace ((x : X) → V x) F where
  commutativity := fun u v ↦ funext fun x ↦ VectorSpace.commutativity (u x) (v x)
  associativity := fun u v w ↦ funext fun x ↦ VectorSpace.associativity (u x) (v x) (w x)
  scalar_associativity := fun a b v ↦ funext fun x ↦ VectorSpace.scalar_associativity a b (v x)
  additive_identity := fun v ↦ funext fun x ↦ VectorSpace.additive_identity (v x)
  additive_inverse := fun v ↦ ⟨fun x ↦ -v x, funext fun x ↦ inverse_equation (v x)⟩
  multiplicative_identity := fun v ↦ funext fun x ↦ VectorSpace.multiplicative_identity (v x)
  distributivity_over_vectors := fun a u v ↦ funext fun x ↦
    VectorSpace.distributivity_over_vectors a (u x) (v x)
  distributivity_over_scalars := fun a b v ↦ funext fun x ↦
    VectorSpace.distributivity_over_scalars a b (v x)

end Corpus.Axler
