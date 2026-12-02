import Corpus.Axler.Ch1B
import ArtaReader.Almanac.FiniteSums

namespace Corpus.Axler

arta_book source Axler2024

/-- Finite sums use exactly the operations and laws already established in 1B. -/
noncomputable instance vectorAddCommGroup {F : RealOrComplex} {V : Type*}
    [Arta.Standing.Scalars V F] [VectorSpace V F] : AddCommGroup V :=
  Arta.Almanac.FiniteSums.addCommGroupOfAxioms VectorSpace.associativity
    VectorSpace.commutativity VectorSpace.additive_identity inverse_equation
    (fun a b ↦ sub b a) (fun _ _ ↦ rfl)

-- Instance keys keep the plain carrier definition intact. Name the two concrete keys too,
-- using exactly the scalar multiplication already carried by the vector-space structure.
instance realVectorSMul {V : Type*} [VectorSpace V RealOrComplex.real] : SMul ℝ V :=
  (inferInstance : SMul RealOrComplex.real V)

instance complexVectorSMul {V : Type*} [VectorSpace V RealOrComplex.complex] : SMul ℂ V :=
  (inferInstance : SMul RealOrComplex.complex V)

end Corpus.Axler
