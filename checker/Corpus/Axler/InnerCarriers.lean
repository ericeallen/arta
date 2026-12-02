import Corpus.Axler.Ch6A

open scoped BigOperators

namespace Corpus.Axler

arta_book source Axler2024

noncomputable instance euclideanInnerSpace {F : RealOrComplex} (n : ℕ) :
    InnerProductSpace (Fin n → F) F where
  toVectorSpace := inferInstance
  inner_product x y := ∑ k, x k * star (y k)
  inner_product_laws := euclidean_isInnerProduct n

-- Use each concrete carrier's existing function-space structure as the parent.
-- An alias of the generic instance hides the carrier behind RealOrComplex.carrier;
-- instance search then cannot identify an adjoint's parent with its operand's parent.
noncomputable instance realEuclideanInnerSpace (n : ℕ) :
    InnerProductSpace (Fin n → ℝ) RealOrComplex.real where
  toVectorSpace := functionVectorSpace
  inner_product := (euclideanInnerSpace (F := RealOrComplex.real) n).inner_product
  inner_product_laws := euclidean_isInnerProduct (F := RealOrComplex.real) n

noncomputable instance complexEuclideanInnerSpace (n : ℕ) :
    InnerProductSpace (Fin n → ℂ) RealOrComplex.complex where
  toVectorSpace := functionVectorSpace
  inner_product := (euclideanInnerSpace (F := RealOrComplex.complex) n).inner_product
  inner_product_laws := euclidean_isInnerProduct (F := RealOrComplex.complex) n

@[junk_condition]
theorem indexed_norm_coe_ne_zero {F : RealOrComplex} {V I : Type*} [InnerProductSpace V F]
    (f : I → V) (nonzero : ∀ i, f i ≠ 0) (i : I) : (‖f i‖ : F) ≠ 0 := by
  By 6.9 and nonzero, ‖f i‖ ≠ 0
    := by rw [Ne, (norm_basic (f i)).1]; exact nonzero i
  Hence (‖f i‖ : F) ≠ 0, as desired
    := Arta.Almanac.RealOrComplex.real_cast_ne_zero this

end Corpus.Axler
