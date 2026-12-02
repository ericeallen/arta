import Corpus.Axler.Ch3B
import Corpus.Axler.Subspaces

namespace Corpus.Axler

arta_book source Axler2024

abbrev SubspaceProduct {F : RealOrComplex} {V : Type*} [VectorSpace V F]
    {m : ℕ} (U : Fin m → Set V) (_h : ∀ k, Subspace (U k) := by all_goals assumption) :=
  (k : Fin m) → U k

abbrev SubspaceFactor {F : RealOrComplex} {V : Type*} [VectorSpace V F]
    {m : ℕ} (U : Fin m → Set V) (k : Fin m)
    (_h : ∀ j, Subspace (U j) := by all_goals assumption) : Type _ :=
  U k

abbrev SumSpaceType {F : RealOrComplex} {V : Type*} [VectorSpace V F]
    {m : ℕ} (U : Fin m → Set V) (_h : ∀ k, Subspace (U k) := by all_goals assumption) : Type _ :=
  sum_space U

abbrev RangeType {F : RealOrComplex} {V W : Type*} [VectorSpace V F] [VectorSpace W F]
    (T : LinearMap V W) : Type _ := range T

/-- The range carries the operations proved closed in 3.18. -/
instance rangeVectorSpace {F : RealOrComplex} {V W : Type*}
    [VectorSpace V F] [VectorSpace W F] (T : LinearMap V W) :
    VectorSpace (range T) F := subspaceVectorSpace (range T) (range_subspace T)

end Corpus.Axler
