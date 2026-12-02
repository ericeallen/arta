import Corpus.Axler.Scalars

/-! The inclusions Axler adopts in 1.1, 1.6 and 2.11 satisfy the Almanac's
defined relations. Their clauses hold on the inclusions' images; the target need not
have additional source structure outside those images. These proofs do not adopt the
identifications: each adoption is stated explicitly in the book. -/

namespace Corpus.Axler

open scoped Arta.Almanac.Degrees
open Arta.Almanac.Identifications

arta_book source Axler2024

namespace Identifications

Theorem realComplex
  ℝ is a subfield of ℂ via _root_.Complex.ofReal.
Proof
  Then ℝ is a subfield of ℂ via _root_.Complex.ofReal
    := ⟨(fun _ _ h ↦ Arta.Almanac.Complex.real_cast_injective h),
      Arta.Almanac.Complex.real_cast_zero, Arta.Almanac.Complex.real_cast_one,
      Arta.Almanac.Complex.real_cast_add, Arta.Almanac.Complex.real_cast_multiply⟩

Theorem realScalar
  Let F : RealOrComplex.
  Then ℝ is a subfield of F via (realScalarInclusion F).
Proof
  Then ℝ is a subfield of F via (realScalarInclusion F)
    := ⟨(fun a b h ↦ (Arta.Almanac.RealOrComplex.real_cast_injective a b).mp h),
      realScalar_zero F, realScalar_one F, realScalar_add F, realScalar_mul F⟩

Theorem naturalDegree
  ℕ is an ordered submonoid of ℕ ∪ {-∞} via degreeInclusion.
Proof
  Then ℕ is an ordered submonoid of ℕ ∪ {-∞} via degreeInclusion
    := ⟨(fun _ _ h ↦ Arta.Almanac.FiniteSets.withBot_coe_injective h),
      degree_zero, degree_add, Arta.Almanac.FiniteSets.withBot_coe_le_iff⟩

end Identifications

end Corpus.Axler
