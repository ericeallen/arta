import ArtaReader.Almanac.RealOrComplex

open RCLike (re im)

namespace Corpus.Axler

open scoped BigOperators Arta.Almanac.Degrees

arta_book source Axler2024
-- Lean 4.36 generates an implemented_by override for the unused constructor
-- index. Book modules must not supply executable replacements to heading replay.
set_option genCtorIdx false in
/-- Axler 1.6: the scalar field is one of these two fields. -/
inductive RealOrComplex | real | complex
namespace RealOrComplex
def carrier : RealOrComplex → Type
  | real => ℝ
  | complex => ℂ
instance : CoeSort RealOrComplex Type := ⟨carrier⟩
set_option synthInstance.checkSynthOrder false in
noncomputable instance rclike (F : RealOrComplex) : RCLike F :=
  match F with
  | real => (inferInstance : RCLike ℝ)
  | complex => (inferInstance : RCLike ℂ)
theorem carrier_real : carrier real = ℝ := by
  Then carrier real = ℝ
    := rfl
theorem carrier_complex : carrier complex = ℂ := by
  Then carrier complex = ℂ
    := rfl
end RealOrComplex
-- The symbols keep their ordinary type meaning; expected scalar-choice slots coerce them.
instance : CoeDep Type ℝ RealOrComplex := ⟨RealOrComplex.real⟩
instance : CoeDep Type ℂ RealOrComplex := ⟨RealOrComplex.complex⟩

/-- The scoped phrase names a choice of scalar field, without a further hypothesis. -/
class IsRealOrComplex (F : RealOrComplex) : Prop where
instance (F : RealOrComplex) : IsRealOrComplex F := ⟨⟩
attribute [scoped phrase "F is ℝ or ℂ"] IsRealOrComplex

/-- The two choices in Axler's notation 1.6. -/
theorem RealOrComplex.eq_real_or_eq_complex (F : RealOrComplex) : F = ℝ ∨ F = ℂ := by
  We consider the cases of F
  Case RealOrComplex.real
    Then RealOrComplex.real = ℝ ∨ RealOrComplex.real = ℂ
      := Or.inl rfl
  Case RealOrComplex.complex
    Then RealOrComplex.complex = ℝ ∨ RealOrComplex.complex = ℂ
      := Or.inr rfl

namespace Identifications

noncomputable abbrev realScalarInclusion (F : RealOrComplex) : ℝ → F := RCLike.ofReal

/-- In the real case Axler's inclusion is the identity by definition. -/
theorem realScalar_real (x : ℝ) : realScalarInclusion .real x = x := by
  Then realScalarInclusion .real x = x
    := rfl

theorem realScalar_zero (F : RealOrComplex) : realScalarInclusion F 0 = 0 := by
  Then realScalarInclusion F 0 = 0
    := Arta.Almanac.RealOrComplex.real_cast_zero

theorem realScalar_one (F : RealOrComplex) : realScalarInclusion F 1 = 1 := by
  Then realScalarInclusion F 1 = 1
    := Arta.Almanac.RealOrComplex.real_cast_one

theorem realScalar_add (F : RealOrComplex) (x y : ℝ) :
    realScalarInclusion F (x + y) = realScalarInclusion F x + realScalarInclusion F y := by
  Then realScalarInclusion F (x + y) = realScalarInclusion F x + realScalarInclusion F y
    := Arta.Almanac.RealOrComplex.real_cast_sum x y

theorem realScalar_neg (F : RealOrComplex) (x : ℝ) :
    realScalarInclusion F (-x) = -realScalarInclusion F x := by
  Then realScalarInclusion F (-x) = -realScalarInclusion F x
    := Arta.Almanac.RealOrComplex.real_cast_negation x

theorem realScalar_sub (F : RealOrComplex) (x y : ℝ) :
    realScalarInclusion F (x - y) = realScalarInclusion F x - realScalarInclusion F y := by
  Then realScalarInclusion F (x - y) = realScalarInclusion F x - realScalarInclusion F y
    := Arta.Almanac.RealOrComplex.real_cast_subtraction x y

theorem realScalar_mul (F : RealOrComplex) (x y : ℝ) :
    realScalarInclusion F (x ⋅ y) = realScalarInclusion F x ⋅ realScalarInclusion F y := by
  Then realScalarInclusion F (x ⋅ y) = realScalarInclusion F x ⋅ realScalarInclusion F y
    := Arta.Almanac.RealOrComplex.real_cast_product x y

theorem realScalar_pow (F : RealOrComplex) (x : ℝ) (n : ℕ) :
    realScalarInclusion F (x ^ n) = realScalarInclusion F x ^ n := by
  Then realScalarInclusion F (x ^ n) = realScalarInclusion F x ^ n
    := Arta.Almanac.RealOrComplex.real_cast_power x n

theorem realScalar_sum (F : RealOrComplex) {α : Type*} (s : Finset α) (f : α → ℝ) :
    realScalarInclusion F (∑ i ∈ s, f i) = ∑ i ∈ s, realScalarInclusion F (f i) := by
  Then realScalarInclusion F (∑ i ∈ s, f i) = ∑ i ∈ s, realScalarInclusion F (f i)
    := Arta.Almanac.RealOrComplex.real_cast_finset_sum s f

theorem realScalar_prod (F : RealOrComplex) {α : Type*} (s : Finset α) (f : α → ℝ) :
    realScalarInclusion F (∏ i ∈ s, f i) = ∏ i ∈ s, realScalarInclusion F (f i) := by
  Then realScalarInclusion F (∏ i ∈ s, f i) = ∏ i ∈ s, realScalarInclusion F (f i)
    := Arta.Almanac.RealOrComplex.real_cast_finset_product s f

theorem realScalar_conj (F : RealOrComplex) (x : ℝ) :
    star (realScalarInclusion F x) = realScalarInclusion F x := by
  Then star (realScalarInclusion F x) = realScalarInclusion F x
    := Arta.Almanac.RealOrComplex.conjugate_real x

theorem realScalar_re (F : RealOrComplex) (x : ℝ) :
    re (realScalarInclusion F x) = x := by
  Then re (realScalarInclusion F x) = x
    := Arta.Almanac.RealOrComplex.real_part_cast x

theorem realScalar_im (F : RealOrComplex) (x : ℝ) :
    im (realScalarInclusion F x) = 0 := by
  Then im (realScalarInclusion F x) = 0
    := (Arta.Almanac.RealOrComplex.real_cast_parts x).2

theorem realScalar_norm (F : RealOrComplex) (x : ℝ) :
    ‖realScalarInclusion F x‖ = |x| := by
  Then ‖realScalarInclusion F x‖ = |x|
    := Arta.Almanac.RealOrComplex.norm_real x

abbrev degreeInclusion (n : ℕ) : ℕ ∪ {-∞} := n

theorem degree_zero : degreeInclusion 0 = 0 := by
  Then degreeInclusion 0 = 0
    := rfl

theorem degree_one : degreeInclusion 1 = 1 := by
  Then degreeInclusion 1 = 1
    := rfl

theorem degree_add (m n : ℕ) :
    degreeInclusion (m + n) = degreeInclusion m + degreeInclusion n := by
  Then degreeInclusion (m + n) = degreeInclusion m + degreeInclusion n
    := rfl

theorem degree_le (m n : ℕ) :
    (degreeInclusion m ≤ degreeInclusion n) = (m ≤ n) := by
  We have degreeInclusion m ≤ degreeInclusion n ↔ m ≤ n
    := Arta.Almanac.FiniteSets.withBot_coe_le_iff m n
  Then (degreeInclusion m ≤ degreeInclusion n) = (m ≤ n)
    := propext this

theorem degree_lt (m n : ℕ) :
    (degreeInclusion m < degreeInclusion n) = (m < n) := by
  We have degreeInclusion m < degreeInclusion n ↔ m < n
    := Arta.Almanac.FiniteSets.withBot_coe_lt_iff m n
  Then (degreeInclusion m < degreeInclusion n) = (m < n)
    := propext this

end Identifications

end Corpus.Axler
