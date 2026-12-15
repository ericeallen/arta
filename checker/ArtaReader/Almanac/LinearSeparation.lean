import ArtaReader.Almanac.LinearMapRational
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace Arta.Almanac.LinearMap

arta_chunk

attribute [local phrase "G is an additive commutative group"] AddCommGroup
attribute [local phrase "R makes M a Mathlib module"] Module



open Arta.Almanac.Sets
Throughout, let M be a set.
Throughout, suppose M is an additive commutative group, and ℝ makes M a Mathlib module.

Theorem subspace_separation
  Let W : Submodule ℝ M and b ∈ M.
  Suppose b ∉ W.
  Then ∃ L : M →ₗ[ℝ] ℝ, (∀ x ∈ W, L x = 0) ∧ L b ≠ 0.
Proof
  Because b ∉ W, W.mkQ b ≠ 0
    := by rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]; exact (‹b ∉ W›)
  Then there exists φ ∈ (Module.Dual ℝ (M ⧸ W)) such that φ (W.mkQ b) ≠ 0, and call this separated
    := Module.Projective.exists_dual_ne_zero ℝ this
  Take φ ∘ₗ W.mkQ
  (a) Let x ∈ W
    Then (φ ∘ₗ W.mkQ) x = 0, as desired
      := by simp only [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr this, _root_.map_zero]
  (b) By separated, (φ ∘ₗ W.mkQ) b ≠ 0, as desired
    := separated

Theorem real_coordinate_expansion
  Let n ∈ ℕ and L : (Fin n → ℝ) →ₗ[ℝ] ℝ and x : Fin n → ℝ.
  Then L x = ∑ i, x i ⋅ L (fun j ↦ if i = j then 1 else 0).
Proof
  By Arta.Almanac.FiniteSums.coordinate_sum,
      (∑ i, x i • (fun j : Fin n ↦ if j = i then (1 : ℝ) else 0)) = x
    := Arta.Almanac.FiniteSums.coordinate_sum (a := x)
  We have L x
      = L (∑ i, x i • (fun j : Fin n ↦ if j = i then (1 : ℝ) else 0))
        := congrArg L this.symm
      = ∑ i, L (x i • (fun j : Fin n ↦ if j = i then (1 : ℝ) else 0))
        := _root_.map_sum L _ Finset.univ
      = ∑ i, x i ⋅ L (fun j ↦ if i = j then 1 else 0), as desired
        := by simp only [_root_.map_smul, smul_eq_mul, eq_comm]

Theorem real_matrix_apply
  Let m, n ∈ ℕ and A : Matrix (Fin m) (Fin n) ℝ and x : Fin n → ℝ and i : Fin m.
  Then A.mulVecLin x i = ∑ j, A i j ⋅ x j.
Proof
  The desired result follows from the definition of Matrix.mulVecLin
    := by simp only [Matrix.mulVecLin]; exact rfl

end Arta.Almanac.LinearMap

namespace Arta.Almanac.LinearMap

open _root_.LinearMap renaming comp → composition
open Top renaming top → «whole space»

attribute [fills_proofs] Submodule.liftQ

arta_chunk



open Arta.Almanac.Sets

Throughout, let K be a set.
Throughout, let A be a set.
Throughout, let B be a set.
Throughout, let C be a set.
Throughout, suppose Field K.
Throughout, suppose AddCommGroup A and Module K A.
Throughout, suppose AddCommGroup B and Module K B.
Throughout, suppose AddCommGroup C and Module K C.

Theorem kernel_member
  Let f : A →ₗ[K] B and x ∈ A.
  Then x ∈ LinearMap.ker f ↔ f x = 0.
Proof
  The desired result follows from the definition of LinearMap.ker
    := by simp only [LinearMap.ker, Submodule.mem_comap, Submodule.mem_bot]

Theorem composition_apply
  Let f : A →ₗ[K] B and g : B →ₗ[K] C and x ∈ A.
  Then (g.comp f) x = g (f x).
Proof
  By the definition of composition, (g.comp f) x = g (f x), as desired
    := rfl

Theorem quotient_range_preimage
  Let f : A →ₗ[K] B and x ∈ A.
  Then f.quotKerEquivRange.symm (f.rangeRestrict x) = (LinearMap.ker f).mkQ x.
Proof
  Note that f x ∈ _root_.LinearMap.range f
    := _root_.LinearMap.mem_range_self f x
  Then f.quotKerEquivRange.symm (f.rangeRestrict x) = (LinearMap.ker f).mkQ x, as desired
    := _root_.LinearMap.quotKerEquivRange_symm_apply_image f x this

Theorem quotient_lift_apply
  Let S : Submodule K A and f : A →ₗ[K] B.
  Suppose S ≤ LinearMap.ker f.
  Let x ∈ A.
  Then (Submodule.liftQ S f) (S.mkQ x) = f x.
Proof
  Because S ≤ LinearMap.ker f, (Submodule.liftQ S f) (S.mkQ x) = f x, as desired
    := _root_.Submodule.liftQ_apply S f (h := (‹S ≤ LinearMap.ker f›)) x

Theorem quotient_lift_range_apply
  Let f : A →ₗ[K] B and g : A →ₗ[K] C.
  Suppose LinearMap.ker f ≤ LinearMap.ker g.
  Let x ∈ A.
  Then ((Submodule.liftQ (LinearMap.ker f) g).comp
      f.quotKerEquivRange.symm.toLinearMap) (f.rangeRestrict x) = g x.
Proof
  We have ((Submodule.liftQ (LinearMap.ker f) g).comp
        f.quotKerEquivRange.symm.toLinearMap) (f.rangeRestrict x)
      = (Submodule.liftQ (LinearMap.ker f) g) (f.quotKerEquivRange.symm (f.rangeRestrict x))
        := rfl
      = (Submodule.liftQ (LinearMap.ker f) g) ((LinearMap.ker f).mkQ x) using quotient_range_preimage
        := by rw [quotient_range_preimage]
      = g x, as desired using quotient_lift_apply
        := quotient_lift_apply (‹LinearMap.ker f ≤ LinearMap.ker g›) x

Theorem extend_linear_map
  Let S : Submodule K A and f : S →ₗ[K] B.
  Then ∃ g : A →ₗ[K] B, g.comp S.subtype = f.
Proof
  Choose g ∈ A →ₗ[K] B such that g.comp S.subtype = f
    := _root_.LinearMap.exists_extend f
  We claim that ∀ x : S, g x = f x
    Let x ∈ S
    Then g x = f x
      := DFunLike.congr_fun ‹g.comp S.subtype = f› x
  Take g
  Hence g.comp S.subtype = f
    := _root_.LinearMap.ext this

section Combinations

Throughout, let I be a set.
variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
Theorem combination_apply
  Let r : I → A and c : I → K.
  Then Fintype.linearCombination K r c = ∑ i, c i • r i.
Proof
  The desired result follows from the definition of Fintype.linearCombination
    := by simp only [Fintype.linearCombination]; exact rfl

Theorem combination_single
  Let r : I → A and i ∈ I.
  Then Fintype.linearCombination K r (Pi.single i 1) = r i.
Proof
  The desired result follows from combination_apply and the definition of Pi.single
    := by
      rw [combination_apply]
      simp only [Pi.single, Function.update_apply, Pi.zero_apply, ite_smul, one_smul, zero_smul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Combinations

-- finite spans and their separating functionals.

section Spans
Throughout, let I be a set.

Theorem span_range_member
  Suppose Fintype I.
  Let r : I → A and x ∈ A.
  Then x ∈ Submodule.span K (Set.range r) ↔ ∃ c : I → K, ∑ i, c i • r i = x.
Proof
  We have _root_.LinearMap.range (Fintype.linearCombination K r) = Submodule.span K (Set.range r)
    := Fintype.range_linearCombination K r
  The desired result follows from this and combination_apply
    := by rw [← this]; simp only [_root_.LinearMap.mem_range, combination_apply]

Theorem span_generator
  Let r : I → A and i ∈ I.
  Then r i ∈ Submodule.span K (Set.range r).
Proof
  We have r i ∈ Set.range r
    := ⟨i, rfl⟩
  Hence r i ∈ Submodule.span K (Set.range r)
    := Submodule.subset_span this

Theorem maps_agree_on_span
  Let r : I → A and f, g : A →ₗ[K] B.
  Suppose ∀ i, f (r i) = g (r i).
  Then ∀ x ∈ Submodule.span K (Set.range r), f x = g x.
Proof
  Let x ∈ Submodule.span K (Set.range r)
  We claim that ∀ y ∈ Set.range r, f y = g y
    Let y ∈ Set.range r
    Choose i such that r i = y
      := this
    Substituting r i for y
    Because ∀ i, f (r i) = g (r i), f (r i) = g (r i), as desired
      := (‹∀ i, f (r i) = g (r i)›) i
  Hence f x = g x, as desired
    := _root_.LinearMap.eqOn_span this ‹x ∈ Submodule.span K (Set.range r)›

Theorem map_zero_on_span
  Let r : I → A and f : A →ₗ[K] B.
  Suppose ∀ i, f (r i) = 0.
  Then ∀ x ∈ Submodule.span K (Set.range r), f x = 0.
Proof
  The desired result follows from maps_agree_on_span
    := maps_agree_on_span (r := r) (f := f) (g := 0) (‹∀ i, f (r i) = 0›)

Theorem sum_smul_member
  Suppose Fintype I.
  Let S : Submodule K A and r : I → A and c : I → K.
  Suppose ∀ i, r i ∈ S.
  Then ∑ i, c i • r i ∈ S.
Proof
  We claim that ∀ i, c i • r i ∈ S
    Let i ∈ I
    Because ∀ i, r i ∈ S, r i ∈ S
      := (‹∀ i, r i ∈ S›) i
    Hence c i • r i ∈ S, as desired
      := S.smul_mem (c i) this
  Hence ∑ i, c i • r i ∈ S, as desired
    := Submodule.sum_mem S (fun i _ ↦ this i)

end Spans

Theorem subspace_separation_field
  Let S : Submodule K A and x ∈ A.
  Suppose x ∉ S.
  Then ∃ f : A →ₗ[K] K, (∀ y ∈ S, f y = 0) ∧ f x ≠ 0.
Proof
  Because x ∉ S, S.mkQ x ≠ 0
    := by rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]; exact (‹x ∉ S›)
  Then there exists φ ∈ (Module.Dual K (A ⧸ S)) such that φ (S.mkQ x) ≠ 0, and call this separated
    := Module.Projective.exists_dual_ne_zero K this
  Take φ ∘ₗ S.mkQ
  (a) Let y ∈ S
    Then (φ ∘ₗ S.mkQ) y = 0, as desired
      := by simp only [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr this, _root_.map_zero]
  (b) By separated, (φ ∘ₗ S.mkQ) x ≠ 0, as desired
    := separated

Theorem subspace_sup_member
  Let S, T : Submodule K A and x ∈ A.
  Then x ∈ S ⊔ T ↔ ∃ s, ∃ t, s ∈ S ∧ t ∈ T ∧ s + t = x.
Proof
  We have S ⊔ T = _root_.LinearMap.range (S.subtype.coprod T.subtype), and call this sumRange
    := Submodule.sup_eq_range S T
  First suppose x ∈ S ⊔ T
    We have x ∈ _root_.LinearMap.range (S.subtype.coprod T.subtype) using sumRange
      := by rw [← sumRange]; exact this
    Choose p ∈ S × T such that (S.subtype.coprod T.subtype) p = x
      := _root_.LinearMap.mem_range.mp this
    Let s = (p.1 : A)
    Let t = (p.2 : A)
    We have s ∈ S
      := p.1.property
    We have t ∈ T
      := p.2.property
    By the definitions of s and t, s + t = x
      := by rw [s_def, t_def]; exact ‹(S.subtype.coprod T.subtype) p = x›
    Take s
    Take t
    Then s ∈ S ∧ t ∈ T ∧ s + t = x
      := ⟨‹s ∈ S›, ‹t ∈ T›, this⟩
  Conversely, suppose ∃ s, ∃ t, s ∈ S ∧ t ∈ T ∧ s + t = x
    Choose s, t ∈ A such that s ∈ S ∧ t ∈ T ∧ s + t = x
      := this
    We have x ∈ _root_.LinearMap.range (S.subtype.coprod T.subtype)
      := ⟨(⟨s, this.1⟩, ⟨t, this.2.1⟩), this.2.2⟩
    Hence x ∈ S ⊔ T using sumRange
      := by rw [sumRange]; exact this

Theorem subspace_top_member
  Let x ∈ A.
  Then x ∈ (⊤ : Submodule K A).
Proof
  By the definition of «whole space», x ∈ (⊤ : Submodule K A)
    := Eq.mpr (rfl : (x ∈ (⊤ : Submodule K A)) = True) trivial

Theorem subspace_eq_top
  Let S : Submodule K A.
  Then S = ⊤ ↔ ∀ x, x ∈ S.
Proof
  We have S = ⊤ ↔ (S : Set A) = Set.univ
    := ⟨fun h ↦ congrArg (fun U : Submodule K A ↦ (U : Set A)) h,
      fun h ↦ SetLike.coe_injective h⟩
  Hence S = ⊤ ↔ ∀ x, x ∈ S
    := by rw [this, Set.eq_univ_iff_forall]; exact Iff.rfl

Theorem subspace_outside
  Let S : Submodule K A.
  Suppose S ≠ ⊤.
  Then ∃ x, x ∉ S.
Proof
  Because S ≠ ⊤, S < ⊤
    := lt_top_iff_ne_top.mpr (‹S ≠ ⊤›)
  Then there exists x such that x ∈ (⊤ : Submodule K A) ∧ x ∉ S
    := IsConcreteLE.exists_of_lt this
  Take x
  Thus x ∉ S, as desired
    := ‹x ∈ (⊤) ∧ x ∉ S›.2

Theorem subspace_sup_left
  Let S, T : Submodule K A and x ∈ A.
  Suppose x ∈ S.
  Then x ∈ S ⊔ T.
Proof
  Because x ∈ S, x ∈ S ⊔ T
    := Submodule.mem_sup_left (‹x ∈ S›)

Theorem subspace_sup_right
  Let S, T : Submodule K A and x ∈ A.
  Suppose x ∈ T.
  Then x ∈ S ⊔ T.
Proof
  Because x ∈ T, x ∈ S ⊔ T
    := Submodule.mem_sup_right (‹x ∈ T›)

Theorem span_sum_type
  Let I be a set.
  Let J be a set.
  Let r : I → A and s : J → A.
  Then Submodule.span K (Set.range (Sum.elim r s)) =
      Submodule.span K (Set.range r) ⊔ Submodule.span K (Set.range s).
Proof
  We have Set.range (Sum.elim r s) = Set.range r ∪ Set.range s
    := Set.Sum.elim_range r s
  Hence Submodule.span K (Set.range (Sum.elim r s)) =
      Submodule.span K (Set.range r) ⊔ Submodule.span K (Set.range s)
    := by rw [this, Submodule.span_union]

section RationalCoordinates
Throughout, let X be a set.
variable [Fintype X] [DecidableEq X]

Theorem rational_dual_expansion
  Let f : (X → ℚ) →ₗ[ℚ] ℚ and x : X → ℚ.
  Then f x = ∑ i, x i ⋅ f (Pi.single i 1).
Proof
  We claim that ∀ i : X, (fun j ↦ if i = j then (1 : ℚ) else 0) = Pi.single i 1
    Let i ∈ X
    We claim that ∀ j : X, (if i = j then 1 else 0) = (Pi.single i 1 : X → ℚ) j
      Let j ∈ X
      The desired result follows from the definition of Pi.single
        := by simp only [Pi.single, Function.update_apply, Pi.zero_apply, eq_comm]
    Hence (fun j ↦ if i = j then (1 : ℚ) else 0) = Pi.single i 1, as desired
      := funext this
  Hence f x = ∑ i, x i ⋅ f (Pi.single i 1), as desired
    := by rw [LinearMap.pi_apply_eq_sum_univ]; simp only [this, smul_eq_mul]

Theorem rational_function_expansion
  Let x : X → ℚ.
  Then ∑ i, x i • Pi.single i (1 : ℚ) = x.
Proof
  We claim that ∀ j, (∑ i, x i • Pi.single i (1 : ℚ)) j = x j
    Let j ∈ X
    The desired result follows from the definition of Pi.single
      := by simp only [Finset.sum_apply, Pi.smul_apply, Pi.single,
        Function.update_apply, Pi.zero_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  Hence ∑ i, x i • Pi.single i (1 : ℚ) = x
    := funext this

omit [DecidableEq X] in
Theorem rational_square_sum_zero
  Let x : X → ℚ.
  Then (∑ i, x i ⋅ x i = 0) ↔ x = 0.
Proof
  We have ∀ i, 0 ≤ x i ⋅ x i
    := fun i ↦ mul_self_nonneg (x i)
  We have (∑ i, x i ⋅ x i = 0) ↔ ∀ i, x i ⋅ x i = 0, and call this zeroTerms
    := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) ↦ this i)]
      simp only [Finset.mem_univ, forall_true_left]
  First suppose ∑ i, x i ⋅ x i = 0
    By zeroTerms, ∀ i, x i ⋅ x i = 0
      := zeroTerms.mp this
    We claim that ∀ i, x i = 0
      Let i ∈ X
      We have x i ⋅ x i = 0
        := ‹∀ i, x i ⋅ x i = 0› i
      Hence x i = 0
        := mul_self_eq_zero.mp this
    Hence x = 0
      := funext this
  Conversely, suppose x = 0
    Because x = 0, ∑ i, x i ⋅ x i = 0
      := by rw [‹x = 0›]; simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]

omit [DecidableEq X] in
Theorem rational_dot_zero_on_span
  Let I be a set.
  Let r : I → X → ℚ and y : X → ℚ.
  Suppose ∀ i, ∑ b, r i b ⋅ y b = 0.
  Then ∀ x ∈ Submodule.span ℚ (Set.range r), ∑ b, x b ⋅ y b = 0.
Proof
  The desired result follows from map_zero_on_span
    := map_zero_on_span (f := (dotProductBilin ℚ ℚ).flip y) (‹∀ i, ∑ b, r i b ⋅ y b = 0›)

end RationalCoordinates

end Arta.Almanac.LinearMap
