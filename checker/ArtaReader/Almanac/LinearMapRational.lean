import ArtaReader.Almanac.LinearMap
import ArtaReader.Almanac.Reals
import ArtaReader.Almanac.FiniteSums
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Real.Basic

attribute [local instance] Arta.Almanac.Reals.real_characteristic_zero

namespace Arta.Almanac.LinearMap

open HSMul renaming hSMul → scaling
open Zero (zero)

arta_chunk

attribute [local phrase "G is an additive commutative group"] AddCommGroup
attribute [local phrase "R makes M a Mathlib module"] Module



open Arta.Almanac.Sets

section GroupArithmetic

Throughout, let G be a set.
Throughout, suppose G is an additive commutative group.

Theorem module_subtract_cancel
  Let a, b, c ∈ G.
  Then a - c = b - c ↔ a = b.
Proof
  First suppose a - c = b - c
    We have a
        = c + (a - c) using Arta.Almanac.FiniteSums.add_difference
          := (Arta.Almanac.FiniteSums.add_difference (a := a) (b := c)).symm
        = c + (b - c)
          := congrArg (fun z : G ↦ c + z) ‹a - c = b - c›
        = b using Arta.Almanac.FiniteSums.add_difference
          := Arta.Almanac.FiniteSums.add_difference (a := b) (b := c)
  Conversely, suppose a = b
    Then a - c = b - c
      := congrArg (fun z : G ↦ z - c) this

Theorem module_subtract_add
  Let a, b ∈ G.
  Then a - b + b = a.
Proof
  The desired result follows from Arta.Almanac.FiniteSums.add_difference
    := by
      rw [add_comm (a - b) b]
      exact Arta.Almanac.FiniteSums.add_difference (a := a) (b := b)

end GroupArithmetic

Throughout, let M be a set.
Throughout, let N be a set.
Throughout, suppose M is an additive commutative group, and ℚ makes M a Mathlib module.
Throughout, suppose N is an additive commutative group, and ℚ makes N a Mathlib module.

Theorem rational_linear_of_additive_and_homogeneous
  Let f : M → N.
  Suppose ∀ x y, f (x + y) = f x + f y.
  Suppose ∀ (q : ℚ) x, f (q • x) = q • f x.
  Then IsLinearMap ℚ f.
Proof
  Because ∀ x y, f (x + y) = f x + f y, IsLinearMap ℚ f, since ∀ (q : ℚ) x, f (q • x) = q • f x
    := ⟨(‹∀ x y, f (x + y) = f x + f y›), (‹∀ (q : ℚ) x, f (q • x) = q • f x›)⟩

Theorem rational_subtract_smul
  Let a, b ∈ ℚ and x ∈ M.
  Then (a - b) • x = a • x - b • x.
Proof
  We have (a - b) • x + b • x = a • x
    := by rw [← add_smul, module_subtract_add]
  Hence (a - b) • x = a • x - b • x
    := eq_sub_of_add_eq this

Theorem rational_multiply_smul
  Let a, b ∈ ℚ and x ∈ M.
  Then (a ⋅ b) • x = a • (b • x).
Proof
  The desired result follows
    := mul_smul a b x

Theorem rational_zero_smul
  Let x ∈ M.
  Then (0 : ℚ) • x = 0.
Proof
  We have (0 : ℚ) • x + (0 : ℚ) • x = (0 : ℚ) • x
    := by rw [← add_smul, add_zero]
  This implies that (0 : ℚ) • x + (0 : ℚ) • x = (0 : ℚ) • x + 0
    := by rw [this, _root_.add_zero]
  Hence (0 : ℚ) • x = 0
    := add_left_cancel this

Theorem rational_inverse_smul
  Let a ∈ ℚ and x ∈ M.
  Suppose a ≠ 0.
  Then a • (a⁻¹ • x) = x.
Proof
  Because a ≠ 0, a • (a⁻¹ • x) = x, as desired
    := smul_inv_smul₀ (‹a ≠ 0›) x

Theorem rational_map_subtract
  Let L : M →ₗ[ℚ] N and a, b ∈ M.
  Then L (a - b) = L a - L b.
Proof
  We have L (a - b) + L b = L a
    := by rw [← _root_.map_add, module_subtract_add]
  Hence L (a - b) = L a - L b
    := eq_sub_of_add_eq this

Theorem rational_map_smul
  Let L : M →ₗ[ℚ] N and a ∈ ℚ and x ∈ M.
  Then L (a • x) = a • L x.
Proof
  Clearly L (a • x) = a • L x
    := _root_.map_smul L a x

Theorem rational_map_zero
  Let L : M →ₗ[ℚ] N.
  Then L 0 = 0.
Proof
  By rational_map_smul, L ((0 : ℚ) • (0 : M)) = (0 : ℚ) • L 0
    := rational_map_smul (L := L) (a := (0 : ℚ)) (x := (0 : M))
  The desired result follows from this and rational_zero_smul
    := by simp only [rational_zero_smul] at this; exact this

section Sums
Throughout, let I be a set.

Theorem rational_smul_sum
  Let S : Finset I and f : I → M and a ∈ ℚ.
  Then a • ∑ i ∈ S, f i = ∑ i ∈ S, a • f i.
Proof
  We have a • (0 : M) = 0
    := _root_.smul_zero a
  We have ∀ x y : M, a • (x + y) = a • x + a • y
    := _root_.smul_add a
  The desired result follows from Arta.Almanac.FiniteSums.sum_map
    := Arta.Almanac.FiniteSums.sum_map (S := S) (f := fun x ↦ a • x) (g := f)
      ‹a • (0 : M) = 0› ‹∀ x y : M, a • (x + y) = a • x + a • y›

Theorem rational_map_sum
  Let L : M →ₗ[ℚ] N and S : Finset I and f : I → M.
  Then L (∑ i ∈ S, f i) = ∑ i ∈ S, L (f i).
Proof
  We have L 0 = 0
    := _root_.map_zero L
  We have ∀ x y : M, L (x + y) = L x + L y
    := _root_.map_add L
  The desired result follows from Arta.Almanac.FiniteSums.sum_map
    := Arta.Almanac.FiniteSums.sum_map (S := S) (f := fun x ↦ L x) (g := f)
      ‹L 0 = 0› ‹∀ x y : M, L (x + y) = L x + L y›

end Sums

Theorem rational_coordinate_expansion
  Let n ∈ ℕ and L : (Fin n → ℚ) →ₗ[ℚ] ℝ and x : Fin n → ℚ.
  Then L x = ∑ i, (x i) ⋅ L (fun j ↦ if i = j then 1 else 0).
Proof
  Define terms = fun i : Fin n ↦ x i • (fun j : Fin n ↦ if j = i then (1 : ℚ) else 0)
  By Arta.Almanac.FiniteSums.coordinate_sum and the definition of terms, (∑ i, terms i) = x
    := by rw [terms_def]; exact Arta.Almanac.FiniteSums.coordinate_sum (a := x)
  We have L x
      = L (∑ i, terms i)
        := congrArg L this.symm
      = ∑ i, L (terms i) using rational_map_sum
        := rational_map_sum (S := Finset.univ) (L := L) (f := terms)
  By rational_map_smul and the definition of terms, L x = ∑ i, (x i) ⋅ L (fun j ↦ if i = j then 1 else 0)
    := by rw [this]; simp only [terms_def, rational_map_smul, Rat.smul_def, eq_comm]

Theorem rational_smul_real
  Let q ∈ ℚ and x ∈ ℝ.
  Then q • x = q ⋅ x.
Proof
  By the definition of scaling, q • x = q ⋅ x
    := rfl

Theorem rational_basis_zero
  Let k ∈ ℕ and b : Module.Basis (Fin k) ℚ M and L : M →ₗ[ℚ] N.
  Suppose ∀ i, L (b i) = 0.
  Then L = 0.
Proof
  Because ∀ i, L (b i) = 0, L = 0, as desired
    := b.ext (‹∀ i, L (b i) = 0›)

Theorem rational_zero_map
  Let x ∈ M.
  Then (0 : M →ₗ[ℚ] N) x = 0.
Proof
  By the definition of zero, (0 : M →ₗ[ℚ] N) x = 0
    := Eq.refl ((Zero.zero : M →ₗ[ℚ] N) x)

Theorem rational_sum_apply
  Let m, n ∈ ℕ and f : Fin n → Fin m → ℚ and j : Fin m.
  Then (∑ i, f i) j = ∑ i, f i j.
Proof
  The desired result follows from Arta.Almanac.FiniteSums.sum_function_apply
    := Arta.Almanac.FiniteSums.sum_function_apply (S := Finset.univ) (f := f) (y := j)

Theorem rational_function_smul
  Let n ∈ ℕ and q ∈ ℚ and f : Fin n → ℚ and i : Fin n.
  Then (q • f) i = q • f i.
Proof
  By the definition of scaling, (q • f) i = q • f i
    := rfl

Theorem rational_self_smul
  Let p, q ∈ ℚ.
  Then p • q = p ⋅ q.
Proof
  By the definition of scaling, p • q = p ⋅ q
    := rfl

Theorem multiply_subtract
  Let a, b, c ∈ ℝ.
  Then a ⋅ (b - c) = a ⋅ b - a ⋅ c.
Proof
  The desired result follows from Arta.Almanac.Reals.subtract_multiply and Arta.Almanac.Reals.multiply_comm
    := by
      rw [Arta.Almanac.Reals.multiply_comm (x := a) (y := b - c),
        Arta.Almanac.Reals.subtract_multiply,
        Arta.Almanac.Reals.multiply_comm (x := b) (y := a),
        Arta.Almanac.Reals.multiply_comm (x := c) (y := a)]



section FiniteFunctionSum
Throughout, let X be a set.
Throughout, let I be a set.
variable [Fintype I]

Theorem rational_function_sum
  Let c : I → ℚ and v : I → X → ℚ and x ∈ X.
  Then (∑ i, c i • v i) x = ∑ i, c i ⋅ v i x.
Proof
  The desired result follows from Arta.Almanac.FiniteSums.sum_function_apply and rational_self_smul
    := by
      rw [Arta.Almanac.FiniteSums.sum_function_apply]
      simp only [Pi.smul_apply, rational_self_smul]

end FiniteFunctionSum

section FiniteCoordinates
Throughout, let X be a set.
variable [Fintype X] [DecidableEq X]

Theorem rational_coordinate_expansion_finite
  Let L : (X → ℚ) →ₗ[ℚ] ℝ and x : X → ℚ.
  Then L x = ∑ i, (x i : ℝ) ⋅ L (fun j ↦ if i = j then 1 else 0).
Proof
  Define terms = fun i : X ↦ x i • (fun j : X ↦ if j = i then (1 : ℚ) else 0)
  We claim that ∀ j, (∑ i, terms i) j = x j
    Let j ∈ X
    The desired result follows from the definition of terms
      := by simp only [terms_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  We have ∑ i, terms i = x
    := funext this
  We have L x
      = L (∑ i, terms i)
        := congrArg L this.symm
      = ∑ i, L (terms i) using rational_map_sum
        := rational_map_sum (S := Finset.univ) (L := L) (f := terms)
  By rational_map_smul, rational_smul_real and the definition of terms,
      L x = ∑ i, (x i : ℝ) ⋅ L (fun j ↦ if i = j then 1 else 0)
    := by rw [this]; simp only [terms_def, rational_map_smul, rational_smul_real, eq_comm]

end FiniteCoordinates
section SingleCoordinates
Throughout, let X be a set.
variable [DecidableEq X]

Theorem rational_single_apply
  Let x, y ∈ X and q ∈ ℚ.
  Then (Pi.single x q : X → ℚ) y = if y = x then q else 0.
Proof
  The desired result follows from the definition of Pi.single
    := by simp only [Pi.single, Function.update_apply, Pi.zero_apply]

end SingleCoordinates
Theorem cancel_left_division
  Let a, b ∈ ℝ.
  Suppose a ≠ 0.
  Then a ⋅ b / a = b.
Proof
  Because a ≠ 0, a ⋅ b / a = b, as desired
    := mul_div_cancel_left₀ b (‹a ≠ 0›)

end Arta.Almanac.LinearMap
