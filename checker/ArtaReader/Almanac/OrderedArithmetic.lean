import ArtaReader.Almanac.RingIdentities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Basic.Real.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Ordered arithmetic

A theory chunk: linear and polynomial arithmetic in
ordered fields, decided by `linarith`, `nlinarith`, `positivity`, `norm_num` on inequalities, and
`grind`'s order and linear-arithmetic solvers. Its proofs carry `ring`'s normalization, so it
imports `ArtaReader.Almanac.RingIdentities` (theories nest, decision 4): a book that imports it may
close a ring identity too. The general lemmas these procedures produce (`le_of_not_gt`,
`pow_pos`, …) are named here.
-/

namespace Arta.Almanac.OrderedArithmetic

arta_chunk

arta_theory "ordered arithmetic"
  procedures linarith, nlinarith, positivity
  modules Mathlib.Tactic.Linarith, Mathlib.Tactic.Positivity, Mathlib.Tactic.NormNum.Ineq,
    Mathlib.Tactic.CancelDenoms, Init.Grind.Ordered, Init.Grind.Order, Init.Grind.Module
  lemmas
    Int.ofNat_lt, Int.ofNat_le, Int.ofNat_inj,
    abs_nonneg, abs_pos_of_pos, add_nonneg, add_pos', add_pos_of_pos_of_nonneg, div_div_eq_mul_div,
    div_neg, Even.pow_nonneg, even_two_mul, Finset.Nonempty.card_pos, Fintype.card_pos, ge_of_eq,
    Int.add_one_le_iff, Int.cast_add, Int.cast_inj, Int.cast_le, Int.cast_lt, Int.cast_mul,
    Int.cast_natCast, Int.cast_neg, Int.cast_nonneg, Int.cast_ofNat, Int.cast_pos, Int.cast_pow,
    Int.cast_sub, Int.ediv_nonneg, Int.gcd_pos_of_ne_zero_left, Int.gcd_pos_of_ne_zero_right,
    Int.lcm_pos, isReduced_of_noZeroDivisors, IsStrictOrderedRing.toNontrivial, le_max_of_le_left,
    le_max_of_le_right, le_min, le_of_lt, le_of_not_gt, le_trans, lt_max_of_lt_left,
    lt_max_of_lt_right, lt_min, lt_of_le_of_lt, lt_of_le_of_ne', lt_of_lt_of_le, lt_of_not_ge,
    lt_or_gt_of_ne, lt_trans, mul_ne_zero, mul_nonneg, mul_nonneg_of_nonpos_of_nonpos, mul_pos,
    mul_pos_of_neg_of_neg, mul_self_nonneg, Nat.ascFactorial_pos, Nat.cast_add, Nat.cast_id,
    Nat.cast_inj, Nat.cast_le, Nat.cast_lt, Nat.cast_mul, Nat.cast_nonneg, Nat.cast_nonneg',
    Nat.cast_ofNat, Nat.cast_pos, Nat.cast_pos', Nat.cast_pow, Nat.cast_sub, Nat.cast_succ,
    Nat.cast_two, Nat.factorial_pos, Nat.gcd_pos_of_pos_left, Nat.gcd_pos_of_pos_right, Nat.lcm_pos,
    ne_of_gt, ne_of_lt, neg_eq_zero, neg_neg_of_pos, negPart_nonneg, PNat.pos, posPart_nonneg,
    posPart_pos, pow_ne_zero, pow_nonneg, pow_pos, Right.add_pos_of_nonneg_of_pos, sq_nonneg,
    sub_eq_zero_of_eq, sub_ne_zero_of_ne, sub_nonneg_of_le, sub_pos_of_lt, zero_le

-- The instance paths `positivity`, `nlinarith` and instance synthesis take to an ordered ring
-- on ℕ, ℤ, ℚ and ℝ, through star-ordered rings, and to the floor of a real number.
arta_plumbing "star-ordered and floor rings"
  classes in Mathlib.Algebra.Order.Star.Basic, Mathlib.Algebra.Star.Basic,
    Mathlib.Algebra.Order.Floor.Defs
arta_plumbing "ℕ, ℤ, ℚ and ℝ are star-ordered rings"
  StarOrderedRing.toIsOrderedRing, StarOrderedRing.toExistsAddOfLE, Nat.instStarOrderedRing,
  Int.instStarOrderedRing, Rat.instStarOrderedRing, Real.instStarOrderedRing,
  FloorSemiring.instCharZero
arta_plumbing "the rational numbers are strictly ordered" Rat.instIsStrictOrderedRing
-- `linarith` and `nlinarith` cancel in an additive group: the cancellation a group's instance
-- proves, taken out where their proofs need it.
arta_plumbing "an additive group cancels" sources
  AddGroup.toAddCancelMonoid, AddRightCancelSemigroup.toIsRightCancelAdd,
  AddLeftCancelSemigroup.toIsLeftCancelAdd
arta_plumbing "ℤ and ℝ as star rings, ℝ's floor"
  Int.instStarRing, instStarRingReal, Real.instFloorRing, FloorRing.toFloorSemiring
-- `positivity` proves a numeral positive through `1 ≠ 0`, which a nontrivial ring's instance gives.
arta_plumbing "one is not zero in a nontrivial ring" NeZero.one
-- `nlinarith` and `positivity` multiply and add inequalities by the monotonicity a strictly ordered
-- ring's instance gives.
arta_plumbing "a strictly ordered ring is monotone"
  IsStrictOrderedRing.toMulPosStrictMono, IsOrderedAddMonoid.toAddRightMono,
  IsRightCancelAdd.addRightStrictMono_of_addRightMono
-- `grind`'s order and linear-arithmetic solvers (`Init.Grind.Order`, `Init.Grind.Ordered`, this
-- theory's modules) state their lemmas over Lean's order classes. Over a Mathlib order they reach
-- them through Mathlib's instances, each a field of the type's own order restated: `lt_iff` is
-- `Preorder.lt_iff_le_not_ge`, `le_antisymm` and `le_total` the partial and linear order's; and a
-- strictly ordered ring is `grind`'s ordered ring by its own `0 < 1` and strict monotonicity.
arta_plumbing "Lean's order classes restate an order"
  instLawfulOrderLT_mathlib, instIsPartialOrder_mathlib, instIsLinearOrder_mathlib,
  Std.IsLinearOrder.toIsLinearPreorder
arta_plumbing "a strictly ordered ring is grind's ordered ring"
  instOrderedRingOfIsStrictOrderedRing

end Arta.Almanac.OrderedArithmetic
