import ArtaReader.Almanac.Functions
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.Rat.Lemmas

namespace Arta.Almanac.Field

arta_chunk

Definition ScalarField (field)
  A field is a set F together with
    an addition, written a + b ∈ F, for a, b ∈ F,
    a multiplication, written a * b ∈ F, for a, b ∈ F,
    a negation, written -a ∈ F, for a ∈ F,
    an inversion, written a⁻¹ ∈ F, for a ∈ F,
    a zero, written 0 ∈ F, and
    a one, written 1 ∈ F,
  such that
    (additive associativity) for all a, b, c ∈ F, (a + b) + c = a + (b + c);
    (additive identity) for all a ∈ F, 0 + a = a;
    (additive inverse) for all a ∈ F, -a + a = 0;
    (multiplicative associativity) for all a, b, c ∈ F, (a ⋅ b) ⋅ c = a ⋅ (b ⋅ c);
    (multiplicative commutativity) for all a, b ∈ F, a ⋅ b = b ⋅ a;
    (multiplicative identity) for all a ∈ F, 1 ⋅ a = a;
    (multiplicative inverse) for all a ∈ F, a ≠ 0 → a ⋅ a⁻¹ = 1;
    (inverse of zero) junk_ok "The field uses the total inverse convention 0⁻¹ = 0." ((0 : F)⁻¹) = 0;
    (distributivity) for all a, b, c ∈ F, a ⋅ (b + c) = a ⋅ b + a ⋅ c;
    (nontriviality) ∃ a b : F, a ≠ b.

/-- The adaptor to Mathlib's `Field`, installed locally where a field is a standing assumption.
A global instance would make a second path
to `Field F` on every carrier that already has one (an `RCLike F`, through `RealOrComplex`'s instance
theorem), and classes over Mathlib's `AddMonoid F`, such as `StarAddMonoid F`, would then not be
found. -/
@[standing_adaptor, instance_reducible] noncomputable def toMathlib {F : Type*} [ScalarField F] : _root_.Field F :=
  _root_.Field.ofMinimalAxioms F ScalarField.additive_associativity ScalarField.additive_identity
    ScalarField.additive_inverse ScalarField.multiplicative_associativity ScalarField.multiplicative_commutativity
    ScalarField.multiplicative_identity ScalarField.multiplicative_inverse ScalarField.inverse_of_zero
    ScalarField.distributivity ScalarField.nontriviality



open Arta.Almanac.Sets

section ScalarIdentities

Theorem scalar_product_nonzero
  Let F be a set.
  Suppose _root_.Field F.
  Let a, b ∈ F.
  Suppose a ≠ 0.
  Suppose b ≠ 0.
  Then a ⋅ b ≠ 0.
Proof
  Because a ≠ 0, a ⋅ b ≠ 0, since b ≠ 0
    := _root_.mul_ne_zero (‹a ≠ 0›) (‹b ≠ 0›)

Theorem scalar_difference_nonzero
  Let F be a set.
  Suppose _root_.Field F.
  Let a, b ∈ F.
  Suppose a ≠ b.
  Then a - b ≠ 0.
Proof
  Because a ≠ b, a - b ≠ 0, as desired
    := _root_.sub_ne_zero.mpr (‹a ≠ b›)

Theorem scalar_power_zero
  Let F be a set.
  Suppose _root_.Field F.
  Let a ∈ F.
  Then a ^ 0 = 1.
Proof
  Then a ^ 0 = 1, as desired
    := _root_.pow_zero a

Theorem scalar_power_successor
  Let F be a set.
  Suppose _root_.Field F.
  Let a ∈ F and n ∈ ℕ.
  Then a ^ (n + 1) = a ^ n ⋅ a.
Proof
  Then a ^ (n + 1) = a ^ n ⋅ a, as desired
    := _root_.pow_succ a n

Theorem scalar_power_add
  Let F be a set.
  Suppose _root_.Field F.
  Let a ∈ F and m, n ∈ ℕ.
  Then a ^ (m + n) = a ^ m ⋅ a ^ n.
Proof
  Then a ^ (m + n) = a ^ m ⋅ a ^ n, as desired
    := _root_.pow_add a m n

Theorem scalar_add_mul
  Let F be a set.
  Suppose _root_.Field F.
  Let a, b, c ∈ F.
  Then (a + b) ⋅ c = a ⋅ c + b ⋅ c.
Proof
  Then (a + b) ⋅ c = a ⋅ c + b ⋅ c, as desired
    := _root_.add_mul a b c

end ScalarIdentities

Theorem scalar_inverse_nonzero
  Let F be a set.
  Suppose _root_.Field F.
  Let a ∈ F.
  Suppose a ≠ 0.
  Then a⁻¹ ≠ 0.
Proof
  Because a ≠ 0, a⁻¹ ≠ 0, as desired
    := _root_.inv_ne_zero (‹a ≠ 0›)



Theorem scalar_zero_product
  Let F be a set.
  Suppose _root_.Field F.
  Let a, b ∈ F.
  Suppose a ⋅ b = 0.
  Then a = 0 ∨ b = 0.
Proof
  Because a ⋅ b = 0, a = 0 ∨ b = 0, as desired
    := _root_.mul_eq_zero.mp (‹a ⋅ b = 0›)

Theorem scalar_difference_zero
  Let F be a set.
  Suppose _root_.Field F.
  Let a, b ∈ F.
  Suppose a - b = 0.
  Then a = b.
Proof
  Because a - b = 0, a = b, as desired
    := _root_.sub_eq_zero.mp (‹a - b = 0›)



Theorem rational_cancel_reciprocal
  Let n, x ∈ ℚ.
  Suppose n ≠ 0.
  Then n ⋅ (1 / n ⋅ x) = x.
Proof
  Then n ⋅ (1 / n ⋅ x) = x, as desired
    := by rw [← mul_assoc, mul_one_div_cancel this, one_mul]

open Arta.Almanac.Sets



Theorem scalar_zero_power
  Let F be a set.
  Suppose _root_.Field F.
  Let n ∈ ℕ.
  Suppose 0 < n.
  Then (0 : F) ^ n = 0.
Proof
  Then (0 : F) ^ n = 0, as desired
    := _root_.zero_pow ‹0 < n›.ne'



Theorem rational_cancel_nonzero
  Let a, b ∈ ℚ.
  Suppose a ≠ 0.
  Suppose a ⋅ b = 0.
  Then b = 0.
Proof
  Because a ⋅ b = 0, b = 0, since a ≠ 0
    := (mul_eq_zero.mp (‹a ⋅ b = 0›)).resolve_left (‹a ≠ 0›)

Theorem rational_divide_multiply
  Let a, b ∈ ℚ.
  Suppose b ≠ 0.
  Then a / b ⋅ b = a.
Proof
  Because b ≠ 0, a / b ⋅ b = a, as desired
    := div_mul_cancel₀ a (‹b ≠ 0›)

Theorem rational_multiply_divide
  Let a, b ∈ ℚ.
  Suppose a ≠ 0.
  Then a ⋅ (b / a) = b.
Proof
  Because a ≠ 0, a ⋅ (b / a) = b, as desired
    := mul_div_cancel₀ b (‹a ≠ 0›)

Theorem rational_eq_quotient
  Let a, b, c ∈ ℚ.
  Suppose c ≠ 0.
  Then a = b / c ↔ a ⋅ c = b.
Proof
  Because c ≠ 0, a = b / c ↔ a ⋅ c = b, as desired
    := eq_div_iff (‹c ≠ 0›)

-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "the classes of Mathlib.Algebra.Field.Defs"
  classes in Mathlib.Algebra.Field.Defs
arta_plumbing "the classes of Mathlib.Algebra.Group.Defs and its monoid and semigroup bases"
  classes in Mathlib.Algebra.Group.Defs, Mathlib.Algebra.Group.DivInvMonoid,
    Mathlib.Algebra.Group.Monoid, Mathlib.Algebra.Group.Semigroup
arta_plumbing "the classes of Mathlib.Algebra.GroupWithZero.Defs"
  classes in Mathlib.Algebra.GroupWithZero.Defs
arta_plumbing "the classes of Mathlib.Algebra.Ring.Defs"
  classes in Mathlib.Algebra.Ring.Defs
arta_plumbing "the classes of Mathlib.Data.Int.Cast.Defs"
  classes in Mathlib.Data.Int.Cast.Defs
arta_plumbing "the classes of Mathlib.Data.Nat.Cast.Defs"
  classes in Mathlib.Data.Nat.Cast.Defs
arta_plumbing "Prop-valued instances"
  AddLeftCancelSemigroup.toIsLeftCancelAdd, AddRightCancelSemigroup.toIsRightCancelAdd,
  Rat.instCharZero, Nat.instCharZero
arta_plumbing "data that holds proofs"
  RingHom.id, RingHom.instFunLike
arta_plumbing "sources of proofs taken out of data" sources
  AddRightCancelMonoid.toAddRightCancelSemigroup
-- END scope plumbing

end Arta.Almanac.Field
