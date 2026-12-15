import ArtaReader.Almanac.Group
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Int.Cast.Lemmas

namespace Arta.Almanac.Ring

open Int renaming cast → inclusion

arta_chunk

open Arta.Almanac.Group
open Arta.Almanac.Functions

Definition UnitalRing (ring)
  A ring is an additive commutative group R together with
    a multiplication, written a * b ∈ R, for a, b ∈ R, and
    a one, written 1 ∈ R,
  such that
    (multiplicative associativity) for all a, b, c ∈ R, (a ⋅ b) ⋅ c = a ⋅ (b ⋅ c);
    (left identity) for all a ∈ R, 1 ⋅ a = a;
    (right identity) for all a ∈ R, a ⋅ 1 = a;
    (left distributivity) for all a, b, c ∈ R, a ⋅ (b + c) = a ⋅ b + a ⋅ c;
    (right distributivity) for all a, b, c ∈ R, (a + b) ⋅ c = a ⋅ c + b ⋅ c.

@[standing_adaptor, instance_reducible]
def toMathlib {R : Type*} [UnitalRing R] : _root_.Ring R :=
  _root_.Ring.ofMinimalAxioms AdditiveGroup.associativity AdditiveGroup.identity
    AdditiveGroup.inverse UnitalRing.multiplicative_associativity UnitalRing.left_identity
    UnitalRing.right_identity UnitalRing.left_distributivity UnitalRing.right_distributivity

Definition CommutativeRing (commutative ring)
  A commutative ring is a ring R such that
    (multiplicative commutativity) for all a, b ∈ R, a ⋅ b = b ⋅ a.

@[standing_adaptor, instance_reducible]
def toCommRing {R : Type*} [CommutativeRing R] : CommRing R :=
  { toMathlib with mul_comm := CommutativeRing.multiplicative_commutativity }

Definition RingMap (ring homomorphism)
  Let R be a ring.
  Let S be a ring.
  A ring homomorphism from R to S is a function f : R → S such that
    (preserves zero) f 0 = 0;
    (preserves one) f 1 = 1;
    (preserves addition) for all a, b ∈ R, f (a + b) = f a + f b;
    (preserves multiplication) for all a, b ∈ R, f (a ⋅ b) = f a ⋅ f b.

section MapAdaptor

attribute [local instance] toMathlib

/-- Maps carry data, rather than being class assumptions; their adaptor is explicit. -/
def RingMap.toMathlib {R S : Type*} [UnitalRing R] [UnitalRing S]
    (f : RingMap R S) : R →+* S :=
  { toFun := f
    map_zero' := f.preserves_zero
    map_one' := f.preserves_one
    map_add' := f.preserves_addition
    map_mul' := f.preserves_multiplication }

end MapAdaptor

section Identities

Throughout, let R be a ring.

Theorem zero_mul
  Let a ∈ R.
  Then 0 ⋅ a = 0.
Proof
  Then 0 ⋅ a = 0, as desired
    := MulZeroClass.zero_mul a

Theorem mul_add
  Let a, b, c ∈ R.
  Then a ⋅ (b + c) = a ⋅ b + a ⋅ c.
Proof
  Then a ⋅ (b + c) = a ⋅ b + a ⋅ c, as desired
    := _root_.mul_add a b c

end Identities

Theorem map_mul
  Let R be a ring.
  Let S be a ring.
  Let f be a ring homomorphism from R to S.
  Let a, b ∈ R.
  Then f (a ⋅ b) = f a ⋅ f b.
Proof
  Then f (a ⋅ b) = f a ⋅ f b, as desired
    := (RingMap.toMathlib f).map_mul a b



namespace Coefficients

attribute [scoped phrase "α is a commutative ring"] CommRing

end Coefficients



Theorem rational_zero_mul
  Let a ∈ ℚ.
  Then 0 ⋅ a = 0.
Proof
  Then 0 ⋅ a = 0, as desired
    := MulZeroClass.zero_mul a

Theorem rational_mul_zero
  Let a ∈ ℚ.
  Then a ⋅ 0 = 0.
Proof
  Then a ⋅ 0 = 0, as desired
    := MulZeroClass.mul_zero a

Theorem rational_add_zero
  Let a ∈ ℚ.
  Then a + 0 = a.
Proof
  Then a + 0 = a, as desired
    := _root_.add_zero a

Theorem rational_zero_add
  Let a ∈ ℚ.
  Then 0 + a = a.
Proof
  Then 0 + a = a, as desired
    := _root_.zero_add a

Theorem rational_one_mul
  Let a ∈ ℚ.
  Then 1 ⋅ a = a.
Proof
  Then 1 ⋅ a = a, as desired
    := _root_.one_mul a

Theorem rational_mul_one
  Let a ∈ ℚ.
  Then a ⋅ 1 = a.
Proof
  Then a ⋅ 1 = a, as desired
    := _root_.mul_one a

Theorem rational_add_mul
  Let a, b, c ∈ ℚ.
  Then (a + b) ⋅ c = a ⋅ c + b ⋅ c.
Proof
  Then (a + b) ⋅ c = a ⋅ c + b ⋅ c, as desired
    := _root_.add_mul a b c

Theorem rational_sub_mul
  Let a, b, c ∈ ℚ.
  Then (a - b) ⋅ c = a ⋅ c - b ⋅ c.
Proof
  Then (a - b) ⋅ c = a ⋅ c - b ⋅ c, as desired
    := _root_.sub_mul a b c

Theorem rational_mul_add
  Let a, b, c ∈ ℚ.
  Then a ⋅ (b + c) = a ⋅ b + a ⋅ c.
Proof
  Then a ⋅ (b + c) = a ⋅ b + a ⋅ c, as desired
    := _root_.mul_add a b c

Theorem rational_mul_assoc
  Let a, b, c ∈ ℚ.
  Then (a ⋅ b) ⋅ c = a ⋅ (b ⋅ c).
Proof
  Then (a ⋅ b) ⋅ c = a ⋅ (b ⋅ c), as desired
    := _root_.mul_assoc a b c

Theorem rational_ite_mul
  Let p : Prop.
  Suppose Decidable p.
  Let a, b, c ∈ ℚ.
  Then (if p then a else b) ⋅ c = if p then a ⋅ c else b ⋅ c.
Proof
  We consider the cases p and ¬ p
    := Classical.em p
  Case p
    We have (if p then a else b) ⋅ c
        = a ⋅ c, since p
          := by simp only [ite_eq_left ‹p›]
        = if p then a ⋅ c else b ⋅ c, since p
          := by simp only [ite_eq_left ‹p›]
  Case ¬ p
    We have (if p then a else b) ⋅ c
        = b ⋅ c, since ¬ p
          := by simp only [ite_eq_right ‹¬ p›]
        = if p then a ⋅ c else b ⋅ c, since ¬ p
          := by simp only [ite_eq_right ‹¬ p›]

Theorem rational_mul_ite
  Let p : Prop.
  Suppose Decidable p.
  Let a, b, c ∈ ℚ.
  Then a ⋅ (if p then b else c) = if p then a ⋅ b else a ⋅ c.
Proof
  We consider the cases p and ¬ p
    := Classical.em p
  Case p
    We have a ⋅ (if p then b else c)
        = a ⋅ b, since p
          := by simp only [ite_eq_left ‹p›]
        = if p then a ⋅ b else a ⋅ c, since p
          := by simp only [ite_eq_left ‹p›]
  Case ¬ p
    We have a ⋅ (if p then b else c)
        = a ⋅ c, since ¬ p
          := by simp only [ite_eq_right ‹¬ p›]
        = if p then a ⋅ b else a ⋅ c, since ¬ p
          := by simp only [ite_eq_right ‹¬ p›]



Theorem rational_product_zero
  Let a, b ∈ ℚ.
  Then a ⋅ b = 0 ↔ a = 0 ∨ b = 0.
Proof
  We consider the cases of a = 0
  Case a = 0
    Because a = 0, a ⋅ b = 0 ↔ a = 0 ∨ b = 0
      := by simp only [‹a = 0›, MulZeroClass.zero_mul, true_or, iff_self]
  Case a ≠ 0
    We have a ⋅ b = 0 ↔ b = 0
      := mul_eq_zero_iff_left ‹a ≠ 0›
    Hence a ⋅ b = 0 ↔ a = 0 ∨ b = 0
      := by simp only [‹a ≠ 0›, false_or]; exact this

Theorem rational_subtract_zero
  Let a ∈ ℚ.
  Then a - 0 = a.
Proof
  By rational_add_zero, a + 0 = a
    := rational_add_zero (a := a)
  Hence a - 0 = a
    := by rw [sub_eq_add_neg, neg_zero]; exact this

Theorem rational_subtract_self
  Let a ∈ ℚ.
  Then a - a = 0.
Proof
  We have a + -a = 0
    := add_neg_cancel a
  Hence a - a = 0
    := by rw [sub_eq_add_neg]; exact this

Theorem integer_cast_equal
  Let a, b ∈ ℤ.
  Then a = (b : ℚ) ↔ a = b.
Proof
  We have (Int.cast : ℤ → ℚ) is injective
    := Int.cast_injective
  Hence a = (b : ℚ) ↔ a = b
    := this.eq_iff

Theorem integer_cast_zero
  ((0 : ℤ) : ℚ) = 0.
Proof
  By the definition of inclusion, ((0 : ℤ) : ℚ) = 0
    := rfl

Theorem integer_cast_one
  ((1 : ℤ) : ℚ) = 1.
Proof
  By the definition of inclusion, ((1 : ℤ) : ℚ) = 1
    := rfl

Theorem integer_cast_add
  Let a, b ∈ ℤ.
  Then ((a + b : ℤ)) = (a : ℚ) + (b).
Proof
  We have (a : ℚ) + (b) = Rat.divInt
      ((a : ℚ).num ⋅ (b : ℚ).den + (a : ℚ).den ⋅ (b : ℚ).num)
      (((a : ℚ).den : ℤ) ⋅ ((b : ℚ).den : ℤ))
    := Rat.add_num_den (a : ℚ) (b : ℚ)
  This implies that (a : ℚ) + (b) = Rat.divInt (a + b) 1
    := by simp only [Rat.num_intCast, Rat.den_intCast, Nat.cast_one, mul_one, one_mul] at this; exact this
  Hence ((a + b : ℤ)) = (a : ℚ) + (b)
    := by rw [this, Rat.divInt_one]

Theorem integer_cast_sub
  Let a, b ∈ ℤ.
  Then ((a - b : ℤ)) = (a : ℚ) - (b).
Proof
  By integer_cast_add, ((a - b : ℤ) : ℚ) + (b : ℚ) = (a : ℚ)
    := by rw [← integer_cast_add, sub_add_cancel]
  Hence ((a - b : ℤ)) = (a : ℚ) - (b)
    := eq_sub_iff_add_eq.mpr this

Theorem integer_cast_mul
  Let a, b ∈ ℤ.
  Then ((a ⋅ b : ℤ)) = (a : ℚ) ⋅ (b).
Proof
  We have (a : ℚ) ⋅ (b) = mkRat (a ⋅ b) 1
    := by simp only [Rat.mul_eq_mkRat, Rat.num_intCast, Rat.den_intCast, one_mul]
  Hence ((a ⋅ b : ℤ)) = (a : ℚ) ⋅ (b)
    := by rw [this, Rat.mkRat_eq_divInt, Nat.cast_one, Rat.divInt_one]



Theorem rational_half_plus_half
  (1 / 2 + 1 / 2 : ℚ) = 1.
Proof
  We have (1 / 2 + 1 / 2 : ℚ) = (1 + 1) / 2
    := (add_div 1 1 2).symm
  Hence (1 / 2 + 1 / 2 : ℚ) = 1
    := by rw [this]; norm_num

Theorem rational_boolean_reflexivity
  Let q ∈ ℚ.
  Then (q == q) = true.
Proof
  We have q = q
    := rfl
  Hence (q == q) = true
    := beq_iff_eq.mpr this



Theorem positive_rational_product
  Let x, y ∈ ℚ.
  Suppose 0 < x.
  Suppose 0 < y.
  Then 0 < x ⋅ y.
Proof
  Because 0 < x, 0 < x ⋅ y, since 0 < y
    := mul_pos (‹0 < x›) (‹0 < y›)

Theorem positive_rational_power
  Let x ∈ ℚ and n ∈ ℕ.
  Suppose 0 < x.
  Then 0 < x ^ n.
Proof
  Because 0 < x, 0 < x ^ n, as desired
    := pow_pos (‹0 < x›) n

Theorem positive_rational_integer_power
  Let x ∈ ℚ and n ∈ ℤ.
  Suppose 0 < x.
  Then 0 < x ^ n.
Proof
  Because 0 < x, 0 < x ^ n, as desired
    := zpow_pos (‹0 < x›) n

Theorem rational_denominator_positive
  Let q ∈ ℚ.
  Then 0 < q.den.
Proof
  We have q.den ≠ 0
    := q.den_nz
  Hence 0 < q.den
    := Nat.pos_of_ne_zero this

Theorem rational_one_positive
  (0 : ℚ) < 1.
Proof
  We have (0 : ℤ) < 1
    := by decide
  This implies that ((0 : ℤ) : ℚ) < ((1 : ℤ) : ℚ)
    := Int.cast_lt.mpr this
  Hence (0 : ℚ) < 1
    := by simp only [Int.cast_zero, Int.cast_one] at this; exact this



Theorem rational_mul_comm
  Let p, q ∈ ℚ.
  Then p ⋅ q = q ⋅ p.
Proof
  We have p.num ⋅ q.num = q.num ⋅ p.num ∧ p.den ⋅ q.den = q.den ⋅ p.den
    := ⟨Int.mul_comm _ _, Nat.mul_comm _ _⟩
  Hence p ⋅ q = q ⋅ p
    := by rw [Rat.mul_eq_mkRat, Rat.mul_eq_mkRat, this.1, this.2]

-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "the classes of Mathlib.Algebra.Field.Defs"
  classes in Mathlib.Algebra.Field.Defs
arta_plumbing "the classes of Mathlib.Algebra.GroupWithZero.Defs"
  classes in Mathlib.Algebra.GroupWithZero.Defs
arta_plumbing "the classes of Mathlib.Algebra.Ring.Defs"
  classes in Mathlib.Algebra.Ring.Defs
arta_plumbing "the classes of Mathlib.Data.Int.Cast.Defs"
  classes in Mathlib.Data.Int.Cast.Defs
arta_plumbing "the classes of Mathlib.Data.Nat.Cast.Defs"
  classes in Mathlib.Data.Nat.Cast.Defs
arta_plumbing "Prop-valued instances"
  AddMonoidHomClass.toAddHomClass, MonoidHomClass.toOneHomClass,
  MonoidWithZeroHomClass.toMonoidHomClass, MonoidWithZeroHomClass.toZeroHomClass,
  NonUnitalRingHomClass.toMulHomClass, RingHom.instRingHomClass, RingHomClass.toAddMonoidHomClass,
  RingHomClass.toMonoidWithZeroHomClass, RingHomClass.toNonUnitalRingHomClass
arta_plumbing "data that holds proofs"
  MonoidHom.id, MonoidHom.instFunLike, Positive.instOneSubtypeLtOfNat_mathlib, RingHom.id,
  RingHom.instFunLike, RingHomClass.toRingHom
-- END scope plumbing

end Arta.Almanac.Ring
