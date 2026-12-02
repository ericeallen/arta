import ArtaReader
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Order.Hom.Basic

/-!
# Consequences of the clauses of an identification

These laws derive normalization of compound operations from the equations in a defined
identification relation. Each law takes the identified map first, then the equations it
requires, and finally the data being normalized. The bundled homomorphism is constructed
inside the proof; it is not an additional obligation of an identification definition.

There are no global simplification attributes here. Adopting an identification instantiates
these laws for its particular map and supplies its proved definition clauses.
-/

namespace Arta.Almanac.IdentificationLaws

arta_chunk

open scoped BigOperators

section Additive

variable {X Y : Type*}

/-- Zero and addition preservation imply preservation of finite sums. -/
@[identification_derivation]
theorem map_sum [AddCommMonoid X] [AddCommMonoid Y]
    (f : X → Y) (hzero : f 0 = 0) (hadd : ∀ a b, f (a + b) = f a + f b)
    {ι : Type*} (g : ι → X) (s : Finset ι) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  _root_.map_sum ({ toFun := f, map_zero' := hzero, map_add' := hadd } : X →+ Y) g s

/-- Zero and addition preservation imply preservation of list sums. -/
@[identification_derivation]
theorem map_list_sum [AddMonoid X] [AddMonoid Y]
    (f : X → Y) (hzero : f 0 = 0) (hadd : ∀ a b, f (a + b) = f a + f b)
    (l : List X) : f l.sum = (l.map f).sum :=
  _root_.map_list_sum ({ toFun := f, map_zero' := hzero, map_add' := hadd } : X →+ Y) l

/-- The sum of an indexed list is normalized without changing its indexing. -/
@[identification_derivation]
theorem map_list_map_sum [AddMonoid X] [AddMonoid Y]
    (f : X → Y) (hzero : f 0 = 0) (hadd : ∀ a b, f (a + b) = f a + f b)
    {ι : Type*} (l : List ι) (g : ι → X) :
    f (l.map g).sum = (l.map (fun i ↦ f (g i))).sum :=
  (map_list_sum f hzero hadd (l.map g)).trans (congrArg List.sum (List.map_map ..))

/-- In additive groups, negation preservation follows from zero and addition. -/
@[identification_derivation]
theorem map_neg [AddGroup X] [AddGroup Y]
    (f : X → Y) (hzero : f 0 = 0) (hadd : ∀ a b, f (a + b) = f a + f b)
    (a : X) : f (-a) = -f a :=
  _root_.map_neg ({ toFun := f, map_zero' := hzero, map_add' := hadd } : X →+ Y) a

/-- In additive groups, subtraction preservation follows from zero and addition. -/
@[identification_derivation]
theorem map_sub [AddGroup X] [AddGroup Y]
    (f : X → Y) (hzero : f 0 = 0) (hadd : ∀ a b, f (a + b) = f a + f b)
    (a b : X) : f (a - b) = f a - f b :=
  _root_.map_sub ({ toFun := f, map_zero' := hzero, map_add' := hadd } : X →+ Y) a b

end Additive

section Multiplicative

variable {X Y : Type*}

/-- One and multiplication preservation imply preservation of natural powers. -/
@[identification_derivation]
theorem map_pow [Monoid X] [Monoid Y]
    (f : X → Y) (hone : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    (a : X) (n : ℕ) : f (a ^ n) = f a ^ n :=
  _root_.map_pow ({ toFun := f, map_one' := hone, map_mul' := hmul } : X →* Y) a n

/-- One and multiplication preservation imply preservation of finite products. -/
@[identification_derivation]
theorem map_prod [CommMonoid X] [CommMonoid Y]
    (f : X → Y) (hone : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    {ι : Type*} (g : ι → X) (s : Finset ι) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) :=
  _root_.map_prod ({ toFun := f, map_one' := hone, map_mul' := hmul } : X →* Y) g s

/-- One and multiplication preservation imply preservation of list products. -/
@[identification_derivation]
theorem map_list_prod [Monoid X] [Monoid Y]
    (f : X → Y) (hone : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    (l : List X) : f l.prod = (l.map f).prod :=
  _root_.map_list_prod ({ toFun := f, map_one' := hone, map_mul' := hmul } : X →* Y) l

/-- The product of an indexed list is normalized without changing its indexing. -/
@[identification_derivation]
theorem map_list_map_prod [Monoid X] [Monoid Y]
    (f : X → Y) (hone : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    {ι : Type*} (l : List ι) (g : ι → X) :
    f (l.map g).prod = (l.map (fun i ↦ f (g i))).prod :=
  (map_list_prod f hone hmul (l.map g)).trans (congrArg List.prod (List.map_map ..))

end Multiplicative

section Fields

-- A field's inverse and division are total, and the two laws below rely on it at zero, where they
-- hold by 0⁻¹ = 0 and a / 0 = 0. Inline `junk_ok` would hide their equations from the adoption of
-- an identification, so they cite these conventions.
register_junk_convention "total field inversion" for "inverse" at "x0 = 0"
  field_inverse_of_zero : ∀ (K : Type*) [Field K], (0 : K)⁻¹ = 0 := fun _ _ => inv_zero

register_junk_convention "total field division" for "division" at "x1 = 0"
  field_division_by_zero : ∀ (K : Type*) [Field K] (a : K), a / 0 = 0 := fun _ _ _ => div_zero _

variable {X Y : Type*}

/-- A field inclusion preserves inverse; inverse is not a separate definition clause. -/
@[identification_derivation, junk_convention "total field inversion"]
theorem map_inv [Field X] [Field Y] (f : X → Y) (hzero : f 0 = 0) (hone : f 1 = 1)
    (hadd : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = f a * f b) (a : X) : f a⁻¹ = (f a)⁻¹ :=
  _root_.map_inv₀ (⟨⟨⟨f, hone⟩, hmul⟩, hzero, hadd⟩ : X →+* Y) a

/-- A field inclusion preserves division; division is not a separate definition clause. -/
@[identification_derivation, junk_convention "total field division"]
theorem map_div [Field X] [Field Y] (f : X → Y) (hzero : f 0 = 0) (hone : f 1 = 1)
    (hadd : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = f a * f b) (a b : X) : f (a / b) = f a / f b :=
  _root_.map_div₀ (⟨⟨⟨f, hone⟩, hmul⟩, hzero, hadd⟩ : X →+* Y) a b

end Fields

/-- Moving the particular identified map through a list does not alter the list's indexing. -/
@[identification_derivation]
theorem map_list_map {X Y : Type*} (f : X → Y) {ι : Type*}
    (l : List ι) (g : ι → X) :
    (l.map g).map f = l.map (fun i ↦ f (g i)) :=
  List.map_map ..

/-- Preserving and reflecting non-strict order also preserves and reflects strict order. -/
@[identification_derivation]
theorem map_lt {X Y : Type*} [Preorder X] [Preorder Y]
    (f : X → Y) (hle : ∀ a b, f a ≤ f b ↔ a ≤ b) (a b : X) :
    f a < f b ↔ a < b :=
  lt_iff_lt_of_le_iff_le' (hle b a) (hle a b)

end Arta.Almanac.IdentificationLaws
