import ArtaReader.Almanac.GRHSource
import ArtaReader.Almanac.Calculation
import ArtaReader.Almanac.Ring
import ArtaReader.Almanac.Complex
import ArtaReader.Almanac.LeanLibrary.Nat
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Mathlib facts about the factors in the two functional equations and induction of
characters. These are the ordinary library steps used in grh-lean, readable edition,
New/Main.lean and New/Reduction/OneSidedBound.lean (72fead10).
Adapted for Arta. Copyright 2026 Anthropic, PBC. See licenses/grh-lean/. -/

namespace Arta.Almanac.DirichletZeros

arta_chunk

open _root_.Complex DirichletCharacter

scoped notation "ζ" => riemannZeta
scoped notation "Λζ" => completedRiemannZeta
scoped notation "L(" s ", " χ ")" => LFunction χ s
scoped notation "Γ(" s ", " χ ")" => gammaFactor χ s
scoped notation "R(" x ", " d ", " q ")" => New.primeRemainder d q x
/-- Restricting an eventual assertion to positive arguments preserves it at +∞. -/
theorem positive_tail_iff {α : Type*} [LinearOrder α] [Zero α] [NoMaxOrder α] (p : α → Prop) :
    (∀ᶠ x in Filter.atTop, 0 < x → p x) ↔ ∀ᶠ x in Filter.atTop, p x := by
  constructor
  · intro hg
    filter_upwards [hg, Filter.eventually_gt_atTop (0 : α)] with x hx hx_pos
    exact hx hx_pos
  · intro h
    exact h.mono fun _ hx _ ↦ hx

-- The renderer separates a word formula's prose from its mathematical arguments.
scoped syntax (name := positiveTail)
  "for " "sufficiently " "large " "positive " ident (" ∈ " term:arg)? ", " term : term
macro_rules
  | `(for sufficiently large positive $x:ident ∈ $ty:term, $body:term) =>
    `(Filter.Eventually (fun ($x : $ty) => 0 < $x → $body) Filter.atTop)
  | `(for sufficiently large positive $x:ident, $body:term) =>
    `(Filter.Eventually (fun ($x : ℝ) => 0 < $x → $body) Filter.atTop)
scoped notation "H" => DirichletLNonvanishingRightOfHalf
theorem not_one_of_re_lt_one {s : ℂ} (h : re s < 1) : s ≠ 1 := by
  rintro rfl
  exact (lt_irrefl _ h)

theorem reflection_not_one_iff {s : ℂ} : 1 - s ≠ 1 ↔ s ≠ 0 := by simp

theorem reflection_not_one {s : ℂ} (h : s ≠ 0) : 1 - s ≠ 1 := reflection_not_one_iff.mpr h

theorem not_zero_of_positive_re {s : ℂ} (h : 0 < re s) : s ≠ 0 :=
  _root_.Complex.ne_zero_of_re_pos h

theorem gammaFactor_nonzero {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h : 0 < re s) : χ.gammaFactor s ≠ 0 := by
  classical
  rw [gammaFactor]
  split
  · exact Gammaℝ_ne_zero_of_re_pos h
  · apply Gammaℝ_ne_zero_of_re_pos
    rw [add_re, one_re]
    linarith

theorem reflection_re (s : ℂ) : re (1 - s) = 1 - re s := rfl

theorem half_of_reflected_bounds {s : ℂ} (h : re s ≤ 1 / 2) (h' : re (1 - s) ≤ 1 / 2) :
    re s = 1 / 2 := by
  linarith [reflection_re s]

theorem positive_of_half_le {x : ℝ} (h : 1 / 2 ≤ x) : 0 < x := by linarith

theorem nonzero_of_half_le_re {s : ℂ} (h : 1 / 2 ≤ re s) : s ≠ 0 :=
  not_zero_of_positive_re (positive_of_half_le h)

theorem not_to_the_right {a b : ℝ} (h : ¬ b < a) : a ≤ b := le_of_not_gt h

theorem positive_not_zero {a : ℝ} (h : 0 < a) : a ≠ 0 := h.ne'

theorem zeta_at_zero : ζ 0 = -1 / 2 := riemannZeta_zero

theorem distinct_from_zero {s : ℂ} (hs : ζ s = 0) (h : ζ 0 = -1 / 2) : s ≠ 0 := by
  rintro rfl
  rw [hs] at h
  norm_num at h

/-- The poles of the gamma factor, with zero singled out. -/
theorem gamma_zero_or_negative_even {s : ℂ} (h : Gammaℝ s = 0) :
    s = 0 ∨ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  cases n with
  | zero => exact Or.inl (by simpa using hn)
  | succ n => exact Or.inr ⟨n, by simpa only [Nat.cast_succ, neg_mul] using hn⟩

/-- A zeta zero outside the negative even integers is a regular point of the real gamma factor. -/
theorem gamma_nonzero_of_nontrivial {s : ℂ} (hz : ζ s = 0)
    (hn : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) : Gammaℝ s ≠ 0 :=
  fun h ↦ hn ((gamma_zero_or_negative_even h).resolve_left (distinct_from_zero hz zeta_at_zero))

theorem completed_zero {s : ℂ} (h₀ : s ≠ 0) (hΓ : Gammaℝ s ≠ 0) (hz : ζ s = 0) :
    Λζ s = 0 := by
  rw [riemannZeta_def_of_ne_zero h₀] at hz
  exact (div_eq_zero_iff.mp hz).resolve_right hΓ

theorem completed_reflection (s : ℂ) : Λζ (1 - s) = Λζ s := completedRiemannZeta_one_sub s

theorem zeta_zero_of_completed_zero {z : ℂ} (hz : z ≠ 0) (h : Λζ z = 0) : ζ z = 0 := by
  rw [riemannZeta_def_of_ne_zero hz, h, zero_div]

theorem reflection_not_zero_iff {s : ℂ} : 1 - s ≠ 0 ↔ s ≠ 1 := sub_ne_zero.trans ne_comm

theorem reflection_not_zero {s : ℂ} (h : s ≠ 1) : 1 - s ≠ 0 := reflection_not_zero_iff.mpr h

theorem modulus_one (z : ℂ) : L(z, (1 : DirichletCharacter ℂ 1)) = ζ z :=
  congrFun DirichletCharacter.LFunction_modOne_eq z

/-- Nonvanishing to the right bounds the real part of a zero away from the pole. -/
theorem zero_bound (h : H) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {z : ℂ}
    (hp : z ≠ 1) (hz : L(z, χ) = 0) : re z ≤ 1 / 2 :=
  not_to_the_right (fun hr ↦ h N χ z hr (.inr hp) hz)

/-- Apply half-plane nonvanishing to zeta as the L-function of the character modulo one. -/
theorem zeta_zero_bound (h : H) {z : ℂ} (hp : z ≠ 1) (hz : ζ z = 0) : re z ≤ 1 / 2 :=
  zero_bound h (1 : DirichletCharacter ℂ 1) hp ((modulus_one z).trans hz)

theorem nonzero_at_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {ρ : ℂ} (hρ : ρ = 1) (hp : χ ≠ 1 ∨ ρ ≠ 1) : L(ρ, χ) ≠ 0 :=
  χ.LFunction_ne_zero_of_one_le_re hp (by simpa only [hρ, one_re] using (le_refl (1 : ℝ)))

theorem between {x y : ℝ} (h : x < y) : ∃ z, x < z ∧ z < y := exists_between h

theorem modulus_pos (q : ℕ) [NeZero q] : 0 < q := NeZero.pos q

theorem coprime_twice_successor {d : ℕ} (h : d % 2 = 1) : d.Coprime (2 * (d + 1)) :=
  ((Nat.odd_iff.mpr h).coprime_two_right).mul_right (by simp)

/-- The half-level is positive, so its predecessor has the indicated successor. -/
theorem half_level_predecessor (q : ℕ) [NeZero q] : ∃ d : ℕ, d + 1 = 9240 * q := by
  have h := modulus_pos q
  exact ⟨9240 * q - 1, by omega⟩

/-- One less than half the level is 7 modulo 8 and coprime to the full level. -/
theorem class_at_half_level {q d : ℕ} (hd : d + 1 = 9240 * q) :
    d % 8 = 7 ∧ d.Coprime (18480 * q) := by
  rw [show 18480 * q = 2 * (d + 1) by omega]
  exact ⟨by omega, coprime_twice_successor (by omega)⟩

theorem half_level_class {d d₀ q : ℕ} (hd : d₀ + 1 = 9240 * q)
    (hc : d ≡ d₀ [MOD 18480 * q]) : d ≡ 18480 * q / 2 - 1 [MOD 18480 * q] :=
  (show d₀ = 18480 * q / 2 - 1 by omega) ▸ hc

theorem odd_ne_two {d : ℕ} (h : d % 2 = 1) : d ≠ 2 := by omega

theorem eight_divides_level (q : ℕ) : 8 ∣ 18480 * q := by omega

theorem positive_difference {a b : ℝ} (h : b < a) : 0 < a - b := sub_pos.mpr h

theorem divides_level (q : ℕ) : 18480 ∣ 18480 * q := dvd_mul_right 18480 q

/-- The residue class in the one-sided bound uses ordinary subtraction at every admissible modulus. -/
@[junk_condition] theorem one_le_half_of_level {q : ℕ} [NeZero q] (h : 18480 ∣ q) : 1 ≤ q / 2 := by
  have : 18480 ≤ q := Nat.le_of_dvd (NeZero.pos q) h
  omega

/-- The one-sided bound at the given ε = β − ½, whose exponent −½ + ε is β − 1. -/
theorem shifted_power_bound {f : ℝ → ℝ} {β : ℝ}
    (h : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ x in Filter.atTop, f x ≤ x ^ (-1 / 2 + ε)) (hε : 0 < β - 1 / 2) :
    ∀ᶠ x in Filter.atTop, 0 < x → f x ≤ x ^ (β - 1) :=
  (positive_tail_iff _).mpr ((show -1 / 2 + (β - 1 / 2) = β - 1 by ring) ▸ h hε)

/-- A family of estimates on the positive tail suffices for a criterion at infinity. -/
theorem family_at_top {ι : Type} {p : ι → Prop} {f : ι → ℝ → Prop}
    (h : ∀ i, p i → ∀ᶠ x in Filter.atTop, 0 < x → f i x) :
    ∀ i, p i → ∀ᶠ x in Filter.atTop, f i x :=
  fun i hi ↦ (positive_tail_iff _).mp (h i hi)

/-- The finite Euler factors in the change-of-level formula at modulus 18480 q. -/
noncomputable def eulerFactors {q : ℕ} (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℂ :=
  ∏ p ∈ (18480 * q).primeFactors, (1 - χ p * (p : ℂ) ^ (-ρ))

scoped notation "E(" s ", " χ ")" => eulerFactors χ s

/-- The character induced at the multiple 18480 q. -/
noncomputable def inducedCharacter {q : ℕ} (χ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (18480 * q) := χ.changeLevel (dvd_mul_left q 18480)

theorem induced_product {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ}
    (hp : χ ≠ 1 ∨ ρ ≠ 1) :
    (inducedCharacter χ).LFunction ρ = χ.LFunction ρ * eulerFactors χ ρ :=
  LFunction_changeLevel _ χ hp

theorem left_factor_nonzero {a b : ℂ} (h : a * b ≠ 0) : a ≠ 0 := left_ne_zero_of_mul h

scoped notation:50 n:51 " is " "a " "positive " "modulus" => NeZero n
scoped notation:50 m:51 " is " "coprime " "to " n:51 => Nat.Coprime m n
scoped notation "the " "induced " "character " "of " χ:arg =>
  inducedCharacter χ

arta_plumbing "the real line has no greatest element" instNoMaxOrderOfNontrivial

arta_plumbing "arithmetic on moduli, characters, and their values"
  Complex.instField, MulChar.hasInv, MulChar.hasOne, ZMod.commRing,
  Real.instPreorder, Real.instDivInvMonoid, Nat.instMulZeroClass

end Arta.Almanac.DirichletZeros
