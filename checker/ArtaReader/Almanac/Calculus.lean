import ArtaReader.Almanac.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


namespace Arta.Almanac.Calculus

arta_chunk

Definition has_derivative
  Let f : ℝ → ℝ and d, x ∈ ℝ.
  f has derivative d at x iff HasDerivAt f d x.

Definition differentiable_at
  Let f : ℝ → ℝ and x ∈ ℝ.
  f is differentiable at x iff DifferentiableAt ℝ f x.

Definition differentiable
  Let f : ℝ → ℝ.
  f is differentiable iff Differentiable ℝ f.

Definition smooth
  Let f : ℝ → ℝ.
  f is smooth iff ContDiff ℝ (⊤ : ℕ∞) f.

Theorem derivative_identity
  Let x ∈ ℝ.
  Then (fun y : ℝ ↦ y) has derivative 1 at x.
Proof
  Then (fun y : ℝ ↦ y) has derivative 1 at x, as desired
    := hasDerivAt_id' x

Theorem derivative_constant
  Let c, x ∈ ℝ.
  Then (fun _ : ℝ ↦ c) has derivative 0 at x.
Proof
  Then (fun _ : ℝ ↦ c) has derivative 0 at x, as desired
    := hasDerivAt_const x c

Theorem derivative_add
  Let f, g : ℝ → ℝ and d, e, x ∈ ℝ.
  Suppose f has derivative d at x.
  Suppose g has derivative e at x.
  Then (fun y ↦ f y + g y) has derivative (d + e) at x.
Proof
  Because f has derivative d at x, (fun y ↦ f y + g y) has derivative (d + e) at x, since g has derivative e at x
    := (‹f has derivative d at x›).add (‹g has derivative e at x›)

Theorem derivative_product
  Let f, g : ℝ → ℝ and d, e, x ∈ ℝ.
  Suppose f has derivative d at x.
  Suppose g has derivative e at x.
  Then (fun y ↦ f y ⋅ g y) has derivative (d ⋅ g x + f x ⋅ e) at x.
Proof
  Because f has derivative d at x, (fun y ↦ f y ⋅ g y) has derivative (d ⋅ g x + f x ⋅ e) at x, since g has derivative e at x
    := (‹f has derivative d at x›).mul (‹g has derivative e at x›)

Theorem derivative_composition
  Let f, g : ℝ → ℝ and d, e, x ∈ ℝ.
  Suppose f has derivative d at x.
  Suppose g has derivative e at (f x).
  Then (g ∘ f) has derivative (e ⋅ d) at x.
Proof
  Because f has derivative d at x, (g ∘ f) has derivative (e ⋅ d) at x, since g has derivative e at (f x)
    := (‹g has derivative e at (f x)›).comp x (‹f has derivative d at x›)

Theorem derivative_value
  Let f : ℝ → ℝ and d, x ∈ ℝ.
  Suppose f has derivative d at x.
  Then deriv f x = d.
Proof
  Because f has derivative d at x, deriv f x = d, as desired
    := (‹f has derivative d at x›).deriv

Theorem derivative_implies_differentiable
  Let f : ℝ → ℝ and d, x ∈ ℝ.
  Suppose f has derivative d at x.
  Then f is differentiable at x.
Proof
  Because f has derivative d at x, f is differentiable at x, as desired
    := (‹f has derivative d at x›).differentiableAt

Theorem differentiable_has_derivative
  Let f : ℝ → ℝ and x ∈ ℝ.
  Suppose f is differentiable at x.
  Then f has derivative (deriv f x) at x.
Proof
  Because f is differentiable at x, f has derivative (deriv f x) at x, as desired
    := (‹f is differentiable at x›).hasDerivAt

Theorem smooth_differentiable
  Let f : ℝ → ℝ.
  Suppose f is smooth.
  Then f is differentiable.
Proof
  Because f is smooth, f is differentiable, as desired
    := (‹f is smooth›).differentiable (by simp)

/-- “f is integrable from a to b” means Lebesgue integrability on [a, b],
with the endpoints reordered when b < a. -/
Definition interval_integrable
  Let f : ℝ → ℝ and a, b ∈ ℝ.
  f is integrable from a to b iff IntervalIntegrable f MeasureTheory.volume a b.

@[junk_condition]
Theorem interval_integrable_add
  Let f, g : ℝ → ℝ and a, b ∈ ℝ.
  Suppose f is integrable from a to b.
  Suppose g is integrable from a to b.
  Then IntervalIntegrable (fun x ↦ f x + g x) MeasureTheory.volume a b.
Proof
  Because f is integrable from a to b, (fun x ↦ f x + g x) is integrable from a to b, as desired, since g is integrable from a to b
    := (‹f is integrable from a to b›).add (‹g is integrable from a to b›)

Theorem interval_integral_add
  Let f, g : ℝ → ℝ and a, b ∈ ℝ.
  Suppose f is integrable from a to b.
  Suppose g is integrable from a to b.
  Then (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x.
Proof
  Because f is integrable from a to b, (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x, since g is integrable from a to b
    := intervalIntegral.integral_add (‹f is integrable from a to b›) (‹g is integrable from a to b›)

Theorem constant_interval_integrable
  Let c, a, b ∈ ℝ.
  Then (fun _ : ℝ ↦ c) is integrable from a to b.
Proof
  Then (fun _ : ℝ ↦ c) is integrable from a to b, as desired
    := intervalIntegrable_const

Theorem interval_integral_constant
  Let c, a, b ∈ ℝ.
  Suppose (fun _ : ℝ ↦ c) is integrable from a to b.
  Then (∫ _ in a..b, c) = (b - a) ⋅ c.
Proof
  Then (∫ _ in a..b, c) = (b - a) ⋅ c, as desired
    := intervalIntegral.integral_const c

Theorem fundamental_theorem
  Let f, g : ℝ → ℝ and a, b ∈ ℝ.
  Suppose ∀ x ∈ Set.uIcc a b, f has derivative (g x) at x.
  Suppose g is integrable from a to b.
  Then (∫ x in a..b, g x) = f b - f a.
Proof
  Because ∀ x ∈ Set.uIcc a b, f has derivative (g x) at x, (∫ x in a..b, g x) = f b - f a, since g is integrable from a to b
    := intervalIntegral.integral_eq_sub_of_hasDerivAt (‹∀ x ∈ Set.uIcc a b, f has derivative (g x) at x›) (‹g is integrable from a to b›)

end Arta.Almanac.Calculus
