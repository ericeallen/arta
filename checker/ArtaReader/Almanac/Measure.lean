import ArtaReader.Almanac.Topology
import ArtaReader.Almanac.Normed
import ArtaReader.Almanac.ExtendedReals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic


namespace Arta.Almanac.Measure

open Arta.Almanac.Sets

arta_chunk

open scoped ENNReal

open MeasureTheory

Definition MeasurableStructure (measurable space)
  A measurable space is a set X together with
    a measurability, written measurable_set s, for s : Set X,
  such that
    (empty set) measurable_set (∅);
    (complement) for all s : Set X, measurable_set s → measurable_set sᶜ;
    (countable union) ∀ s : ℕ → Set X,
      (∀ n, measurable_set (s n)) → measurable_set (⋃ n, s n).

@[standing_adaptor, instance_reducible]
def toMeasurableSpace {X : Type*} [MeasurableStructure X] : MeasurableSpace X where
  MeasurableSet' := measurable_set
  measurableSet_empty := MeasurableStructure.empty_set
  measurableSet_compl := MeasurableStructure.complement
  measurableSet_iUnion := MeasurableStructure.countable_union

section Structures

attribute [local instance] toMeasurableSpace

/-- A countably additive measure, canonically extended to arbitrary sets. -/
Definition MeasureStructure (measure space)
  A measure space is a measurable space X together with
    a measure, written mass s ∈ ℝ≥0∞, for s : Set X,
  such that
    (empty measure) mass (∅) = 0;
    (countable additivity) ∀ s : ℕ → Set X,
      (∀ n, measurable_set (s n)) → Pairwise (fun i j ↦ Disjoint (s i) (s j)) →
      mass (⋃ n, s n) = ∑' n, mass (s n);
    (outer extension) ∀ s : Set X,
      mass s = ⨅ (t : Set X) (_ : s ⊆ t) (_ : measurable_set t), mass t.

/-- Canonically extend the countably additive assignment on measurable sets. -/
noncomputable def toMeasure {X : Type*} [MeasureStructure X] : MeasureTheory.Measure X :=
  MeasureTheory.Measure.ofMeasurable (fun s _ => mass s) MeasureStructure.empty_measure
    (fun {s} hs hd => MeasureStructure.countable_additivity s hs hd)

@[standing_adaptor, instance_reducible]
def measureMeasurableSpace {X : Type*} [MeasureStructure X] : MeasurableSpace X :=
  toMeasurableSpace

@[standing_adaptor, instance_reducible]
noncomputable def toMeasureSpace {X : Type*} [MeasureStructure X] : MeasureSpace X :=
  { toMeasurableSpace with volume := toMeasure }

end Structures

Throughout, let X be a measure space.

Definition measurable_subset
  Let s ⊆ X.
  s is measurable iff measurable_set s.

Definition integrable
  Let f : X → ℝ and μ : MeasureTheory.Measure X.
  f is integrable with respect to μ iff Integrable f μ.

Definition probability
  Let μ : MeasureTheory.Measure X.
  μ is a probability measure (plural measures) iff μ Set.univ = 1.

Theorem measurable_measure_agrees
  Let s ⊆ X.
  Suppose s is measurable.
  Then volume s = mass s.
Proof
  Because s is measurable, volume s = mass s, as desired
    := MeasureTheory.Measure.ofMeasurable_apply
      (m := fun t _ ↦ mass t) (m0 := MeasureStructure.empty_measure)
      (mU := fun {t} ht hd ↦ MeasureStructure.countable_additivity t ht hd) s (‹s is measurable›)

Theorem measure_agrees
  Let s ⊆ X.
  Then volume s = mass s.
Proof
  Then volume s = mass s, as desired
    := by
      rw [measure_eq_iInf s, MeasureStructure.outer_extension s]
      exact iInf_congr fun t ↦ iInf_congr fun _ ↦ iInf_congr fun ht ↦
        measurable_measure_agrees (s := t) ht

Theorem empty_measurable
  (∅ : Set X) is measurable.
Proof
  Then (∅ : Set X) is measurable, as desired
    := @MeasurableSet.empty X measureMeasurableSpace

Theorem complement_measurable
  Let s ⊆ X.
  Suppose s is measurable.
  Then sᶜ is measurable.
Proof
  Because s is measurable, sᶜ is measurable, as desired
    := MeasurableSet.compl (s := s) (‹s is measurable›)

Theorem empty_measure
  Let μ : MeasureTheory.Measure X.
  Then μ ∅ = 0.
Proof
  Then μ ∅ = 0, as desired
    := measure_empty

Theorem measure_monotone
  Let μ : MeasureTheory.Measure X and s, t ⊆ X.
  Suppose s ⊆ t.
  Then μ s ≤ μ t.
Proof
  Because s ⊆ t, μ s ≤ μ t, as desired
    := measure_mono (‹s ⊆ t›)

Theorem measure_disjoint_union
  Let μ : MeasureTheory.Measure X and s, t ⊆ X.
  Suppose s is measurable.
  Suppose t is measurable.
  Suppose Disjoint s t.
  Then μ (s ∪ t) = μ s + μ t.
Proof
  Because s is disjoint from t, μ (s ∪ t) = μ s + μ t, since t is measurable
    := measure_union (‹Disjoint s t›) (‹t is measurable›)

Theorem measure_countable_union
  Let μ : MeasureTheory.Measure X and s : ℕ → Set X.
  Suppose ∀ n, (s n) is measurable.
  Suppose Pairwise (fun i j ↦ Disjoint (s i) (s j)).
  Then μ (⋃ n, s n) = ∑' n, μ (s n).
Proof
  Because Pairwise (fun i j ↦ (s i) is disjoint from (s j)), μ (⋃ n, s n) = ∑' n, μ (s n), since ∀ n, (s n) is measurable
    := measure_iUnion (‹Pairwise (fun i j ↦ Disjoint (s i) (s j))›) (‹∀ n, (s n) is measurable›)

@[junk_condition]
Theorem integrable_add
  Let μ : MeasureTheory.Measure X and f, g : X → ℝ.
  Suppose f is integrable with respect to μ.
  Suppose g is integrable with respect to μ.
  Then Integrable (fun x ↦ f x + g x) μ.
Proof
  Because f is integrable with respect to μ, (fun x ↦ f x + g x) is integrable with respect to μ, as desired, since g is integrable with respect to μ
    := (‹f is integrable with respect to μ›).add (‹g is integrable with respect to μ›)

Theorem integral_add
  Let μ : MeasureTheory.Measure X and f, g : X → ℝ.
  Suppose f is integrable with respect to μ.
  Suppose g is integrable with respect to μ.
  Then (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ.
Proof
  Because f is integrable with respect to μ, (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ, since g is integrable with respect to μ
    := MeasureTheory.integral_add (‹f is integrable with respect to μ›) (‹g is integrable with respect to μ›)

Theorem integral_nonnegative
  Let μ : MeasureTheory.Measure X and f : X → ℝ.
  Suppose f is integrable with respect to μ.
  Suppose ∀ x, 0 ≤ f x.
  Then 0 ≤ ∫ x, f x ∂μ.
Proof
  Because ∀ x, 0 ≤ f x, 0 ≤ ∫ x, f x ∂μ, as desired
    := integral_nonneg (‹∀ x, 0 ≤ f x›)

Theorem integral_order
  Let μ : MeasureTheory.Measure X and f, g : X → ℝ.
  Suppose f is integrable with respect to μ.
  Suppose g is integrable with respect to μ.
  Suppose ∀ x, f x ≤ g x.
  Then (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ.
Proof
  Because (f is integrable with respect to μ) ∧ (g is integrable with respect to μ),
      (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ, since ∀ x, f x ≤ g x
    := integral_mono (‹(f is integrable with respect to μ) ∧ (g is integrable with respect to μ)›).1 (‹(f is integrable with respect to μ) ∧ (g is integrable with respect to μ)›).2 (‹∀ x, f x ≤ g x›)


-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "data that holds proofs"
  MeasureTheory.Measure.instFunLike, MeasureTheory.MeasureSpace.toMeasurableSpace,
  MeasureTheory.MeasureSpace.volume, Real.measureSpace
-- END scope plumbing

end Arta.Almanac.Measure
