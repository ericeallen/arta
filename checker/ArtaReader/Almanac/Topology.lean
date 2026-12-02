import ArtaReader.Almanac.Limits
import Mathlib.Topology.Compactness.Compact


namespace Arta.Almanac.Topology

open Arta.Almanac.Sets

arta_chunk

open Arta.Almanac.Limits

Definition TopologicalStructure (topological space)
  A topological space is a set X together with
    an openness, written open_set s, for s : Set X,
  such that
    (whole space) open_set (Set.univ : Set X);
    (finite intersection) for all s, t : Set X, open_set s → open_set t → open_set (s ∩ t);
    (arbitrary union) for all S : Set (Set X), (∀ s ∈ S, open_set s) → open_set (⋃₀ S).

@[standing_adaptor, instance_reducible]
def toMathlib {X : Type*} [TopologicalStructure X] : TopologicalSpace X where
  IsOpen := open_set
  isOpen_univ := TopologicalStructure.whole_space
  isOpen_inter := TopologicalStructure.finite_intersection
  isOpen_sUnion := TopologicalStructure.arbitrary_union

section Spaces

Throughout, let X be a topological space.

Definition open_subset
  Let s ⊆ X.
  s is open iff open_set s.

Definition closed_subset
  Let s ⊆ X.
  s is closed iff sᶜ is open.

Definition compact_subset
  Let s ⊆ X.
  s is compact iff IsCompact s.

Theorem open_universe
  (Set.univ : Set X) is open.
Proof
  Then (Set.univ : Set X) is open, as desired
    := @isOpen_univ X toMathlib

Theorem open_intersection
  Let s, t ⊆ X.
  Suppose s is open.
  Suppose t is open.
  Then (s ∩ t) is open.
Proof
  Because s is open, (s ∩ t) is open, since t is open
    := IsOpen.inter (s := s) (t := t) (‹s is open›) (‹t is open›)

Theorem open_union
  Let S ⊆ (Set X).
  Suppose ∀ s ∈ S, s is open.
  Then (⋃₀ S) is open.
Proof
  Because ∀ s ∈ S, s is open, (⋃₀ S) is open, as desired
    := isOpen_sUnion (‹∀ s ∈ S, s is open›)

Theorem closed_iff_complement_open
  Let s ⊆ X.
  Then s is closed ↔ sᶜ is open.
Proof
  Then s is closed ↔ sᶜ is open, as desired
    := Iff.rfl

Theorem empty_compact
  (∅ : Set X) is compact.
Proof
  Then (∅ : Set X) is compact, as desired
    := isCompact_empty

end Spaces

section Maps

Throughout, let X be a topological space, and let Y be a topological space and Z be a topological space.

Definition continuous_map
  Let f : X → Y.
  f is continuous iff Continuous f.

Theorem continuous_identity
  (id : X → X) is continuous.
Proof
  Then (id : X → X) is continuous, as desired
    := continuous_id

Theorem continuous_composition
  Let f : X → Y and g : Y → Z.
  Suppose f is continuous.
  Suppose g is continuous.
  Then (g ∘ f) is continuous.
Proof
  Because f is continuous, (g ∘ f) is continuous, since g is continuous
    := (‹g is continuous›).comp (‹f is continuous›)

Theorem open_preimage
  Let f : X → Y and s ⊆ Y.
  Suppose f is continuous.
  Suppose s is open.
  Then (f ⁻¹' s) is open.
Proof
  Because f is continuous, (f ⁻¹' s) is open, since s is open
    := IsOpen.preimage (‹f is continuous›) (‹s is open›)

Theorem compact_image
  Let f : X → Y and s ⊆ X.
  Suppose f is continuous.
  Suppose s is compact.
  Then (f '' s) is compact.
Proof
  Because f is continuous, (f '' s) is compact, since s is compact
    := (‹s is compact›).image (‹f is continuous›)

Theorem continuous_preserves_limit
  Let I be a set.
  Let u : I → X and L ∈ X and l : Filter I and f : X → Y.
  Suppose u tends to L along l.
  Suppose f is continuous.
  Then (f ∘ u) tends to (f L) along l.
Proof
  Because u tends to L along l, (f ∘ u) tends to (f L) along l, since f is continuous
    := ((‹f is continuous›).tendsto L).comp (‹u tends to L along l›)

end Maps

Theorem real_topology
  ℝ, with the openness open_set s = IsOpen s, is a topological space.
Proof
  Then ℝ, with the openness open_set s = IsOpen s, is a topological space, as desired
    := ⟨isOpen_univ, fun _ _ hs ht ↦ hs.inter ht, fun _ hS ↦ isOpen_sUnion hS⟩

end Arta.Almanac.Topology
