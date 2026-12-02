import ArtaReader.Almanac.Topology
import ArtaReader.Almanac.VectorSpace
import ArtaReader.Almanac.RealOrComplex
import Mathlib.Analysis.Normed.Module.Basic


namespace Arta.Almanac.Normed

arta_chunk

open Arta.Almanac.Field Arta.Almanac.VectorSpace Arta.Almanac.RealOrComplex

Definition NormedStructure (normed space)
  Let F be ℝ or ℂ.
  A normed space over F is a vector space V over F together with
    a norm, written ‖v‖ ∈ ℝ, for v ∈ V,
  such that
    (nonnegativity) for all v ∈ V, 0 ≤ ‖v‖;
    (definiteness) for all v ∈ V, ‖v‖ = 0 ↔ v = 0;
    (triangle inequality) for all u, v ∈ V, ‖u + v‖ ≤ ‖u‖ + ‖v‖;
    (homogeneity) for all a ∈ F and v ∈ V, ‖a • v‖ = ‖a‖ ⋅ ‖v‖.

section Adaptors

-- Register the inherited additive structure with the same determined-base rule.
run_cmd Lean.Elab.Command.liftTermElabM do
  Arta.Standing.registerStructureInstance ``Arta.Almanac.VectorSpace.toAddCommGroup .local
-- Use the native RCLike field, retaining its casts and natural scalar action.
@[instance_reducible]
def toModule {F V : Type*} [RCLike F] [NormedStructure V F] : Module F V :=
  Module.ofMinimalAxioms VectorStructure.distributivity_over_vectors
    VectorStructure.distributivity_over_scalars VectorStructure.scalar_associativity
    VectorStructure.multiplicative_identity

attribute [local instance] toModule

@[standing_adaptor, instance_reducible]
def toNormedAddCommGroup {F V : Type*} [RCLike F] [NormedStructure V F] :
    NormedAddCommGroup V :=
  NormedAddCommGroup.ofCore (𝕜 := F)
    { norm_nonneg := NormedStructure.nonnegativity
      norm_eq_zero_iff := NormedStructure.definiteness
      norm_triangle := NormedStructure.triangle_inequality
      norm_smul := NormedStructure.homogeneity }

@[standing_adaptor, instance_reducible]
noncomputable def toNormedSpace {F V : Type*} [RCLike F] [NormedStructure V F] :
    @NormedSpace F V inferInstance (toNormedAddCommGroup (F := F) (V := V)).toSeminormedAddCommGroup := by
  letI : NormedAddCommGroup V := toNormedAddCommGroup (F := F)
  exact { toModule with norm_smul_le := fun a v =>
      (NormedStructure.homogeneity a v).le }

end Adaptors

Theorem real_normed_space
  ℝ, with the addition, negation, zero, scalar multiplication and norm, is a normed space over ℝ.
Proof
  Then ℝ, with the addition, negation, zero, scalar multiplication and norm, is a normed space over ℝ,
      as desired
    := ⟨add_comm, add_assoc, zero_add, neg_add_cancel, mul_smul, one_smul ℝ, smul_add, add_smul,
      norm_nonneg, fun _ ↦ norm_eq_zero, norm_add_le, norm_smul⟩

Throughout, let F be ℝ or ℂ, and let V be a normed space over F.

Theorem norm_nonnegative
  Let v ∈ V.
  Then 0 ≤ ‖v‖.
Proof
  Then 0 ≤ ‖v‖, as desired
    := norm_nonneg v

Theorem norm_zero_iff
  Let v ∈ V.
  Then ‖v‖ = 0 ↔ v = 0.
Proof
  Then ‖v‖ = 0 ↔ v = 0, as desired
    := norm_eq_zero

Theorem norm_triangle
  Let u, v ∈ V.
  Then ‖u + v‖ ≤ ‖u‖ + ‖v‖.
Proof
  Then ‖u + v‖ ≤ ‖u‖ + ‖v‖, as desired
    := norm_add_le u v

Theorem norm_scalar
  Let a ∈ F and v ∈ V.
  Then ‖a • v‖ = ‖a‖ ⋅ ‖v‖.
Proof
  Then ‖a • v‖ = ‖a‖ ⋅ ‖v‖, as desired
    := norm_smul a v

Theorem norm_negative
  Let v ∈ V.
  Then ‖-v‖ = ‖v‖.
Proof
  Then ‖-v‖ = ‖v‖, as desired
    := norm_neg v

Theorem norm_difference_bound
  Let u, v ∈ V.
  Then |‖u‖ - ‖v‖| ≤ ‖u - v‖.
Proof
  Then |‖u‖ - ‖v‖| ≤ ‖u - v‖, as desired
    := abs_norm_sub_norm_le u v

Theorem norm_continuous
  Continuous (fun v : V ↦ ‖v‖).
Proof
  Then Continuous (fun v : V ↦ ‖v‖), as desired
    := continuous_norm

end Arta.Almanac.Normed
