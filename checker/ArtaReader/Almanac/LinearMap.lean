import ArtaReader.Almanac.VectorSpace
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range

namespace Arta.Almanac.LinearMap

arta_chunk

open Arta.Almanac.Field Arta.Almanac.VectorSpace
open Arta.Standing (Scalars)

Definition LinearTransformation (linear map)
  Let F be a field.
  Let V and W be vector spaces over F.
  A linear map from V to W is a function T : V → W such that
    (additivity) for all u, v ∈ V, T (u + v) = T u + T v;
    (homogeneity) for all a ∈ F and v ∈ V, T (a • v) = a • T v.

Throughout, let F be a field, and let V be a vector space over F and W be a vector space over F.

/-- A map is data rather than a class assumption, so its conversion is explicit. -/
def LinearTransformation.toMathlib (T : LinearTransformation V W) : V →ₗ[F] W :=
  { toFun := T, map_add' := T.additivity, map_smul' := T.homogeneity }

Definition kernel
  Let T be a linear map from V to W.
  Define kernel T = (LinearTransformation.toMathlib T).ker.

Definition range
  Let T be a linear map from V to W.
  Define range T = (LinearTransformation.toMathlib T).range.

Theorem map_add
  Let T be a linear map from V to W.
  Let u, v ∈ V.
  Then T (u + v) = T u + T v.
Proof
  Then T (u + v) = T u + T v, as desired
    := (LinearTransformation.toMathlib T).map_add u v

Theorem map_smul
  Let T be a linear map from V to W.
  Let a ∈ F and v ∈ V.
  Then T (a • v) = a • T v.
Proof
  Then T (a • v) = a • T v, as desired
    := (LinearTransformation.toMathlib T).map_smul a v

Theorem map_zero
  Let T be a linear map from V to W.
  Then T 0 = 0.
Proof
  Then T 0 = 0, as desired
    := (LinearTransformation.toMathlib T).map_zero

Theorem kernel_iff
  Let T be a linear map from V to W.
  Let v ∈ V.
  Then v ∈ kernel T ↔ T v = 0.
Proof
  Then v ∈ kernel T ↔ T v = 0, as desired
    := _root_.LinearMap.mem_ker

Theorem range_iff
  Let T be a linear map from V to W.
  Let w ∈ W.
  Then w ∈ range T ↔ ∃ v : V, T v = w.
Proof
  Then w ∈ range T ↔ ∃ v : V, T v = w, as desired
    := _root_.LinearMap.mem_range

end Arta.Almanac.LinearMap
