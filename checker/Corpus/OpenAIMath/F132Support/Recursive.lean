-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.RecursiveBlocks
import Corpus.OpenAIMath.F132Support.RecursiveOne
import Corpus.OpenAIMath.F132Support.RecursiveZero
import Corpus.OpenAIMath.F132Support.RecursiveJointZero

import ArtaReader

namespace OAI

open Arta.Almanac.Sets

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets

Lemma recursive_four_recurrences
  Let M, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : RegularTournament M.
  Let A : GoodLabeling T.toTournament r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Suppose 0 < r.
  Then let P := recursiveFamily T.toTournament A.label F
      (sideSensitivity P true ≤ M ^ 2 ⋅ sideSensitivity F false +
          r ⋅ sideSensitivity F true) ∧
      (jointSensitivity P true ≤ M ^ 2 ⋅ jointSensitivity F false +
          r ⋅ sideSensitivity F true) ∧
      (sideSensitivity P false ≤ 16 ⋅ sideSensitivity F false + sideSensitivity F true +
        3 ⋅ jointSensitivity F true) ∧
      (jointSensitivity P false ≤ 16 ⋅ sideSensitivity F false +
          3 ⋅ jointSensitivity F true).
Proof
  Let P = recursiveFamily T.toTournament A.label F
  By recursive_side_one, sideSensitivity P true ≤ M ^ 2 ⋅ sideSensitivity F false + r ⋅
      sideSensitivity F true
    := recursive_side_one (T := T.toTournament) (label := A.label) (F := F) (o := M ^ 2) T.outdegree
  By recursive_joint_one, jointSensitivity P true ≤ M ^ 2 ⋅ jointSensitivity F false + r ⋅
      sideSensitivity F true
    := recursive_joint_one (T := T.toTournament) (label := A.label) (F := F) (o := M ^ 2) ‹NestedFamily F› T.outdegree
  By recursive_side_zero, sideSensitivity P false ≤ 16 ⋅ sideSensitivity F false + sideSensitivity F
      true + 3 ⋅ jointSensitivity F true
    := recursive_side_zero (T := T.toTournament) (A := A) (F := F) ‹NestedFamily F› ‹0 < r›
  By recursive_joint_zero, jointSensitivity P false ≤ 16 ⋅ sideSensitivity F false + 3 ⋅
      jointSensitivity F true
    := recursive_joint_zero (T := T.toTournament) (A := A) (F := F) ‹NestedFamily F› ‹0 < r›
  Hence (sideSensitivity P true ≤ M ^ 2 ⋅ sideSensitivity F false + r ⋅ sideSensitivity F true) ∧
      (jointSensitivity P true ≤ M ^ 2 ⋅ jointSensitivity F false + r ⋅ sideSensitivity F true) ∧
      (sideSensitivity P false ≤ 16 ⋅ sideSensitivity F false + sideSensitivity F true + 3 ⋅
      jointSensitivity F true) ∧ (jointSensitivity P false ≤ 16 ⋅ sideSensitivity F false + 3 ⋅
      jointSensitivity F true), as desired
    := by omega

end Paper320

end

end OAI
