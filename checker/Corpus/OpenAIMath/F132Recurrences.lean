-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Construction
import Corpus.OpenAIMath.F132Support.TowerProfiles

namespace Corpus.OpenAIMath.F132

open OAI.Paper320

arta_book

Proposition 3.1 sensitivity_recurrences (sensitivity recurrences)
  Let d, M ∈ ℕ.
  Suppose 1 ≤ d and 3 ≤ M.
  Let T : RegularTournament M and A : GoodLabeling T.toTournament (Nat.ceil (Real.sqrt M)).
  Let ℓ ∈ ℕ.
  Suppose 1 ≤ ℓ and ℓ ≤ d.
  Then S d ℓ A true ≤ M ^ 2 ⋅ S d (ℓ - 1) A false +
      Nat.ceil (Real.sqrt M) ⋅ S d (ℓ - 1) A true ∧
    J d ℓ A true ≤ M ^ 2 ⋅ J d (ℓ - 1) A false +
      Nat.ceil (Real.sqrt M) ⋅ S d (ℓ - 1) A true ∧
    S d ℓ A false ≤ 16 ⋅ S d (ℓ - 1) A false +
      S d (ℓ - 1) A true + 3 ⋅ J d (ℓ - 1) A true ∧
    J d ℓ A false ≤ 16 ⋅ S d (ℓ - 1) A false + 3 ⋅ J d (ℓ - 1) A true.
Proof
  Note ℓ - 1 < d + 1
    := by omega
  Note ℓ ≤ d + 1
    := by omega
  Note ℓ - 1 ≤ d
    := by omega
  Note ℓ - 1 + 1 = ℓ
    := by omega
  By le_ceil_sqrt_sq, M ≤ (Nat.ceil (Real.sqrt M)) ^ 2
    := le_ceil_sqrt_sq M
  Note 0 < Nat.ceil (Real.sqrt M)
    := by nlinarith
  By initialFamily_nested and baseExtension_same,
      NestedFamily (baseExtension (d + 1) (initialFamily d M) (d + 1))
    := by simp only [baseExtension_same]; exact initialFamily_nested (d := d) (M := M)
  Because (ℓ - 1 < d + 1) ∧ (0 < Nat.ceil (Real.sqrt M)), (towerSide T.toTournament A.label (baseExtension (d + 1) (initialFamily d M))
          (d + 1) (ℓ - 1 + 1) true ≤
        M ^ 2 ⋅ towerSide T.toTournament A.label (baseExtension (d + 1) (initialFamily d M))
          (d + 1) (ℓ - 1) false +
        Nat.ceil (Real.sqrt M) ⋅ towerSide T.toTournament A.label
          (baseExtension (d + 1) (initialFamily d M)) (d + 1) (ℓ - 1) true) ∧
      (towerJoint T.toTournament A.label (baseExtension (d + 1) (initialFamily d M))
          (d + 1) (ℓ - 1 + 1) true ≤
        M ^ 2 ⋅ towerJoint T.toTournament A.label (baseExtension (d + 1) (initialFamily d M))
          (d + 1) (ℓ - 1) false +
        Nat.ceil (Real.sqrt M) ⋅ towerSide T.toTournament A.label
          (baseExtension (d + 1) (initialFamily d M)) (d + 1) (ℓ - 1) true) ∧
      (towerSide T.toTournament A.label (baseExtension (d + 1) (initialFamily d M))
          (d + 1) (ℓ - 1 + 1) false ≤
        16 ⋅ towerSide T.toTournament A.label (baseExtension (d + 1) (initialFamily d M))
          (d + 1) (ℓ - 1) false +
        towerSide T.toTournament A.label (baseExtension (d + 1) (initialFamily d M))
          (d + 1) (ℓ - 1) true +
        3 ⋅ towerJoint T.toTournament A.label (baseExtension (d + 1) (initialFamily d M))
          (d + 1) (ℓ - 1) true) ∧
      (towerJoint T.toTournament A.label (baseExtension (d + 1) (initialFamily d M))
          (d + 1) (ℓ - 1 + 1) false ≤
        16 ⋅ towerSide T.toTournament A.label (baseExtension (d + 1) (initialFamily d M))
          (d + 1) (ℓ - 1) false +
        3 ⋅ towerJoint T.toTournament A.label (baseExtension (d + 1) (initialFamily d M))
          (d + 1) (ℓ - 1) true) using tower_four_recurrences
    := tower_four_recurrences (T := T) (A := A) (base := baseExtension (d + 1) (initialFamily d M))
      (D := d + 1) (n := ℓ - 1) (‹(ℓ - 1 < d + 1) ∧ (0 < Nat.ceil (Real.sqrt M))›).1 (‹(ℓ - 1 < d + 1) ∧ (0 < Nat.ceil (Real.sqrt M))›).2 this
  Hence S d ℓ A true ≤ M ^ 2 ⋅ S d (ℓ - 1) A false +
        Nat.ceil (Real.sqrt M) ⋅ S d (ℓ - 1) A true ∧
      J d ℓ A true ≤ M ^ 2 ⋅ J d (ℓ - 1) A false +
        Nat.ceil (Real.sqrt M) ⋅ S d (ℓ - 1) A true ∧
      S d ℓ A false ≤ 16 ⋅ S d (ℓ - 1) A false +
        S d (ℓ - 1) A true + 3 ⋅ J d (ℓ - 1) A true ∧
      J d ℓ A false ≤ 16 ⋅ S d (ℓ - 1) A false + 3 ⋅ J d (ℓ - 1) A true, as desired
    := by
      rw [‹ℓ - 1 + 1 = ℓ›] at this
      simp only [towerSide, towerJoint, ite_eq_left ‹ℓ ≤ d + 1›,
        Nat.le_of_lt ‹ℓ - 1 < d + 1›, ↓reduceIte] at this
      unfold S J P H
      rw [ite_eq_left ‹ℓ ≤ d›, ite_eq_left ‹ℓ - 1 ≤ d›]
      exact this

end Corpus.OpenAIMath.F132
