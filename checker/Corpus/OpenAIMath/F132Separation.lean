-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Recurrences
import Corpus.OpenAIMath.F132Support.Construction
import Corpus.OpenAIMath.F132Support.ParameterBounds

namespace Corpus.OpenAIMath.F132

open OAI.Paper320

arta_book


Lemma 4.1 quantitative_profiles (quantitative sensitivity profiles)
  Let d, M ∈ ℕ.
  Suppose 1 ≤ d and 9 ^ (d + 1) ≤ M.
  Let T : RegularTournament M and A : GoodLabeling T.toTournament (Nat.ceil (Real.sqrt M)).
  Let ℓ ∈ ℕ and b ∈ Bool.
  Suppose ℓ ≤ d.
  Then S d ℓ A b ≤ 2 ⋅ (d + 2) ⋅ M ^ (ℓ + b.toNat).
Proof
  By parameter_ge_eighty_one, 81 ≤ M
    := parameter_ge_eighty_one ‹1 ≤ d› ‹9 ^ (d + 1) ≤ M›
  We have 0 < M
    := by omega
  By le_ceil_sqrt_sq, M ≤ (Nat.ceil (Real.sqrt M))^2
    := le_ceil_sqrt_sq M
  Hence 0 < Nat.ceil (Real.sqrt M)
    := by nlinarith
  By parameter_epsilon_budget,
      ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2
    := parameter_epsilon_budget ‹1 ≤ d› ‹9 ^ (d + 1) ≤ M›
  By construction_profiles,
      towerSide T.toTournament A.label (constructionBase d M) (d + 1) ℓ false ≤ 2⋅(d+2)⋅M^ℓ ∧
      towerSide T.toTournament A.label (constructionBase d M) (d + 1) ℓ true ≤ 2⋅(d+2)⋅M^(ℓ+1)
    := construction_profiles (d := d) (T := T) A ‹0 < M› ‹0 < Nat.ceil (Real.sqrt M)› this ℓ ‹ℓ ≤ d›
  We have S d ℓ A false ≤ 2⋅(d+2)⋅M^ℓ ∧ S d ℓ A true ≤ 2⋅(d+2)⋅M^(ℓ+1)
    := by
      unfold S P H
      rw [ite_eq_left ‹ℓ ≤ d›]
      simp only [towerSide, constructionBase, ite_eq_left (show ℓ ≤ d+1 from by omega)] at this
      exact this
  We consider the cases of b
  Case false
    Then S d ℓ A false ≤ 2⋅(d+2)⋅M^(ℓ+Bool.toNat false), as desired
      := (‹S d ℓ A false ≤ 2⋅(d+2)⋅M^ℓ ∧ _›).1
  Case true
    Then S d ℓ A true ≤ 2⋅(d+2)⋅M^(ℓ+Bool.toNat true), as desired
      := (‹S d ℓ A false ≤ 2⋅(d+2)⋅M^ℓ ∧ _›).2

end Corpus.OpenAIMath.F132
