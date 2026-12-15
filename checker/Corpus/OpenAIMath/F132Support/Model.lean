-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader.Almanac.FiniteSets

open Arta.Almanac.FiniteSets

namespace OAI.Paper320


attribute [local phrase "X is a set"] Arta.Almanac.Sets.IsSet

arta_book


noncomputable section
open scoped Classical

Definition flip
  Let I be a set.
  Let x : I → Bool and B : Finset I.
  Define flip x B = fun i ↦ if i ∈ B then Bool.not (x i) else x i.

Definition sensitivityAt
  Let I be a set.
  Suppose Fintype I.
  Let f : (I → Bool) → Bool and x : I → Bool.
  Define sensitivityAt f x = (Finset.univ.filter fun i ↦ f (flip x {i}) ≠ f x).card.

Definition sensitivity
  Let I be a set.
  Suppose Fintype I.
  Let f : (I → Bool) → Bool.
  Define sensitivity f = Finset.univ.sup (sensitivityAt f).

Definition blockSensitivityAt
  Let I be a set.
  Suppose Fintype I.
  Let f : (I → Bool) → Bool and x : I → Bool.
  Define blockSensitivityAt f x = Finset.univ.sup fun blocks : Finset (Finset I) ↦
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0.

Definition blockSensitivity
  Let I be a set.
  Suppose Fintype I.
  Let f : (I → Bool) → Bool.
  Define blockSensitivity f = Finset.univ.sup (blockSensitivityAt f).

end

end OAI.Paper320
