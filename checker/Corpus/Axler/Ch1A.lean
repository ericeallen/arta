import Corpus.Axler.Identifications
import ArtaReader.Almanac.FiniteSets


open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field

open Arta.Almanac.Identifications

namespace Corpus.Axler

arta_book source Axler2024

-- LADR 1.1, lines 626–627: "we think of 𝐑 as a subset of 𝐂".
Throughout, we think of ℝ as a subfield of ℂ.

Throughout, let F be ℝ or ℂ.
-- LADR 1.6, line 731: "𝐅 stands for either 𝐑 or 𝐂", together with 1.1.
Throughout, we think of ℝ as a subfield of F.
Throughout, let n ∈ ℕ, and suppose 0 < n.

Definition 1.11 Fn
  Define Fn = Fin n → F.

Theorem 1.13 add_Fn (addition in Fⁿ)
  For all x, y ∈ Fin n → F, x + y = fun k ↦ x k + y k.
Proof
  Let x, y ∈ Fin n → F
  Then x + y = fun k ↦ x k + y k, as desired
    := rfl

Theorem 1.14 add_comm_Fn (commutativity of addition in Fⁿ)
  For all x, y ∈ Fin n → F, x + y = y + x.
Proof
  Let x, y ∈ Fin n → F
  We claim that for all k ∈ Fin n, x k + y k = y k + x k
    Let k ∈ Fin n
    By addition_commutative, x k + y k = y k + x k
      := addition_commutative (x k) (y k)
  Then x + y = (fun k ↦ x k) + (fun k ↦ y k)
               := rfl
             = (fun k ↦ x k + y k) using 1.13
               := add_Fn n ‹0 < n› _ _
             = (fun k ↦ y k + x k)
               := funext this
             = (fun k ↦ y k) + (fun k ↦ x k) using 1.13
               := (add_Fn n ‹0 < n› _ _).symm
             = y + x
               := rfl

end Corpus.Axler
