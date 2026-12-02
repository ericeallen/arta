import ArtaCore.Syntax

/-!
Hand-built translation of the blog's Bessel listing, not a parser result.
Original/bessel_6_26.txt is the byte-for-byte source. Locations are relative to
that 26-line listing, not to the longer proof currently in Corpus/Axler/Ch6B.
The driver supplies the original theorem telescope, with the heading's fact
named hOrthonormal. Chain formulae are computed by the surface translation.
-/
namespace ArtaCore.Input
open Lean

private def bsPlain : Reason := {}
private def bsHence : Reason := { hence := true }
private def bsOnly (facts : Array Name) : Reason :=
  { facts := .only (facts.map Reference.label), results := .only #[] }
private def bsClaim (label : Name) (formula : Written) (justification : Justification)
    (rest : Proof) (reason : Reason := bsPlain) : Proof :=
  .have false reason label formula justification rest

private def besselInnerLinks : Array String := #[
  "⟪w, e k⟫ = ⟪v, e k⟫ - ⟪u, e k⟫", "= 0"]

private def besselInnerChain : Written := .chainFormula besselInnerLinks

private def besselNormLinks : Array String := #[
  "‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2", "≥ ‖u‖ ^ 2",
  "= ∑ k, ‖⟪v, e k⟫‖ ^ 2"]

private def besselNormChain : Written := .chainFormula besselNormLinks

/-- The blog listing's unchanged proof sentences, translated into core nodes. -/
def bessel : Proof :=
  .letDef `u "∑ k, ⟪v, e k⟫ • e k" <|
  .letDef `w "v - u" <|
  bsClaim `hDecomp "v = u + w" (.term "(add_difference v u).symm") <|
  bsClaim `hCoeffs "∀ k, ⟪w, e k⟫ = 0" (.block <|
    .let `k "Fin m" <|
    .show bsPlain besselInnerChain (.block <|
      bsClaim `bsInnerLink1 (.chainEntry besselInnerLinks 0)
        (.closer `rw #["inner_sub_first v u (e k)"]) <|
      bsClaim `bsInnerLink2 (.chainEntry besselInnerLinks 1)
        (.closer `«simp only» #["u", "inner_orthonormal_combination (fun k ↦ ⟪v, e k⟫) k hOrthonormal", "sub_self (⟪v, e k⟫)"]) <|
      .show (bsOnly #[`bsInnerLink1, `bsInnerLink2]) besselInnerChain
        (.closer `trans #["bsInnerLink1", "bsInnerLink2"]))) <|
  bsClaim `hWU "⟪w, u⟫ = 0" (.closer `«simp only» #["u", "inner_sum_second Finset.univ w (fun k ↦ ⟪v, e k⟫ • e k)", "(inner_basic (F := F) (V := V)).2.2.2.2", "hCoeffs", "(fun a : F ↦ ScalarField.multiplicative_commutativity a (0 : F))", "Arta.Almanac.RealOrComplex.zero_mul (F := F)", "sum_zero (A := F) (Finset.univ : Finset (Fin m))", "@sum_equal (Fin m) F _"])
    (reason := bsHence) <|
  bsClaim `hUW "⟪u, w⟫ = 0" (.closer `rw #["inner_conjugate_symmetry (F := F) (V := V)", "hWU", "conjugate_zero (F := F)"])
    (reason := bsHence) <|
  .show { results := .only #[`Corpus.Axler.pythagoras,
      `Corpus.Axler.norm_sq_orthonormal_combination] } besselNormChain (.block <|
    bsClaim `bsNormLink1 (.chainEntry besselNormLinks 0)
      (.closer `rw #["hDecomp", "pythagoras hUW"]) <|
    bsClaim `bsNormLink2 (.chainEntry besselNormLinks 1)
      (.closer `nlinarith #[]) <|
    bsClaim `bsNormLink3 (.chainEntry besselNormLinks 2)
      (.term "norm_sq_orthonormal_combination ‹IsOrthonormal e› _") <|
    .show (bsOnly #[`bsNormLink1, `bsNormLink2, `bsNormLink3]) besselNormChain
      (.closer `trans #["bsNormLink1", "bsNormLink2", "bsNormLink3"]))

/-- Source line per Proof node in the checker's preorder traversal. -/
def besselOrigins : Array Nat :=
  #[6, 7, 8, 10, 11, 12, 12, 14, 14, 16, 19, 21, 21, 23, 25, 25]

end ArtaCore.Input
