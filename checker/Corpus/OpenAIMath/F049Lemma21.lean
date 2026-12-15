-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader.Almanac.Algebra
import ArtaReader.Almanac.RingIdentities
import ArtaReader.Almanac.LeanLibrary.Fin
import ArtaReader.Almanac.LeanLibrary.Nat


open MvPolynomial Arta.Almanac.Ring.Coefficients
open Arta.Almanac.Algebra

set_option maxHeartbeats 3000000

namespace Corpus.OpenAIMath.F049Book

arta_book

Throughout, let B be a commutative ring.

Definition S
  Let H, U, V, W ∈ B.
  Define S H U V W =
    2 ⋅ U ^ 3 ⋅ V + 3 ⋅ U ^ 4 ⋅ W + H ⋅ (V ^ 2 - 3 ⋅ U ^ 2 ⋅ W ^ 2) + H ^ 2 ⋅ W ^ 3.

Definition lifting_ideal
  Let h, x, y, s ∈ B.
  Define I(h, x, y, s) = Ideal.span
    {(X 0 ^ 3 + C h ⋅ X 1 - C x : MvPolynomial (Fin 3) B), -X 0 ^ 2 + C h ⋅ X 2 - C y,
      S (C h) (X 0) (X 1) (X 2) - C s}.

Definition lifting_algebra
  Let h, x, y, s ∈ B.
  Define C(h, x, y, s) = MvPolynomial (Fin 3) B ⧸ I(h, x, y, s).

Definition linear_relation
  Let h, x, y ∈ B.
  Define r(h, x, y) = (C h ⋅ X 1 - C y ⋅ X 0 - C x : MvPolynomial (Fin 2) B).

Definition plane_algebra
  Let h, x, y ∈ B.
  Define A(h, x, y) = MvPolynomial (Fin 2) B ⧸ Ideal.span {r(h, x, y)}.

Definition linear_ideal
  Let h, x, y, s ∈ B.
  Define J(h, x, y, s) = Ideal.span
    {(C h ⋅ X 1 - C y ⋅ X 0 - C x : MvPolynomial (Fin 3) B), C h ⋅ X 2 - C y - X 0 ^ 2,
      C y ^ 2 ⋅ X 2 - C s + C h ⋅ X 1 ^ 2 - 2 ⋅ X 0 ⋅ C y ⋅ X 1}.

Definition linear_algebra
  Let h, x, y, s ∈ B.
  Define D(h, x, y, s) = MvPolynomial (Fin 3) B ⧸ J(h, x, y, s).

attribute [reducible] lifting_algebra plane_algebra linear_algebra

section Lifting

Lemma 2.1 lift (elementary lifting lemma)
  Let h, x, y, s ∈ B.
  Suppose x ^ 2 + y ^ 3 = h ⋅ s.
  Suppose Ideal.span {h, y} = ⊤.
  Then Nonempty (C(h, x, y, s) ≃ₐ[B] Polynomial B).
Proof
  Recall x ^ 2 + y ^ 3 = h ⋅ s, and call this cusp
    := ‹x ^ 2 + y ^ 3 = h ⋅ s›
  Define U : MvPolynomial (Fin 3) B = X 0
  Define V : MvPolynomial (Fin 3) B = X 1
  Define W : MvPolynomial (Fin 3) B = X 2
  (2.2) Because Ideal.span {h, y} = ⊤, choose α, β ∈ B such that α ⋅ h + β ⋅ y = 1
    := bezout_of_span_pair h y ‹Ideal.span {h, y} = ⊤›
  Define G : MvPolynomial (Fin 3) B = X 1
  Define f₀ : MvPolynomial (Fin 3) B →ₐ[B] MvPolynomial (Fin 3) B = aeval ![U, G - U ⋅ W, W]
  Define g₀ : MvPolynomial (Fin 3) B →ₐ[B] MvPolynomial (Fin 3) B = aeval ![U, V + U ⋅ W, W]
  Define σ to be the unique σ ∈ (MvPolynomial (Fin 3) B ≃ₐ[B] MvPolynomial (Fin 3) B) such that
      σ.toAlgHom = f₀ ∧ σ.symm.toAlgHom = g₀
    := mv_three_equiv_unique f₀ g₀
      (by simp only [f₀, g₀, U, evaluation_variable, vector_zero])
      (by simp only [f₀, g₀, U, V, W, G, hom_sub, hom_mul,
            evaluation_variable, vector_zero, vector_one, vector_two, add_then_subtract])
      (by simp only [f₀, g₀, W, evaluation_variable, vector_two])
      (by simp only [f₀, g₀, U, evaluation_variable, vector_zero])
      (by simp only [f₀, g₀, U, V, W, G, hom_add, hom_mul,
            evaluation_variable, vector_zero, vector_one, vector_two, subtract_then_add])
      (by simp only [f₀, g₀, W, evaluation_variable, vector_two])
  Note that σ (X 0) = X 0, and call this substitutionU
    := by
      rw [equiv_apply_of_hom_eq σ f₀ ‹σ.toAlgHom = f₀ ∧ σ.symm.toAlgHom = g₀›.1]
      simp only [f₀, U, evaluation_variable, vector_zero]
  Note that σ (X 1) = X 1 - X 0 ⋅ X 2, and call this substitutionV
    := by
      rw [equiv_apply_of_hom_eq σ f₀ ‹σ.toAlgHom = f₀ ∧ σ.symm.toAlgHom = g₀›.1]
      simp only [f₀, U, W, G, evaluation_variable, vector_one, vector_zero]
  Note that σ (X 2) = X 2, and call this substitutionW
    := by
      rw [equiv_apply_of_hom_eq σ f₀ ‹σ.toAlgHom = f₀ ∧ σ.symm.toAlgHom = g₀›.1]
      simp only [f₀, W, evaluation_variable, vector_two]
  Note that S (C h) U (G - U ⋅ W) W -
      (C h ⋅ G ^ 2 - 2 ⋅ U ⋅ C y ⋅ G + C y ^ 2 ⋅ W) =
      -(2 ⋅ U ⋅ G + W ⋅ (U ^ 2 - C h ⋅ W - C y)) ⋅ (C h ⋅ W - C y - U ^ 2)
    := by simp only [S]; ring
  Also U ^ 3 + C h ⋅ (G - U ⋅ W) - C x - (C h ⋅ G - C y ⋅ U - C x) =
      -U ⋅ (C h ⋅ W - C y - U ^ 2)
    := by ring
  By substitutionU and substitutionV, σ (U ^ 3 + C h ⋅ V - C x) =
      (C h ⋅ G - C y ⋅ U - C x) + (-U) ⋅ (C h ⋅ W - C y - U ^ 2)
    := by
      simp only [U, V, W, G, hom_add, hom_sub, hom_mul, hom_pow, ← coefficient_map, equiv_scalars,
        substitutionU, substitutionV]
      linear_combination (norm := (simp only [U, W, G]; ring)) ‹U ^ 3 + C h ⋅ (G - U ⋅ W) - C x -
        (C h ⋅ G - C y ⋅ U - C x) = -U ⋅ (C h ⋅ W - C y - U ^ 2)›
  By substitutionU and substitutionW, σ (-U ^ 2 + C h ⋅ W - C y) = C h ⋅ W - C y - U ^ 2
    := by
      simp only [U, W, hom_add, hom_sub, hom_mul, hom_neg, hom_pow, ← coefficient_map,
        equiv_scalars, substitutionU, substitutionW]
      ring
  By substitutionU, substitutionV and substitutionW, σ (S (C h) U V W - C s) =
      (C y ^ 2 ⋅ W - C s + C h ⋅ G ^ 2 - 2 ⋅ U ⋅ C y ⋅ G) +
      (-(2 ⋅ U ⋅ G + W ⋅ (U ^ 2 - C h ⋅ W - C y))) ⋅ (C h ⋅ W - C y - U ^ 2)
    := by
      simp only [U, V, W, G, S, hom_add, hom_sub, hom_mul, hom_pow, hom_ofNat,
        ← coefficient_map, equiv_scalars, substitutionU, substitutionV, substitutionW]
      linear_combination (norm := (simp only [S, U, W, G]; ring)) ‹S (C h) U (G - U ⋅ W) W -
        (C h ⋅ G ^ 2 - 2 ⋅ U ⋅ C y ⋅ G + C y ^ 2 ⋅ W) =
        -(2 ⋅ U ⋅ G + W ⋅ (U ^ 2 - C h ⋅ W - C y)) ⋅ (C h ⋅ W - C y - U ^ 2)›
  Note that J(h, x, y, s) = (I(h, x, y, s)).map (σ : MvPolynomial (Fin 3) B →+* _)
    := by
      rw [linear_ideal, lifting_ideal, map_span_three,
        ‹σ (U ^ 3 + C h ⋅ V - C x) =
          (C h ⋅ G - C y ⋅ U - C x) + (-U) ⋅ (C h ⋅ W - C y - U ^ 2)›,
        ‹σ (-U ^ 2 + C h ⋅ W - C y) = C h ⋅ W - C y - U ^ 2›,
        ‹σ (S (C h) U V W - C s) =
          (C y ^ 2 ⋅ W - C s + C h ⋅ G ^ 2 - 2 ⋅ U ⋅ C y ⋅ G) +
          (-(2 ⋅ U ⋅ G + W ⋅ (U ^ 2 - C h ⋅ W - C y))) ⋅ (C h ⋅ W - C y - U ^ 2)›]
      exact (span_three_replace _ _ _ _ _ _ (-U)
        (-(2 ⋅ U ⋅ G + W ⋅ (U ^ 2 - C h ⋅ W - C y))) rfl rfl rfl).symm
  (2.3) Define e₁ to be the unique e₁ ∈ (C(h, x, y, s) ≃ₐ[B] D(h, x, y, s)) such that
      ∀ p : MvPolynomial (Fin 3) B,
        e₁ (Ideal.Quotient.mk (I(h, x, y, s)) p) =
          Ideal.Quotient.mk (J(h, x, y, s)) (σ p)
    := quotient_equiv_unique (I(h, x, y, s)) σ (J(h, x, y, s)) this
  Define U = Ideal.Quotient.mk (Ideal.span {r(h, x, y)}) (X 0)
  Define G = Ideal.Quotient.mk (Ideal.span {r(h, x, y)}) (X 1)
  Note that (algebraMap B (A(h, x, y))) h ⋅ G -
      (algebraMap B (A(h, x, y))) y ⋅ U = (algebraMap B (A(h, x, y))) x
    := quotient_two_linear_relation h x y
  Define c = algebraMap B (A(h, x, y))
  Define a : A(h, x, y) = c y + U ^ 2
  Define b : A(h, x, y) = c s - c h ⋅ G ^ 2 + 2 ⋅ U ⋅ c y ⋅ G
  Define W : Polynomial (A(h, x, y)) = Polynomial.X
  Define ι to be the unique ι ∈ (D(h, x, y, s) ≃ₐ[B]
      (Polynomial (A(h, x, y)) ⧸ Ideal.span {Polynomial.C (c h) ⋅ W - Polynomial.C a,
        Polynomial.C (c y ^ 2) ⋅ W - Polynomial.C b})) such that
      ∀ p, ι (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
        ((splitLast B 2 p).map (Ideal.Quotient.mk (Ideal.span {r(h, x, y)})))
    := quotient_stages_unique (r(h, x, y))
      (C h ⋅ X 1 - C y ⋅ X 0 - C x) (C h ⋅ X 2 - C y - X 0 ^ 2)
      (C y ^ 2 ⋅ X 2 - C s + C h ⋅ X 1 ^ 2 - 2 ⋅ X 0 ⋅ C y ⋅ X 1)
      (Polynomial.C (c h) ⋅ W - Polynomial.C a) (Polynomial.C (c y ^ 2) ⋅ W - Polynomial.C b)
      (by simp only [hom_sub, hom_mul, split_three_zero, split_three_one, splitLast_constant, linear_relation])
      (by
        simp only [hom_sub, hom_mul, hom_pow, split_three_zero, split_three_two,
          splitLast_constant, polynomial_map_sub, polynomial_map_mul, polynomial_map_pow,
          polynomial_map_constant, polynomial_map_variable, quotient_coefficient, a, c, W, U, hom_add]
        rw [subtract_sum])
      (by
        simp only [hom_sub, hom_add, hom_mul, hom_pow, hom_ofNat, split_three_zero, split_three_one,
          split_three_two, splitLast_constant, polynomial_map_sub, polynomial_map_add,
          polynomial_map_mul, polynomial_map_pow, polynomial_map_constant,
          polynomial_map_variable, polynomial_map_ofNat, quotient_coefficient, b, c, W, U, G]
        rw [subtract_sum, ← subtract_difference])
  By cusp, c x ^ 2 + c y ^ 3 = c h ⋅ c s
    := by simpa only [hom_add, hom_pow, hom_mul] using congrArg c cusp
  (2.4) We have c y ^ 2 ⋅ a - c h ⋅ b = (c h ⋅ G - c y ⋅ U) ^ 2 + c y ^ 3 - c h ⋅ c s
                                        := by simp only [a, b]; ring
                                      = c x ^ 2 + c y ^ 3 - c h ⋅ c s
                                        := by rw [‹c h ⋅ G - c y ⋅ U = c x›]
                                      = 0
                                        := by rw [‹c x ^ 2 + c y ^ 3 = c h ⋅ c s›]; ring
  Define r = α ⋅ (1 + β ⋅ y)
  Define q = β ^ 2
  By 2.2, r ⋅ h + q ⋅ y ^ 2 = (1 - β ⋅ y) ⋅ (1 + β ⋅ y) + β ^ 2 ⋅ y ^ 2
                               := by simp only [r, q]; linear_combination (1 + β ⋅ y) ⋅ «2.2»
                            = 1
                               := by ring
  Note that c r ⋅ c h + c q ⋅ c y ^ 2 = 1
    := by
      simpa only [hom_add, hom_mul, hom_pow, hom_one] using
      congrArg c ‹r ⋅ h + q ⋅ y ^ 2 = 1›
  Define W₀ : A(h, x, y) = c r ⋅ a + c q ⋅ b
  By 2.4, c h ⋅ W₀ = (c r ⋅ c h + c q ⋅ c y ^ 2) ⋅ a
                      := by simp only [W₀]; linear_combination (-c q) ⋅ «2.4»
                   = a
                      := by rw [‹c r ⋅ c h + c q ⋅ c y ^ 2 = 1›, one_times]
  By 2.4, c y ^ 2 ⋅ W₀ = (c r ⋅ c h + c q ⋅ c y ^ 2) ⋅ b
                          := by simp only [W₀]; linear_combination c r ⋅ «2.4»
                       = b
                          := by rw [‹c r ⋅ c h + c q ⋅ c y ^ 2 = 1›, one_times]
  Note that Polynomial.C (c r) ⋅ Polynomial.C (c h) +
      Polynomial.C (c q) ⋅ Polynomial.C (c y) ^ 2 = 1
    := by
      simpa only [hom_add, hom_mul, hom_pow, hom_one] using
      congrArg Polynomial.C ‹c r ⋅ c h + c q ⋅ c y ^ 2 = 1›
  Then W - Polynomial.C W₀ = Polynomial.C (c r) ⋅ (Polynomial.C (c h) ⋅ W - Polynomial.C a) +
      Polynomial.C (c q) ⋅ (Polynomial.C (c y ^ 2) ⋅ W - Polynomial.C b)
    := by
      simp only [W₀, hom_add, hom_mul, hom_pow]
      linear_combination -W ⋅ this
  Note that Polynomial.C (c h) ⋅ Polynomial.C W₀ =
      Polynomial.C a
    := by simpa only [hom_mul] using congrArg Polynomial.C ‹c h ⋅ W₀ = a›
  Also Polynomial.C (c h) ⋅ W - Polynomial.C a = Polynomial.C (c h) ⋅ (W - Polynomial.C W₀)
    := by linear_combination this
  Note that Polynomial.C (c y ^ 2) ⋅ Polynomial.C W₀ =
      Polynomial.C b
    := by simpa only [hom_mul, hom_pow] using congrArg Polynomial.C ‹c y ^ 2 ⋅ W₀ = b›
  Also Polynomial.C (c y ^ 2) ⋅ W - Polynomial.C b = Polynomial.C (c y ^ 2) ⋅ (W - Polynomial.C W₀)
    := by linear_combination this
  Hence Ideal.span {Polynomial.C (c h) ⋅ W - Polynomial.C a, Polynomial.C (c y ^ 2) ⋅ W - Polynomial.C b} =
      Ideal.span {W - Polynomial.C W₀}
    := span_pair_eq_singleton _ _ _ _ _ _ _
      ‹W - Polynomial.C W₀ = Polynomial.C (c r) ⋅ (Polynomial.C (c h) ⋅ W - Polynomial.C a) +
        Polynomial.C (c q) ⋅ (Polynomial.C (c y ^ 2) ⋅ W - Polynomial.C b)›
      ‹Polynomial.C (c h) ⋅ W - Polynomial.C a = Polynomial.C (c h) ⋅ (W - Polynomial.C W₀)›
      ‹Polynomial.C (c y ^ 2) ⋅ W - Polynomial.C b = Polynomial.C (c y ^ 2) ⋅ (W - Polynomial.C W₀)›
  Define ε to be the unique ε ∈ ((Polynomial (A(h, x, y)) ⧸
      Ideal.span {Polynomial.C (c h) ⋅ W - Polynomial.C a, Polynomial.C (c y ^ 2) ⋅ W - Polynomial.C b})
      ≃ₐ[B] A(h, x, y)) such that
      ∀ p, ε (Ideal.Quotient.mk _ p) = Polynomial.eval W₀ p
    := evaluation_quotient_unique _ W₀ this
  Remark: Note that ∀ p, ι (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      ((splitLast B 2 p).map (Ideal.Quotient.mk (Ideal.span {r(h, x, y)}))),
      and call this stages
    := ‹∀ p, ι (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
        ((splitLast B 2 p).map (Ideal.Quotient.mk (Ideal.span {r(h, x, y)})))›
  Remark: Note that ∀ p, ε (Ideal.Quotient.mk _ p) = Polynomial.eval W₀ p, and call this evaluation
    := ‹∀ p, ε (Ideal.Quotient.mk _ p) = Polynomial.eval W₀ p›
  Define e₂ = e₁.trans (ι.trans ε)
  Remark: By 2.3, stages and evaluation, e₂ (Ideal.Quotient.mk _ (X 0)) = U
    := by
      simp only [e₂]
      rw [equiv_trans_apply, equiv_trans_apply, «2.3», substitutionU, stages, evaluation]
      simp only [split_three_zero, polynomial_map_constant, polynomial_evaluation_constant, U]
  Remark: By 2.3, stages and evaluation, e₂ (Ideal.Quotient.mk _ (X 1)) = G - U ⋅ W₀
    := by
      simp only [e₂]
      rw [equiv_trans_apply, equiv_trans_apply, «2.3», substitutionV]
      simp only [hom_sub, hom_mul, stages, evaluation, split_three_zero, split_three_one, split_three_two,
        polynomial_map_constant, polynomial_map_variable, polynomial_evaluation_constant,
        polynomial_evaluation_variable, U, G, W]
  Remark: By 2.3, stages and evaluation, e₂ (Ideal.Quotient.mk _ (X 2)) = W₀
    := by
      simp only [e₂]
      rw [equiv_trans_apply, equiv_trans_apply, «2.3», substitutionW, stages, evaluation]
      simp only [split_three_two, polynomial_map_variable, polynomial_evaluation_variable]
  Define T : Polynomial B = Polynomial.X
  (2.6) Define φ to be the unique φ ∈ (MvPolynomial (Fin 2) B →ₐ[B] Polynomial B) such that
          φ (X 0) = Polynomial.C h ⋅ T - Polynomial.C β ⋅ Polynomial.C x ∧
          φ (X 1) = Polynomial.C y ⋅ T + Polynomial.C α ⋅ Polynomial.C x
    := mv_two_unique _ _
  Define ψ to be the unique ψ ∈ (Polynomial B →ₐ[B] A(h, x, y)) such that
      ψ T = c α ⋅ U + c β ⋅ G
    := polynomial_unique _
  Note that ψ T = c α ⋅ U + c β ⋅ G, and call this parameter
    := ‹ψ T = c α ⋅ U + c β ⋅ G›
  By 2.2, Polynomial.C α ⋅ Polynomial.C h + Polynomial.C β ⋅ Polynomial.C y = 1
    := by simpa only [hom_add, hom_mul, hom_one] using congrArg Polynomial.C «2.2»
  This gives φ (C h ⋅ X 1 - C y ⋅ X 0) = Polynomial.C x
    := by
      rw [hom_sub, hom_mul, hom_mul, ← coefficient_map, hom_scalars, hom_scalars,
        polynomial_scalars, «2.6».1, «2.6».2]
      linear_combination Polynomial.C x ⋅
        ‹Polynomial.C α ⋅ Polynomial.C h + Polynomial.C β ⋅ Polynomial.C y = 1›
  By 2.2, c α ⋅ c h + c β ⋅ c y = 1
    := by simpa only [hom_add, hom_mul, hom_one] using congrArg c «2.2»
  Furthermore c h ⋅ (c α ⋅ U + c β ⋅ G) = U + c β ⋅ c x
    := by
      linear_combination U ⋅ ‹c α ⋅ c h + c β ⋅ c y = 1› +
      c β ⋅ ‹c h ⋅ G - c y ⋅ U = c x›
  Furthermore c y ⋅ (c α ⋅ U + c β ⋅ G) = G - c α ⋅ c x
    := by linear_combination G ⋅ ‹c α ⋅ c h + c β ⋅ c y = 1› - c α ⋅ ‹c h ⋅ G - c y ⋅ U = c x›
  By 2.6, φ (C α ⋅ X 0 + C β ⋅ X 1) = T
    := by
      rw [hom_add, hom_mul, hom_mul, ← coefficient_map, hom_scalars, hom_scalars,
        polynomial_scalars, «2.6».1, «2.6».2]
      linear_combination T ⋅
        ‹Polynomial.C α ⋅ Polynomial.C h + Polynomial.C β ⋅ Polynomial.C y = 1›
  Define f to be the unique f ∈ (A(h, x, y) →ₐ[B] Polynomial B) such that
      ∀ p, f (Ideal.Quotient.mk _ p) = φ p
    := quotient_single_lift_unique (r(h, x, y)) φ
      (by rw [linear_relation, hom_sub, ‹φ (C h ⋅ X 1 - C y ⋅ X 0) = Polynomial.C x›,
            ← coefficient_map, hom_scalars, polynomial_scalars, difference_self])
  Note that ∀ p, f (Ideal.Quotient.mk _ p) = φ p, and call this descent
    := ‹∀ p, f (Ideal.Quotient.mk _ p) = φ p›
  By descent, parameter and 2.6, ψ (f U) = U
    := by
      simp only [U]
      rw [descent, «2.6».1, hom_sub, hom_mul, hom_mul, ← polynomial_scalars,
        hom_scalars, hom_scalars, hom_scalars, parameter]
      linear_combination ‹c h ⋅ (c α ⋅ U + c β ⋅ G) = U + c β ⋅ c x›
  By descent, parameter and 2.6, ψ (f G) = G
    := by
      simp only [G]
      rw [descent, «2.6».2, hom_add, hom_mul, hom_mul, ← polynomial_scalars,
        hom_scalars, hom_scalars, hom_scalars, parameter]
      linear_combination ‹c y ⋅ (c α ⋅ U + c β ⋅ G) = G - c α ⋅ c x›
  By descent and parameter, f (ψ T) = T
    := by
      rw [parameter, hom_add, hom_mul, hom_mul, hom_scalars, hom_scalars]
      simp only [U, G, descent]
      simpa only [hom_add, hom_mul, ← coefficient_map, hom_scalars] using
        ‹φ (C α ⋅ X 0 + C β ⋅ X 1) = T›
  Define e to be the unique e ∈ (A(h, x, y) ≃ₐ[B] Polynomial B) such that
      e.toAlgHom = f ∧ e.symm.toAlgHom = ψ
    := inverse_quotient_two_polynomial_unique _ f ψ ‹ψ (f U) = U› ‹ψ (f G) = G› ‹f (ψ T) = T›
  Remark: Note that ∀ u, e u = f u, and call this equivalenceMap
    := equiv_apply_of_hom_eq e f ‹e.toAlgHom = f ∧ e.symm.toAlgHom = ψ›.1
  Define E = e₂.trans e
  Remark: By equivalenceMap and descent, E (Ideal.Quotient.mk _
      (C α ⋅ X 0 + C β ⋅ (X 1 + X 0 ⋅ X 2))) = T
    := by
      simp only [E, equiv_trans_apply, hom_add, hom_sub, hom_mul, ← coefficient_map,
        quotient_scalars, equiv_scalars, ‹e₂ (Ideal.Quotient.mk _ (X 0)) = U›,
        ‹e₂ (Ideal.Quotient.mk _ (X 1)) = G - U ⋅ W₀›,
        ‹e₂ (Ideal.Quotient.mk _ (X 2)) = W₀›, equivalenceMap,
        U, G, descent, polynomial_scalars]
      linear_combination (norm := (simp only [hom_add, hom_mul, ← coefficient_map,
        hom_scalars, polynomial_scalars]; ring)) ‹φ (C α ⋅ X 0 + C β ⋅ X 1) = T›
  Remark: By equivalenceMap, descent and 2.6, E (Ideal.Quotient.mk _ (X 0)) =
      Polynomial.C h ⋅ T - Polynomial.C β ⋅ Polynomial.C x
    := by
      simp only [E, equiv_trans_apply, ‹e₂ (Ideal.Quotient.mk _ (X 0)) = U›,
        equivalenceMap, U, descent, «2.6».1]
  Remark: By equivalenceMap, descent and 2.6, E (Ideal.Quotient.mk _ (X 1 + X 0 ⋅ X 2)) =
      Polynomial.C y ⋅ T + Polynomial.C α ⋅ Polynomial.C x
    := by
      simp only [E, equiv_trans_apply, hom_add, hom_sub, hom_mul,
        ‹e₂ (Ideal.Quotient.mk _ (X 0)) = U›,
        ‹e₂ (Ideal.Quotient.mk _ (X 1)) = G - U ⋅ W₀›,
        ‹e₂ (Ideal.Quotient.mk _ (X 2)) = W₀›, subtract_then_add, equivalenceMap, G, descent, «2.6».2]
  Remark: Note that E (Ideal.Quotient.mk _ (X 2)) = e W₀
    := by
      simp only [E, equiv_trans_apply, ‹e₂ (Ideal.Quotient.mk _ (X 2)) = W₀›]
  Remark: Note that E (Ideal.Quotient.mk _ (X 1)) = E (Ideal.Quotient.mk _ (X 1 + X 0 ⋅ X 2)) -
      E (Ideal.Quotient.mk _ (X 0)) ⋅ E (Ideal.Quotient.mk _ (X 2))
    := by simp only [hom_add, hom_mul]; ring
  We have Nonempty (C(h, x, y, s) ≃ₐ[B] Polynomial B), as desired
    := ⟨E⟩

end Lifting

end Corpus.OpenAIMath.F049Book
