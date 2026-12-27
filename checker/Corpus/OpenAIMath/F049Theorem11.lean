-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F049Lemma21
import ArtaReader.Almanac.Complex
import ArtaReader.Almanac.Polynomial

open MvPolynomial Arta.Almanac.Ring.Coefficients Arta.Almanac.Algebra
open Arta.Almanac.Polynomial (jacobian)
open Arta.Almanac.Complex (zero_not_unit)

set_option maxHeartbeats 3000000

namespace Corpus.OpenAIMath.F049Book

arta_book

Definition p
  Let A be a commutative ring
  Let x, y, s ∈ A
  Define p x y s = -2 ⋅ s ^ 2 ⋅ x + 3 ⋅ s ⋅ y ^ 2 - 3 ⋅ s ^ 3 ⋅ y

Definition ambient_ring
  Define R = MvPolynomial (Fin 4) ℂ

attribute [reducible] R

section Ambient

Definition x
  Define x = (X 1 ^ 3 + X 0 ⋅ X 2 : R)

Definition y
  Define y = (-X 1 ^ 2 + X 0 ⋅ X 3 : R)

Definition s
  Define s = (S (X 0) (X 1) (X 2) (X 3) : R)

Definition F
  Define F = (X 0 - p x y s - 1 : R)

Definition coordinate
  Let n ∈ ℕ and f : MvPolynomial (Fin n) ℂ
  f is a coordinate iff ∃ (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (i : Fin n), i.val = 0 ∧ e (X i) = f

Definition base_ideal
  Define I₀ = Ideal.span
    {(X 0 - 1 - p (X 1) (X 2) (X 3) : MvPolynomial (Fin 4) ℂ),
      X 1 ^ 2 + X 2 ^ 3 - X 3 ⋅ X 0}

Definition base_algebra
  Define B₀ = MvPolynomial (Fin 4) ℂ ⧸ I₀

Definition translated_ideal
  Define I₁ = Ideal.span {(X 0 ^ 2 + X 1 ^ 3 - X 2 : MvPolynomial (Fin 3) ℂ)}

Definition translated_algebra
  Define B₁ = MvPolynomial (Fin 3) ℂ ⧸ I₁

attribute [reducible] B₀ B₁

section Residues

Definition residue
  Let i ∈ Fin 4
  Define b i = Ideal.Quotient.mk I₀ (X i)

Definition lifting_fibre
  Define C₀ = C(b 0, b 1, b 2, b 3)

attribute [reducible] C₀

section Proofs

Lemma 3.1 cusp
  x ^ 2 + y ^ 3 = X 0 ⋅ s
Proof
  By the definitions of x, y and s, x ^ 2 + y ^ 3 = X 0 ⋅ s, as desired
    := by simp only [x, y, s, S]; ring

Lemma 3.3 shift
  Let A be a commutative ring
  Let x₀, y₀, s₀ ∈ A
  Then (x₀ + s₀ ^ 3) ^ 2 + (y₀ - s₀ ^ 2) ^ 3 = x₀ ^ 2 + y₀ ^ 3 - s₀ ⋅ p x₀ y₀ s₀
Proof
  By the definition of p, (x₀ + s₀ ^ 3) ^ 2 + (y₀ - s₀ ^ 2) ^ 3 = x₀ ^ 2 + y₀ ^ 3 - s₀ ⋅ p x₀ y₀ s₀, as desired
    := by simp only [p]; ring

Lemma base_plane
  Nonempty (B₀ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
Proof
  Define h : B₀ = Ideal.Quotient.mk I₀ (X 0)
  Define x₀ : B₀ = Ideal.Quotient.mk I₀ (X 1)
  Define y₀ : B₀ = Ideal.Quotient.mk I₀ (X 2)
  Define s₀ : B₀ = Ideal.Quotient.mk I₀ (X 3)
  (3.4) Note that h - 1 - p x₀ y₀ s₀ = 0 ∧ x₀ ^ 2 + y₀ ^ 3 - s₀ ⋅ h = 0
    := quotient_pair_zero _ _
  Define X' : B₁ = Ideal.Quotient.mk I₁ (X 0)
  Define Y' : B₁ = Ideal.Quotient.mk I₁ (X 1)
  Define s' : B₁ = Ideal.Quotient.mk I₁ (X 2)
  Note that X' ^ 2 + Y' ^ 3 - s' = 0, and call this graph
    := quotient_generator_zero _
  Define f₀ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] B₁ =
    aeval ![1 + p (X' - s' ^ 3) (Y' + s' ^ 2) s', X' - s' ^ 3, Y' + s' ^ 2, s']
  Define g₀ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] B₀ = aeval ![x₀ + s₀ ^ 3, y₀ - s₀ ^ 2, s₀]
  By 3.3 and graph, (X' - s' ^ 3) ^ 2 + (Y' + s' ^ 2) ^ 3 -
      s' ⋅ (1 + p (X' - s' ^ 3) (Y' + s' ^ 2) s') = 0
    := by
      linear_combination (norm := (
        simp only [p]
        ring)) graph -
      shift (X' - s' ^ 3) (Y' + s' ^ 2) s'
  Note that f₀ (X 0 - 1 - p (X 1) (X 2) (X 3)) = 0
    := by simp only [f₀, p, hom_sub, hom_add, hom_mul, hom_pow, hom_neg, hom_ofNat,
        hom_one, evaluation_variable, vector_zero, vector_one, vector_at_two, vector_three,
        vector_head, vector_tail]; ring
  Note that f₀ (X 1 ^ 2 + X 2 ^ 3 - X 3 ⋅ X 0) = 0
    := by simpa only [f₀, hom_sub, hom_add, hom_mul, hom_pow, evaluation_variable,
        vector_zero, vector_one, vector_at_two, vector_three, vector_head, vector_tail] using
      ‹(X' - s' ^ 3) ^ 2 + (Y' + s' ^ 2) ^ 3 -
        s' ⋅ (1 + p (X' - s' ^ 3) (Y' + s' ^ 2) s') = 0›
  Define f to be the unique f ∈ (B₀ →ₐ[ℂ] B₁) such that
      ∀ q, f (Ideal.Quotient.mk I₀ q) = f₀ q
    := quotient_pair_lift_unique _ _ f₀
      ‹f₀ (X 0 - 1 - p (X 1) (X 2) (X 3)) = 0› this
  By 3.3 and 3.4, (x₀ + s₀ ^ 3) ^ 2 + (y₀ - s₀ ^ 2) ^ 3 - s₀ = 0
    := by rw [shift x₀ y₀ s₀]; linear_combination «3.4».2 + s₀ ⋅ «3.4».1
  Define g to be the unique g ∈ (B₁ →ₐ[ℂ] B₀) such that
      ∀ q, g (Ideal.Quotient.mk I₁ q) = g₀ q
    := quotient_single_lift_unique _ g₀
      (by simpa only [g₀, hom_sub, hom_add, hom_pow, evaluation_variable,
            vector_zero, vector_one, vector_two] using this)
  Because ∀ q, g (Ideal.Quotient.mk I₁ q) = g₀ q, g X' = x₀ + s₀ ^ 3 ∧ g Y' = y₀ - s₀ ^ 2 ∧ g s' = s₀
    := by simp only [X', Y', s', ‹∀ q, g (Ideal.Quotient.mk I₁ q) = g₀ q›, g₀, evaluation_variable,
        vector_zero, vector_one, vector_two, and_self]
  Note that g X' = x₀ + s₀ ^ 3 ∧ g Y' = y₀ - s₀ ^ 2 ∧ g s' = s₀, and call this inverseImages
    := this
  Because ∀ q, f (Ideal.Quotient.mk I₀ q) = f₀ q, f h = 1 + p (X' - s' ^ 3) (Y' + s' ^ 2) s' ∧
      f x₀ = X' - s' ^ 3 ∧ f y₀ = Y' + s' ^ 2 ∧ f s₀ = s'
    := by simp only [h, x₀, y₀, s₀, ‹∀ q, f (Ideal.Quotient.mk I₀ q) = f₀ q›, f₀, evaluation_variable,
        vector_zero, vector_one, vector_at_two, vector_three, vector_head, vector_tail, and_self]
  Note that f h = 1 + p (X' - s' ^ 3) (Y' + s' ^ 2) s' ∧
      f x₀ = X' - s' ^ 3 ∧ f y₀ = Y' + s' ^ 2 ∧ f s₀ = s', and call this images
    := this
  By images, inverseImages and 3.4, g (f h) = h
    := by
      simp only [images.1, p, hom_add, hom_sub, hom_mul, hom_pow, hom_neg, hom_ofNat,
        hom_one, inverseImages.1, inverseImages.2.1, inverseImages.2.2]
      linear_combination (norm := (
        simp only [p]
        ring)) -«3.4».1
  By images and inverseImages, g (f x₀) = x₀
    := by rw [images.2.1, hom_sub, hom_pow, inverseImages.1, inverseImages.2.2]; ring
  By images and inverseImages, g (f y₀) = y₀
    := by rw [images.2.2.1, hom_add, hom_pow, inverseImages.2.1, inverseImages.2.2]; ring
  By images and inverseImages, g (f s₀) = s₀
    := by rw [images.2.2.2, inverseImages.2.2]
  By images and inverseImages, f (g X') = X'
    := by rw [inverseImages.1, hom_add, hom_pow, images.2.1, images.2.2.2]; ring
  By images and inverseImages, f (g Y') = Y'
    := by rw [inverseImages.2.1, hom_sub, hom_pow, images.2.2.1, images.2.2.2]; ring
  By images and inverseImages, f (g s') = s'
    := by rw [inverseImages.2.2, images.2.2.2]
  Note that g (f x₀) = x₀ ∧
      (∀ i : Fin 2, g (f (Ideal.Quotient.mk I₀ (X i.succ.succ))) =
        Ideal.Quotient.mk I₀ (X i.succ.succ))
    := ⟨‹g (f x₀) = x₀›, forall_two.mpr ⟨‹g (f y₀) = y₀›, ‹g (f s₀) = s₀›⟩⟩
  Hence g (f h) = h ∧
      (∀ i : Fin 3, g (f (Ideal.Quotient.mk I₀ (X i.succ))) =
        Ideal.Quotient.mk I₀ (X i.succ))
    := ⟨‹g (f h) = h›, forall_successor.mpr ‹g (f x₀) = x₀ ∧ (∀ i : Fin 2, g (f (Ideal.Quotient.mk I₀ (X i.succ.succ))) = Ideal.Quotient.mk I₀ (X i.succ.succ))›⟩
  Note that ∀ i : Fin 4, g (f (Ideal.Quotient.mk I₀ (X i))) = Ideal.Quotient.mk I₀ (X i)
    := forall_successor.mpr this
  Note that f (g X') = X' ∧
      (∀ i : Fin 2, f (g (Ideal.Quotient.mk I₁ (X i.succ))) =
        Ideal.Quotient.mk I₁ (X i.succ))
    := ⟨‹f (g X') = X'›, forall_two.mpr ⟨‹f (g Y') = Y'›, ‹f (g s') = s'›⟩⟩
  Note that ∀ i : Fin 3, f (g (Ideal.Quotient.mk I₁ (X i))) = Ideal.Quotient.mk I₁ (X i)
    := forall_successor.mpr this
  (3.5) Define e₁ to be the unique e₁ ∈ (B₀ ≃ₐ[ℂ] B₁) such that
      e₁.toAlgHom = f ∧ e₁.symm.toAlgHom = g
    := inverse_presentations_unique I₀ I₁ f g
      ‹∀ i : Fin 4, g (f (Ideal.Quotient.mk I₀ (X i))) = Ideal.Quotient.mk I₀ (X i)› this
  Define f₂₀ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ =
    aeval ![X 0, X 1, X 0 ^ 2 + X 1 ^ 3]
  Note that f₂₀ (X 0 ^ 2 + X 1 ^ 3 - X 2) = 0
    := by simp only [f₂₀, hom_sub, hom_add, hom_pow, evaluation_variable,
        vector_zero, vector_one, vector_two]; ring
  Define f₂ to be the unique f₂ ∈ (B₁ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) such that
      ∀ q, f₂ (Ideal.Quotient.mk I₁ q) = f₂₀ q
    := quotient_single_lift_unique _ f₂₀ this
  Note that ∀ q, f₂ (Ideal.Quotient.mk I₁ q) = f₂₀ q, and call this elimination
    := ‹∀ q, f₂ (Ideal.Quotient.mk I₁ q) = f₂₀ q›
  Define g₂ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] B₁ = aeval ![X', Y']
  By elimination, g₂ (f₂ X') = X' ∧ g₂ (f₂ Y') = Y'
    := by simp only [X', Y', elimination, f₂₀, g₂, evaluation_variable,
        vector_zero, vector_one, and_self]
  By graph and elimination, g₂ (f₂ s') = s'
    := by simp only [s', elimination, f₂₀, g₂, hom_add, hom_pow, evaluation_variable,
        vector_zero, vector_one, vector_two]; linear_combination graph
  By elimination, f₂ (g₂ (X 0)) = X 0 ∧ f₂ (g₂ (X 1)) = X 1
    := by simp only [g₂, evaluation_variable, vector_zero, vector_one, X', Y', elimination,
        f₂₀, and_self]
  Note that ∀ i : Fin 2, f₂ (g₂ (X i)) = X i
    := forall_two.mpr this
  Note that g₂ (f₂ X') = X' ∧
      (∀ i : Fin 2, g₂ (f₂ (Ideal.Quotient.mk I₁ (X i.succ))) =
        Ideal.Quotient.mk I₁ (X i.succ))
    := ⟨‹g₂ (f₂ X') = X' ∧ g₂ (f₂ Y') = Y'›.1,
      forall_two.mpr ⟨‹g₂ (f₂ X') = X' ∧ g₂ (f₂ Y') = Y'›.2, ‹g₂ (f₂ s') = s'›⟩⟩
  Note that ∀ i : Fin 3, g₂ (f₂ (Ideal.Quotient.mk I₁ (X i))) = Ideal.Quotient.mk I₁ (X i)
    := forall_successor.mpr this
  Define e₂ to be the unique e₂ ∈ (B₁ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) such that
      e₂.toAlgHom = f₂ ∧ e₂.symm.toAlgHom = g₂
    := inverse_presentation_free_unique I₁ f₂ g₂ this ‹∀ i : Fin 2, f₂ (g₂ (X i)) = X i›
  Define ε = e₁.trans e₂
  Remark: By 3.5, images and elimination,
      ε s₀ = X 0 ^ 2 + X 1 ^ 3 ∧ ε x₀ = X 0 - (X 0 ^ 2 + X 1 ^ 3) ^ 3 ∧
      ε y₀ = X 1 + (X 0 ^ 2 + X 1 ^ 3) ^ 2 ∧
      ε h = 1 + p (ε x₀) (ε y₀) (ε s₀)
    := by simp only [ε, equiv_trans_apply,
        equiv_apply_of_hom_eq e₁ f «3.5».1,
        equiv_apply_of_hom_eq e₂ f₂ ‹e₂.toAlgHom = f₂ ∧ e₂.symm.toAlgHom = g₂›.1,
        images.1, images.2.2.2, images.2.1, images.2.2.1, p, hom_add, hom_sub, hom_pow,
        hom_mul, hom_neg, hom_ofNat, hom_one,
        X', Y', s', elimination, f₂₀, evaluation_variable, vector_zero, vector_one,
        vector_two, and_self]
  We have Nonempty (B₀ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ), as desired
    := ⟨ε⟩

Lemma base_unit
  Ideal.span ({b 0, b 2} : Set B₀) = ⊤
Proof
  Define h : B₀ = b 0
  Define x₀ : B₀ = b 1
  Define y₀ : B₀ = b 2
  Define s₀ : B₀ = b 3
  Note that h - 1 - p x₀ y₀ s₀ = 0 ∧ x₀ ^ 2 + y₀ ^ 3 - s₀ ⋅ h = 0, and call this relations
    := quotient_pair_zero _ _
  Define π = Ideal.Quotient.mk (Ideal.span {h, y₀})
  Note that π h = 0 ∧ π y₀ = 0, and call this zero
    := quotient_pair_zero h y₀
  By relations, π (h - 1 - p x₀ y₀ s₀) = 0
    := by rw [relations.1, hom_zero]
  By zero, 1 = 2 ⋅ π s₀ ^ 2 ⋅ π x₀
    := by
      linear_combination (norm := (
        simp only [p, hom_sub, hom_add, hom_mul, hom_pow, hom_neg, hom_ofNat, hom_one, zero.1, zero.2]
        ring)) -this
  By relations, π (x₀ ^ 2 + y₀ ^ 3 - s₀ ⋅ h) = 0
    := by rw [relations.2, hom_zero]
  By zero, π x₀ ^ 2 = 0
    := by
      linear_combination (norm := (
        simp only [hom_sub, hom_add, hom_mul, hom_pow, zero.1, zero.2]
        ring)) this
  Note that π x₀ ^ 2 = 0 ∧ 1 = 2 ⋅ π s₀ ^ 2 ⋅ π x₀
    := ⟨this, ‹1 = 2 ⋅ π s₀ ^ 2 ⋅ π x₀›⟩
  Because π x₀ ^ 2 = 0 ∧ 1 = 2 ⋅ π s₀ ^ 2 ⋅ π x₀, (1 : B₀ ⧸ Ideal.span {h, y₀})
      = (2 ⋅ π s₀ ^ 2 ⋅ π x₀) ^ 2
        := by
          linear_combination (1 + 2 ⋅ π s₀ ^ 2 ⋅ π x₀) ⋅ ‹π x₀ ^ 2 = 0 ∧ 1 = 2 ⋅ π s₀ ^ 2 ⋅ π x₀›.2
      = 4 ⋅ π s₀ ^ 4 ⋅ π x₀ ^ 2
        := by ring
      = 0
        := by rw [‹π x₀ ^ 2 = 0 ∧ 1 = 2 ⋅ π s₀ ^ 2 ⋅ π x₀›.1]; ring
  Hence Subsingleton (B₀ ⧸ Ideal.span {h, y₀})
    := trivial_of_one_eq_zero this.symm
  Thus Ideal.span ({h, y₀} : Set B₀) = ⊤, as desired
    := quotient_trivial_iff.mp this

Lemma fibre_elimination
  Nonempty (C₀ ≃ₐ[ℂ] (R ⧸ Ideal.span {F}))
Proof
  Define h : B₀ = b 0
  Define x₀ : B₀ = b 1
  Define y₀ : B₀ = b 2
  Define s₀ : B₀ = b 3
  Note that h - 1 - p x₀ y₀ s₀ = 0 ∧ x₀ ^ 2 + y₀ ^ 3 - s₀ ⋅ h = 0, and call this relations
    := quotient_pair_zero _ _
  Define c : B₀ →ₐ[ℂ] C₀ = tower_scalars
  Define u : C₀ = Ideal.Quotient.mk (I(h, x₀, y₀, s₀)) (X 0)
  Define v : C₀ = Ideal.Quotient.mk (I(h, x₀, y₀, s₀)) (X 1)
  Define w : C₀ = Ideal.Quotient.mk (I(h, x₀, y₀, s₀)) (X 2)
  Note that u ^ 3 + c h ⋅ v - c x₀ = 0 ∧ -u ^ 2 + c h ⋅ w - c y₀ = 0 ∧
      S (c h) u v w - c s₀ = 0, and call this liftingRelations
    := quotient_triple_zero _ _ _
  Define θ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] R =
    aeval ![X 0, x, y, s]
  By 3.1, θ (X 1 ^ 2 + X 2 ^ 3 - X 3 ⋅ X 0) = 0
    := by
      simp only [θ, hom_sub, hom_add, hom_pow, hom_mul, evaluation_variable,
        vector_zero, vector_one, vector_at_two, vector_three, vector_head, vector_tail]
      linear_combination cusp
  Also θ (X 0 - 1 - p (X 1) (X 2) (X 3)) = F
    := by simp only [θ, p, F, hom_sub, hom_add, hom_pow, hom_mul, hom_neg, hom_ofNat,
        hom_one, evaluation_variable, vector_zero, vector_one, vector_at_two, vector_three,
        vector_head, vector_tail]; ring
  Define π : R →ₐ[ℂ] (R ⧸ Ideal.span {F}) = Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  Note that π F = 0
    := quotient_generator_zero F
  Define β to be the unique β ∈ (B₀ →ₐ[ℂ] (R ⧸ Ideal.span {F})) such that
      ∀ q, β (Ideal.Quotient.mk I₀ q) = π (θ q)
    := quotient_pair_lift_unique _ _ (π.comp θ)
      (by rw [algebra_comp_apply, ‹θ (X 0 - 1 - p (X 1) (X 2) (X 3)) = F›, ‹π F = 0›])
      (by rw [algebra_comp_apply, ‹θ (X 1 ^ 2 + X 2 ^ 3 - X 3 ⋅ X 0) = 0›, hom_zero])
  Note that ∀ q, β (Ideal.Quotient.mk I₀ q) = π (θ q), and call this baseDescent
    := ‹∀ q, β (Ideal.Quotient.mk I₀ q) = π (θ q)›
  Define f₀ : MvPolynomial (Fin 3) B₀ →ₐ[ℂ] (R ⧸ Ideal.span {F}) =
    aevalTower β ![π (X 1), π (X 2), π (X 3)]
  By baseDescent, f₀ (X 0 ^ 3 + C h ⋅ X 1 - C x₀) = 0 ∧
      f₀ (-X 0 ^ 2 + C h ⋅ X 2 - C y₀) = 0 ∧
      f₀ (S (C h) (X 0) (X 1) (X 2) - C s₀) = 0
    := by
      simp only [f₀, S, hom_sub, hom_add, hom_mul, hom_pow, hom_neg, hom_ofNat,
        tower_variable, tower_coefficient, h, x₀, y₀, s₀, b, baseDescent, θ,
        evaluation_variable, vector_zero, vector_one, vector_at_two, vector_three,
        vector_head, vector_tail, x, y, s, difference_self, and_self]
  Note that ∃! f : C₀ →ₐ[ℂ] (R ⧸ Ideal.span {F}),
      ∀ q, f (Ideal.Quotient.mk (I(h, x₀, y₀, s₀)) q) = f₀ q
    := quotient_triple_lift_unique
          (X 0 ^ 3 + C h ⋅ X 1 - C x₀) (-X 0 ^ 2 + C h ⋅ X 2 - C y₀)
          (S (C h) (X 0) (X 1) (X 2) - C s₀) f₀
          ‹f₀ (X 0 ^ 3 + C h ⋅ X 1 - C x₀) = 0 ∧
            f₀ (-X 0 ^ 2 + C h ⋅ X 2 - C y₀) = 0 ∧
            f₀ (S (C h) (X 0) (X 1) (X 2) - C s₀) = 0›.1
          ‹f₀ (X 0 ^ 3 + C h ⋅ X 1 - C x₀) = 0 ∧
            f₀ (-X 0 ^ 2 + C h ⋅ X 2 - C y₀) = 0 ∧
            f₀ (S (C h) (X 0) (X 1) (X 2) - C s₀) = 0›.2.1
          ‹f₀ (X 0 ^ 3 + C h ⋅ X 1 - C x₀) = 0 ∧
            f₀ (-X 0 ^ 2 + C h ⋅ X 2 - C y₀) = 0 ∧
            f₀ (S (C h) (X 0) (X 1) (X 2) - C s₀) = 0›.2.2
  Define f to be the unique f ∈ (C₀ →ₐ[ℂ] (R ⧸ Ideal.span {F})) such that
      ∀ q, f (Ideal.Quotient.mk (I(h, x₀, y₀, s₀)) q) = f₀ q
    := ‹∃! f : C₀ →ₐ[ℂ] (R ⧸ Ideal.span {F}),
        ∀ q, f (Ideal.Quotient.mk (I(h, x₀, y₀, s₀)) q) = f₀ q›
  Note that ∀ q, f (Ideal.Quotient.mk (I(h, x₀, y₀, s₀)) q) = f₀ q, and call this descent
    := ‹∀ q, f (Ideal.Quotient.mk (I(h, x₀, y₀, s₀)) q) = f₀ q›
  Define g₀ : R →ₐ[ℂ] C₀ = aeval ![c h, u, v, w]
  By liftingRelations, g₀ x = c x₀
    := by
      simp only [g₀, x, hom_add, hom_mul, hom_pow, evaluation_variable,
        vector_zero, vector_one, vector_at_two, vector_head, vector_tail]
      linear_combination liftingRelations.1
  By liftingRelations, g₀ y = c y₀
    := by
      simp only [g₀, y, hom_add, hom_mul, hom_pow, hom_neg, evaluation_variable,
        vector_zero, vector_one, vector_three, vector_head, vector_tail]
      linear_combination liftingRelations.2.1
  By liftingRelations, g₀ s = c s₀
    := by
      simp only [g₀, s, S, hom_sub, hom_add, hom_mul, hom_pow, hom_ofNat,
        evaluation_variable, vector_zero, vector_one, vector_at_two, vector_three,
        vector_head, vector_tail]
      linear_combination (norm := (
        simp only [S]
        ring)) liftingRelations.2.2
  Note that g₀ x = c x₀ ∧ g₀ y = c y₀ ∧ g₀ s = c s₀,
      and call this eliminationImages
    := ⟨‹g₀ x = c x₀›, ‹g₀ y = c y₀›, this⟩
  By relations and eliminationImages, g₀ F = 0
    := by
      simp only [F, p, hom_sub, hom_add, hom_mul, hom_pow, hom_neg, hom_ofNat,
        hom_one, eliminationImages.1, eliminationImages.2.1, eliminationImages.2.2,
        g₀, evaluation_variable, vector_zero]
      linear_combination (norm := (
        simp only [p, hom_sub, hom_add, hom_mul, hom_pow, hom_neg, hom_ofNat, hom_one, hom_zero]
        ring)) congrArg c relations.1
  Define g to be the unique g ∈ ((R ⧸ Ideal.span {F}) →ₐ[ℂ] C₀) such that
      ∀ q, g (π q) = g₀ q
    := quotient_single_lift_unique F g₀ this
  Note that ∀ q, g (π q) = g₀ q, and call this inverseDescent
    := ‹∀ q, g (π q) = g₀ q›
  We claim that ∀ a, f (c a) = β a
    Let a ∈ B₀
    By descent, f (c a) = β a, as desired
      := by simpa only [h, x₀, y₀, s₀, c, tower_scalars_quotient, f₀, tower_coefficient]
          using (descent (C a))
  Note that ∀ a, f (c a) = β a, and call this coefficients
    := this
  Note that g₀ (X 0) = c h ∧ g₀ (X 1) = u ∧ g₀ (X 2) = v ∧ g₀ (X 3) = w,
      and call this ambientImages
    := by simp only [g₀, evaluation_variable, vector_zero, vector_one, vector_at_two,
        vector_three, vector_head, vector_tail, and_self]
  By coefficients, baseDescent, inverseDescent, ambientImages and eliminationImages,
      g (f (c h)) = c h ∧ g (f (c x₀)) = c x₀ ∧ g (f (c y₀)) = c y₀ ∧ g (f (c s₀)) = c s₀
    := by simp only [coefficients, h, x₀, y₀, s₀, b, baseDescent, θ, evaluation_variable,
        vector_zero, vector_one, vector_at_two, vector_three, vector_head, vector_tail,
        inverseDescent, ambientImages.1, eliminationImages.1, eliminationImages.2.1, eliminationImages.2.2,
        and_self]
  Note that g (f (c (b 1))) = c (b 1) ∧
      (∀ i : Fin 2, g (f (c (b i.succ.succ))) = c (b i.succ.succ))
    := ⟨this.2.1, forall_two.mpr ⟨this.2.2.1, this.2.2.2⟩⟩
  Hence g (f (c (b 0))) = c (b 0) ∧
      (∀ i : Fin 3, g (f (c (b i.succ))) = c (b i.succ))
    := ⟨‹g (f (c h)) = c h ∧ g (f (c x₀)) = c x₀ ∧ g (f (c y₀)) = c y₀ ∧ g (f (c s₀)) = c s₀›.1,
      forall_successor.mpr ‹g (f (c (b 1))) = c (b 1) ∧ (∀ i : Fin 2, g (f (c (b i.succ.succ))) = c (b i.succ.succ))›⟩
  Then ∀ i, g (f (c (b i))) = c (b i)
    := forall_successor.mpr this
  Then (g.comp f).comp c = c
    := quotient_mv_ext this
  Hence ∀ a, g (f (c a)) = c a
    := hom_pointwise this
  By descent and inverseDescent, g (f u) = u ∧ g (f v) = v ∧ g (f w) = w
    := by simp only [u, v, w, descent, f₀, tower_variable, vector_zero, vector_one,
        inverseDescent, g₀, evaluation_variable, vector_at_two, vector_three,
        vector_head, vector_tail, and_self]
  By descent, f u = π (X 1) ∧ f v = π (X 2) ∧ f w = π (X 3)
    := by simp only [u, v, w, descent, f₀, tower_variable, vector_zero, vector_one,
        vector_two, and_self]
  Because f u = π (X 1) ∧ f v = π (X 2) ∧ f w = π (X 3),
      f (g (π (X 0))) = π (X 0) ∧ f (g (π (X 1))) = π (X 1) ∧
      f (g (π (X 2))) = π (X 2) ∧ f (g (π (X 3))) = π (X 3) using inverseDescent, coefficients, baseDescent and ambientImages
    := by simp only [inverseDescent, ambientImages.1, ambientImages.2.1,
        ambientImages.2.2.1, ambientImages.2.2.2, coefficients, ‹f u = π (X 1) ∧ f v = π (X 2) ∧ f w = π (X 3)›.1,
        ‹f u = π (X 1) ∧ f v = π (X 2) ∧ f w = π (X 3)›.2.1, ‹f u = π (X 1) ∧ f v = π (X 2) ∧ f w = π (X 3)›.2.2, h, b, baseDescent, θ,
        evaluation_variable, vector_zero, and_self]
  Note that f (g (π (X 1))) = π (X 1) ∧
      (∀ i : Fin 2, f (g (π (X i.succ.succ))) = π (X i.succ.succ))
    := ⟨this.2.1, forall_two.mpr ⟨this.2.2.1, this.2.2.2⟩⟩
  Hence f (g (π (X 0))) = π (X 0) ∧
      (∀ i : Fin 3, f (g (π (X i.succ))) = π (X i.succ))
    := ⟨‹f (g (π (X 0))) = π (X 0) ∧ f (g (π (X 1))) = π (X 1) ∧
      f (g (π (X 2))) = π (X 2) ∧ f (g (π (X 3))) = π (X 3)›.1,
      forall_successor.mpr ‹f (g (π (X 1))) = π (X 1) ∧ (∀ i : Fin 2, f (g (π (X i.succ.succ))) = π (X i.succ.succ))›⟩
  Then ∀ i, f (g (π (X i))) = π (X i)
    := forall_successor.mpr this
  Note that g (f u) = u ∧
      (∀ i : Fin 2, g (f (Ideal.Quotient.mk (I(h, x₀, y₀, s₀)) (X i.succ))) =
        Ideal.Quotient.mk (I(h, x₀, y₀, s₀)) (X i.succ))
    := ⟨‹g (f u) = u ∧ g (f v) = v ∧ g (f w) = w›.1,
      forall_two.mpr ⟨‹g (f u) = u ∧ g (f v) = v ∧ g (f w) = w›.2.1,
        ‹g (f u) = u ∧ g (f v) = v ∧ g (f w) = w›.2.2⟩⟩
  Note that ∀ i, g (f (Ideal.Quotient.mk (I(h, x₀, y₀, s₀)) (X i))) =
      Ideal.Quotient.mk (I(h, x₀, y₀, s₀)) (X i)
    := forall_successor.mpr this
  Define e to be the unique e ∈ (C₀ ≃ₐ[ℂ] (R ⧸ Ideal.span {F})) such that
      e.toAlgHom = f ∧ e.symm.toAlgHom = g
    := inverse_tower_presentations_unique (I(h, x₀, y₀, s₀)) _ f g
      ‹∀ a, g (f (c a)) = c a› this ‹∀ i, f (g (π (X i))) = π (X i)›
  We have Nonempty (C₀ ≃ₐ[ℂ] (R ⧸ Ideal.span {F})), as desired
    := ⟨e⟩

Theorem 1.1 main
  Nonempty ((R ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) ∧
    (∀ i, eval ![2, 0, -1 / 2, 1 / 2] (pderiv i F) = 0) ∧ ¬ (F is a coordinate)
Proof
  Note that b 0 - 1 - p (b 1) (b 2) (b 3) = 0 ∧
      b 1 ^ 2 + b 2 ^ 3 - b 3 ⋅ b 0 = 0
    := quotient_pair_zero _ _
  Then b 1 ^ 2 + b 2 ^ 3 = b 0 ⋅ b 3
    := by
      linear_combination this.2
  By 2.1 and base_unit, Nonempty (C₀ ≃ₐ[B₀] Polynomial B₀)
    := lift (h := b 0) (x := b 1) (y := b 2) (s := b 3) this base_unit
  Hence Nonempty (C₀ ≃ₐ[ℂ] Polynomial B₀)
    := nonempty_map (AlgEquiv.restrictScalars ℂ) this
  By base_plane, Nonempty (Polynomial B₀ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 2) ℂ))
    := nonempty_map extend_polynomial base_plane
  By fibre_elimination, Nonempty ((R ⧸ Ideal.span {F}) ≃ₐ[ℂ] C₀)
    := nonempty_map AlgEquiv.symm fibre_elimination
  We have Nonempty (Polynomial (MvPolynomial (Fin 2) ℂ) ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ)
    := ⟨(splitLast ℂ 2).symm⟩
  Then Nonempty (Polynomial B₀ ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ)
    := equivalences_trans (K := ℂ) (P := Polynomial B₀)
      (Q := Polynomial (MvPolynomial (Fin 2) ℂ)) (T := MvPolynomial (Fin 3) ℂ)
      ‹Nonempty (Polynomial B₀ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 2) ℂ))› this
  Then Nonempty (C₀ ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ)
    := equivalences_trans (K := ℂ) (P := C₀) (Q := Polynomial B₀)
      (T := MvPolynomial (Fin 3) ℂ) ‹Nonempty (C₀ ≃ₐ[ℂ] Polynomial B₀)› this
  (3.7) We have Nonempty ((R ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ)
    := equivalences_trans (K := ℂ) (P := R ⧸ Ideal.span {F}) (Q := C₀)
      (T := MvPolynomial (Fin 3) ℂ) ‹Nonempty ((R ⧸ Ideal.span {F}) ≃ₐ[ℂ] C₀)› this
  Define X : R = x + s ^ 3
  Define Y : R = y - s ^ 2
  (3.8) By 3.1 and 3.3, X ^ 2 + Y ^ 3 = s ⋅ (1 + F)
    := by
      simp only [X, Y]
      rw [shift, cusp]
      simp only [F]
      ring
  Define P : Fin 4 → ℂ = ![2, 0, -1 / 2, 1 / 2]
  Note that eval P x = -1 ∧ eval P y = 1 ∧ eval P s = 1 ∧ eval P (p x y s) = 2 ∧
      eval P X = 0 ∧ eval P Y = 0 ∧ eval P F = -1
    := by norm_num [P, X, Y, x, y, s, S, p, F, vector_zero, vector_one,
        vector_at_two, vector_three, vector_head, vector_tail,
        hom_add, hom_sub, hom_mul, hom_pow, hom_neg, hom_ofNat, hom_one,
        Arta.Almanac.Polynomial.evaluation_variable]
  We claim that ∀ i, 2 ⋅ X ⋅ pderiv i X + 3 ⋅ Y ^ 2 ⋅ pderiv i Y =
      (1 + F) ⋅ pderiv i s + s ⋅ pderiv i F
    Let i ∈ Fin 4
    By 3.8, pderiv i (X ^ 2 + Y ^ 3) = pderiv i (s ⋅ (1 + F))
      := congrArg (pderiv i) «3.8»
    Then 2 ⋅ X ⋅ pderiv i X + 3 ⋅ Y ^ 2 ⋅ pderiv i Y =
        (1 + F) ⋅ pderiv i s + s ⋅ pderiv i F, as desired
      := by
        linear_combination (norm := (
          simp only [Arta.Almanac.Polynomial.derivative_add, Arta.Almanac.Polynomial.derivative_mul, Arta.Almanac.Polynomial.derivative_pow, Arta.Almanac.Polynomial.derivative_one]
          ring)) this
  We claim that ∀ i, eval P (pderiv i F) = 0
    Let i ∈ Fin 4
    Because ∀ i, 2 ⋅ X ⋅ pderiv i X + 3 ⋅ Y ^ 2 ⋅ pderiv i Y = (1 + F) ⋅ pderiv i s + s ⋅ pderiv i F, eval P (2 ⋅ X ⋅ pderiv i X + 3 ⋅ Y ^ 2 ⋅ pderiv i Y) =
        eval P ((1 + F) ⋅ pderiv i s + s ⋅ pderiv i F)
      := by rw [‹∀ i, 2 ⋅ X ⋅ pderiv i X + 3 ⋅ Y ^ 2 ⋅ pderiv i Y = (1 + F) ⋅ pderiv i s + s ⋅ pderiv i F› i]
    Because eval P X = 0, 0 = eval P (pderiv i F), as desired
      := by
        linear_combination (norm := (
          simp only [hom_add, hom_mul, hom_pow, hom_one, hom_ofNat,
            ‹eval P X = 0›, ‹eval P x = -1 ∧ eval P y = 1 ∧ eval P s = 1 ∧ eval P (p x y s) = 2 ∧ eval P X = 0 ∧ eval P Y = 0 ∧ eval P F = -1›.2.2.2.2.2.1, ‹eval P x = -1 ∧ eval P y = 1 ∧ eval P s = 1 ∧ eval P (p x y s) = 2 ∧ eval P X = 0 ∧ eval P Y = 0 ∧ eval P F = -1›.2.2.2.2.2.2, ‹eval P x = -1 ∧ eval P y = 1 ∧ eval P s = 1 ∧ eval P (p x y s) = 2 ∧ eval P X = 0 ∧ eval P Y = 0 ∧ eval P F = -1›.2.2.1]
          ring)) this
  Note that ∀ i, eval P (pderiv i F) = 0, and call this criticalPoint
    := this
  We claim that ¬ (F is a coordinate)
    Suppose for a contradiction that F is a coordinate
    Choose e ∈ (R ≃ₐ[ℂ] R) such that ∃ i : Fin 4, i.val = 0 ∧ e (MvPolynomial.X i) = F
      := this
    Choose i ∈ Fin 4 such that i.val = 0 ∧ e (MvPolynomial.X i) = F
      := ‹∃ i : Fin 4, i.val = 0 ∧ e (MvPolynomial.X i) = F›
    Because i.val = 0 ∧ e (MvPolynomial.X i) = F, ∀ j, jacobian e P i j = 0 using criticalPoint
      := by simpa only [Arta.Almanac.Polynomial.jacobian, ‹i.val = 0 ∧ e (MvPolynomial.X i) = F›.2] using criticalPoint
    Then (jacobian e P).det = 0
      := Arta.Almanac.Matrix.determinant_zero_row i this
    But IsUnit (jacobian e P)
      := Arta.Almanac.Polynomial.jacobian_isUnit e P
    Then IsUnit (0 : ℂ), which contradicts zero_not_unit
      := by
        rw [Arta.Almanac.Matrix.matrix_unit_det] at this
        rw [‹(jacobian e P).det = 0›] at this
        exact this
  By 3.7 and criticalPoint, Nonempty ((R ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) ∧
      (∀ i, eval P (pderiv i F) = 0) ∧ ¬ (F is a coordinate), as desired
    := ⟨«3.7», criticalPoint, this⟩

end Proofs

end Residues

end Ambient

end Corpus.OpenAIMath.F049Book
