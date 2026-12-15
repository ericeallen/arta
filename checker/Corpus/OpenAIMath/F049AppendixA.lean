-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F049Theorem11
import ArtaReader.Almanac.RingIdentities
import ArtaReader.Almanac.LeanLibrary.Fin
import ArtaReader.Almanac.LeanLibrary.Nat

open MvPolynomial Arta.Almanac.Ring.Coefficients Arta.Almanac.Algebra

set_option maxHeartbeats 3000000

namespace Corpus.OpenAIMath.F049Book

arta_book

Definition bezout_coefficients (A.1)
  Let A be a commutative ring.
  Let x, s ∈ A.
  Define α(x, s) = 1 + 2 ⋅ s ^ 2 ⋅ x + 4 ⋅ s ^ 5.

Definition beta
  Let A be a commutative ring.
  Let x, y, s ∈ A.
  Define β(x, y, s) = (3 ⋅ s ^ 3 - 3 ⋅ s ⋅ y) ⋅ (1 + 2 ⋅ s ^ 2 ⋅ x) - 4 ⋅ s ^ 4 ⋅ y ^ 2.

Lemma certificate (A.2)
  Let A be a commutative ring.
  Let h, x, y, s ∈ A.
  Then α(x, s) ⋅ h + β(x, y, s) ⋅ y - 1 =
    (1 + 2 ⋅ s ^ 2 ⋅ x) ⋅ (h - 1 - p x y s) - 4 ⋅ s ^ 4 ⋅ (x ^ 2 + y ^ 3 - s ⋅ h).
Proof
  By the definition of p, α(x, s) ⋅ h + β(x, y, s) ⋅ y - 1 =
      (1 + 2 ⋅ s ^ 2 ⋅ x) ⋅ (h - 1 - p x y s) - 4 ⋅ s ^ 4 ⋅ (x ^ 2 + y ^ 3 - s ⋅ h),
      as desired
    := by
      simp only [bezout_coefficients, beta, p]; ring

Lemma appendix_bezout
  Let A be a commutative ring.
  Let h, x, y, s ∈ A.
  Suppose h - 1 - p x y s = 0 and x ^ 2 + y ^ 3 - s ⋅ h = 0.
  Then α(x, s) ⋅ h + β(x, y, s) ⋅ y = 1.
Proof
  By certificate, α(x, s) ⋅ h + β(x, y, s) ⋅ y = 1, as desired
    := by
      linear_combination certificate h x y s +
        (1 + 2 ⋅ s ^ 2 ⋅ x) ⋅ ‹h - 1 - p x y s = 0› -
        4 ⋅ s ^ 4 ⋅ ‹x ^ 2 + y ^ 3 - s ⋅ h = 0›

Definition inverse_u
  Let A be a commutative ring.
  Let h, x, β, T ∈ A.
  Define U(h, x, β, T) = h ⋅ T - β ⋅ x.

Definition inverse_g
  Let A be a commutative ring.
  Let x, y, α, T ∈ A.
  Define G(x, y, α, T) = y ⋅ T + α ⋅ x.

Definition inverse_w
  Let A be a commutative ring.
  Let h, y, s, α, β, u, g ∈ A.
  Define W(h, y, s, α, β, u, g) =
    α ⋅ (1 + β ⋅ y) ⋅ (y + u ^ 2) + β ^ 2 ⋅ (s - h ⋅ g ^ 2 + 2 ⋅ u ⋅ y ⋅ g).

Lemma inverse_relations
  Let A be a commutative ring.
  Let h, x, y, s, α, β, T ∈ A.
  Suppose x ^ 2 + y ^ 3 = h ⋅ s and α ⋅ h + β ⋅ y = 1.
  Then let u := U(h, x, β, T)
       let g := G(x, y, α, T)
       let w := W(h, y, s, α, β, u, g)
       u ^ 3 + h ⋅ (g - u ⋅ w) = x ∧ -u ^ 2 + h ⋅ w = y ∧
         S h u (g - u ⋅ w) w = s.
Proof
  Define u = U(h, x, β, T)
  Define g = G(x, y, α, T)
  Define r = α ⋅ (1 + β ⋅ y)
  Define q = β ^ 2
  Define a = y + u ^ 2
  Define b = s - h ⋅ g ^ 2 + 2 ⋅ u ⋅ y ⋅ g
  Define w = W(h, y, s, α, β, u, g)
  Note that h ⋅ g - y ⋅ u = x, and call this linear
    := by
      linear_combination (norm := (simp only [u, g, inverse_u, inverse_g]; ring))
        x ⋅ ‹α ⋅ h + β ⋅ y = 1›
  Note that r ⋅ h + q ⋅ y ^ 2 = 1, and call this unit
    := by
      linear_combination (norm := (simp only [r, q]; ring))
        (1 + β ⋅ y) ⋅ ‹α ⋅ h + β ⋅ y = 1›
  By linear, y ^ 2 ⋅ a = h ⋅ b, and call this compatible
    := by
      linear_combination (norm := (simp only [a, b]; ring))
        (h ⋅ g - y ⋅ u + x) ⋅ linear + ‹x ^ 2 + y ^ 3 = h ⋅ s›
  By unit and compatible, h ⋅ w = a, and call this hFactorization
    := by
      linear_combination (norm := (simp only [w, inverse_w]; ring)) a ⋅ unit - q ⋅ compatible
  By unit and compatible, y ^ 2 ⋅ w = b
    := by
      linear_combination (norm := (simp only [w, inverse_w]; ring)) b ⋅ unit + r ⋅ compatible
  By linear and hFactorization, u ^ 3 + h ⋅ (g - u ⋅ w) = x
    := by
      linear_combination (norm := (simp only [a]; ring)) linear - u ⋅ hFactorization
  By hFactorization, -u ^ 2 + h ⋅ w = y
    := by
      linear_combination (norm := (simp only [a]; ring)) hFactorization
  Note that S h u (g - u ⋅ w) w =
      h ⋅ g ^ 2 - 2 ⋅ u ⋅ (h ⋅ w - u ^ 2) ⋅ g + (h ⋅ w - u ^ 2) ^ 2 ⋅ w
    := by
      simp only [S]; ring
  Because y ^ 2 ⋅ w = b, S h u (g - u ⋅ w) w = s using hFactorization
    := by
      rw [this, hFactorization]; simp only [a, b] at *; linear_combination ‹y ^ 2 ⋅ w = b›
  Thus u ^ 3 + h ⋅ (g - u ⋅ w) = x ∧ -u ^ 2 + h ⋅ w = y ∧
      S h u (g - u ⋅ w) w = s, as desired
    := ⟨‹u ^ 3 + h ⋅ (g - u ⋅ w) = x›, ‹-u ^ 2 + h ⋅ w = y›, this⟩

Lemma inverse_parameter
  Let A be a commutative ring.
  Let h, x, y, α, β, T ∈ A.
  Suppose α ⋅ h + β ⋅ y = 1.
  Then α ⋅ U(h, x, β, T) + β ⋅ G(x, y, α, T) = T.
Proof
  Because α ⋅ h + β ⋅ y = 1, α ⋅ U(h, x, β, T) + β ⋅ G(x, y, α, T) = T, as desired
    := by
      linear_combination (norm := (simp only [inverse_u, inverse_g]; ring))
        T ⋅ ‹α ⋅ h + β ⋅ y = 1›

Lemma original_reconstruction
  Let A be a commutative ring.
  Let h, x, y, s, α, β, u, v, w ∈ A.
  Suppose α ⋅ h + β ⋅ y = 1, u ^ 3 + h ⋅ v = x,
    -u ^ 2 + h ⋅ w = y and S h u v w = s.
  Then let T := α ⋅ u + β ⋅ (v + u ⋅ w)
       U(h, x, β, T) = u ∧ G(x, y, α, T) = v + u ⋅ w ∧
         W(h, y, s, α, β, u, v + u ⋅ w) = w.
Proof
  Define T = α ⋅ u + β ⋅ (v + u ⋅ w)
  Define g = v + u ⋅ w
  Note that h ⋅ g - y ⋅ u = x, and call this linear
    := by
      linear_combination (norm := (simp only [g]; ring))
        ‹u ^ 3 + h ⋅ v = x› + u ⋅ ‹-u ^ 2 + h ⋅ w = y›
  By linear, U(h, x, β, T) = u
    := by
      linear_combination (norm := (simp only [inverse_u, T, g]; ring))
        u ⋅ ‹α ⋅ h + β ⋅ y = 1› + β ⋅ linear
  By linear, G(x, y, α, T) = g
    := by
      linear_combination (norm := (simp only [inverse_g, T, g]; ring))
        g ⋅ ‹α ⋅ h + β ⋅ y = 1› - α ⋅ linear
  Note that h ⋅ w = y + u ^ 2, and call this hFactorization
    := by
      linear_combination ‹-u ^ 2 + h ⋅ w = y›
  Note that S h u v w = h ⋅ g ^ 2 - 2 ⋅ u ⋅ (h ⋅ w - u ^ 2) ⋅ g +
      (h ⋅ w - u ^ 2) ^ 2 ⋅ w
    := by
      simp only [S, g]; ring
  By hFactorization, S h u v w = h ⋅ g ^ 2 - 2 ⋅ u ⋅ y ⋅ g + y ^ 2 ⋅ w
    := by simpa only [hFactorization, add_then_subtract] using this
  Then y ^ 2 ⋅ w = s - h ⋅ g ^ 2 + 2 ⋅ u ⋅ y ⋅ g
    := by linear_combination ‹S h u v w = s› - this
  Note that α ⋅ (1 + β ⋅ y) ⋅ h + β ^ 2 ⋅ y ^ 2 = 1
    := by
      linear_combination (1 + β ⋅ y) ⋅ ‹α ⋅ h + β ⋅ y = 1›
  Because α ⋅ (1 + β ⋅ y) ⋅ h + β ^ 2 ⋅ y ^ 2 = 1, W(h, y, s, α, β, u, g) = w using hFactorization
    := by
      linear_combination (norm := (simp only [inverse_w]; ring))
        w ⋅ ‹α ⋅ (1 + β ⋅ y) ⋅ h + β ^ 2 ⋅ y ^ 2 = 1› - α ⋅ (1 + β ⋅ y) ⋅ hFactorization - β ^ 2 ⋅ ‹y ^ 2 ⋅ w = s - h ⋅ g ^ 2 + 2 ⋅ u ⋅ y ⋅ g›
  Thus U(h, x, β, T) = u ∧ G(x, y, α, T) = g ∧ W(h, y, s, α, β, u, g) = w,
      as desired
    := ⟨‹U(h, x, β, T) = u›, ‹G(x, y, α, T) = g›, this⟩

Definition coordinate_polynomials (A.3)
  Define Φ =
    (![x + s ^ 3, y - s ^ 2, α(x, s) ⋅ X 1 + β(x, y, s) ⋅ (X 2 + X 1 ⋅ X 3)] : Fin 3 → R).

Definition reconstructed_s
  Define s' = (X 0 ^ 2 + X 1 ^ 3 : MvPolynomial (Fin 3) ℂ).

Definition reconstructed_x
  Define x' = X 0 - s' ^ 3.

Definition reconstructed_y
  Define y' = X 1 + s' ^ 2.

Definition reconstructed_h
  Define h' = 1 + p x' y' s'.

Definition reconstructed_alpha
  Define α' = α(x', s').

Definition reconstructed_beta
  Define β' = β(x', y', s').

Definition reconstructed_u (A.4)
  Define u' = U(h', x', β', X 2).

Definition reconstructed_g
  Define g' = G(x', y', α', X 2).

Definition reconstructed_w
  Define w' = W(h', y', s', α', β', u', g').

Definition reconstructed_v
  Define v' = g' - u' ⋅ w'.

Definition inverse_polynomials
  Define Ψ = (![h', u', v', w'] : Fin 4 → MvPolynomial (Fin 3) ℂ).

Definition coordinate_map
  Let z : Fin 4 → ℂ.
  Define φ z = fun i ↦ eval z (Φ i).

Definition inverse_map
  Let Q : Fin 3 → ℂ.
  Define ψ Q = fun j ↦ eval Q (Ψ j).

Lemma substituted_coordinates
  aeval Ψ F = 0 ∧ ∀ i, aeval Ψ (Φ i) = X i.
Proof
  Note that h' - 1 - p x' y' s' = 0
    := by
      simp only [h']; ring
  By 3.3, x' ^ 2 + y' ^ 3 - s' ⋅ h' = 0, and call this shifted
    := by
      linear_combination (norm := (simp only [x', y', s', h']; ring))
        -(shift (A := MvPolynomial (Fin 3) ℂ) x' y' s')
  By appendix_bezout and shifted, α' ⋅ h' + β' ⋅ y' = 1, and call this bezout
    := appendix_bezout ‹h' - 1 - p x' y' s' = 0› shifted
  By shifted, x' ^ 2 + y' ^ 3 = h' ⋅ s'
    := by linear_combination shifted
  By inverse_relations and bezout, u' ^ 3 + h' ⋅ v' = x' ∧
      -u' ^ 2 + h' ⋅ w' = y' ∧ S h' u' v' w' = s'
    := inverse_relations (X 2) this bezout
  Because u' ^ 3 + h' ⋅ v' = x' ∧ -u' ^ 2 + h' ⋅ w' = y' ∧ S h' u' v' w' = s', aeval Ψ x = x' ∧ aeval Ψ y = y' ∧ aeval Ψ s = s',
      and call this images
    := by
      simpa only [x, y, s, S, Ψ, v', hom_add, hom_sub, hom_mul, hom_pow, hom_neg,
        hom_ofNat, evaluation_variable, vector_zero, vector_one, vector_at_two,
        vector_three, vector_head, vector_tail] using ‹u' ^ 3 + h' ⋅ v' = x' ∧ -u' ^ 2 + h' ⋅ w' = y' ∧ S h' u' v' w' = s'›
  By images, aeval Ψ F = 0
    := by
      simp only [F, p, hom_sub, hom_add, hom_mul, hom_pow, hom_neg, hom_ofNat,
          hom_one, images.1, images.2.1, images.2.2]
      simp only [Ψ, evaluation_variable, vector_zero, h', p]; ring
  By bezout and inverse_parameter, α' ⋅ u' + β' ⋅ g' = X 2
    := inverse_parameter x' (X 2) bezout
  By images, aeval Ψ (Φ 0) = X 0 ∧ aeval Ψ (Φ 1) = X 1
    := by
      simp only [Φ, vector_zero, vector_one, hom_add, hom_sub, hom_pow,
          images.1, images.2.1, images.2.2, x', y', subtract_then_add, add_then_subtract, and_self]
  Because α' ⋅ u' + β' ⋅ g' = X 2, aeval Ψ (Φ 2) = X 2 using images
    := by
      simp only [Φ, vector_at_two, vector_head, vector_tail, bezout_coefficients, beta,
          hom_add, hom_sub, hom_mul, hom_pow, hom_one, hom_ofNat, images.1,
          images.2.1, images.2.2]
      simp only [Ψ, evaluation_variable, vector_zero, vector_one,
          vector_at_two, vector_three, vector_head, vector_tail, v']
      linear_combination (norm := (simp only [α', β', bezout_coefficients, beta]; ring)) ‹α' ⋅ u' + β' ⋅ g' = X 2›
  Note that aeval Ψ (Φ 0) = X 0 ∧
      (∀ i : Fin 2, aeval Ψ (Φ i.succ) = X i.succ)
    := ⟨‹aeval Ψ (Φ 0) = X 0 ∧ aeval Ψ (Φ 1) = X 1›.1,
      forall_two.mpr ⟨‹aeval Ψ (Φ 0) = X 0 ∧ aeval Ψ (Φ 1) = X 1›.2, this⟩⟩
  Thus aeval Ψ F = 0 ∧ ∀ i, aeval Ψ (Φ i) = X i, as desired
    := ⟨‹aeval Ψ F = 0›, forall_successor.mpr this⟩

Lemma reconstructed_coordinates
  Let z : Fin 4 → ℂ.
  Suppose eval z F = 0.
  Then ∀ j, eval (φ z) (Ψ j) = z j.
Proof
  Define h = z 0
  Define u = z 1
  Define v = z 2
  Define w = z 3
  Define a = eval z x
  Define b = eval z y
  Define c = eval z s
  Define A = α(a, c)
  Define B = β(a, b, c)
  Define T = A ⋅ u + B ⋅ (v + u ⋅ w)
  Note that u ^ 3 + h ⋅ v = a ∧ -u ^ 2 + h ⋅ w = b ∧ S h u v w = c
    := by
      simp only [a, b, c, h, u, v, w, x, y, s, S, hom_add, hom_sub, hom_mul,
          hom_pow, hom_neg, hom_ofNat, Arta.Almanac.Polynomial.evaluation_variable, and_self]
  Note that h - 1 - p a b c = 0, and call this defining
    := by
      linear_combination (norm := (simp only [F, p, hom_sub, hom_add, hom_mul, hom_pow,
        hom_neg, hom_ofNat, hom_one, Arta.Almanac.Polynomial.evaluation_variable, h, a, b, c]; ring))
        ‹eval z F = 0›
  By 3.1, a ^ 2 + b ^ 3 - c ⋅ h = 0
    := by
      linear_combination (norm := (simp only [hom_add, hom_mul, hom_pow,
        Arta.Almanac.Polynomial.evaluation_variable, a, b, c, h]; ring)) congrArg (eval z) cusp
  By appendix_bezout and defining, A ⋅ h + B ⋅ b = 1
    := appendix_bezout defining this
  Because A ⋅ h + B ⋅ b = 1,
      U(h, a, B, T) = u ∧ G(a, b, A, T) = v + u ⋅ w ∧
        W(h, b, c, A, B, u, v + u ⋅ w) = w, and call this reconstruction using original_reconstruction
    := original_reconstruction ‹A ⋅ h + B ⋅ b = 1› ‹u ^ 3 + h ⋅ v = a ∧ -u ^ 2 + h ⋅ w = b ∧ S h u v w = c›.1 ‹u ^ 3 + h ⋅ v = a ∧ -u ^ 2 + h ⋅ w = b ∧ S h u v w = c›.2.1 ‹u ^ 3 + h ⋅ v = a ∧ -u ^ 2 + h ⋅ w = b ∧ S h u v w = c›.2.2
  Note that φ z 0 = a + c ^ 3 ∧ φ z 1 = b - c ^ 2 ∧ φ z 2 = T,
      and call this coordinates
    := by
      simp only [φ, Φ, vector_zero, vector_one, vector_at_two, vector_head, vector_tail,
          hom_add, hom_sub, hom_mul, hom_pow, hom_ofNat, hom_one,
          Arta.Almanac.Polynomial.evaluation_variable, bezout_coefficients, beta, a, b, c, A, B, T, u, v, w, and_self]
  By 3.3 and defining, (a + c ^ 3) ^ 2 + (b - c ^ 2) ^ 3 = c
    := by
      linear_combination shift a b c +
        ‹a ^ 2 + b ^ 3 - c ⋅ h = 0› + c ⋅ defining
  By coordinates, eval (φ z) s' = c, and call this recoveredS
    := by
      simpa only [s', hom_add, hom_pow, Arta.Almanac.Polynomial.evaluation_variable,
          coordinates.1, coordinates.2.1] using this
  By coordinates and recoveredS, eval (φ z) x' = a ∧ eval (φ z) y' = b,
      and call this recoveredXY
    := by
      simp only [x', y', hom_sub, hom_add, hom_pow,
          Arta.Almanac.Polynomial.evaluation_variable, coordinates.1, coordinates.2.1,
          recoveredS, subtract_then_add, add_then_subtract, and_self]
  By defining, recoveredS and recoveredXY, eval (φ z) h' = h, and call this recoveredH
    := by
      simp only [h', p, hom_add, hom_sub, hom_mul, hom_pow, hom_neg,
          hom_ofNat, hom_one, recoveredS, recoveredXY.1, recoveredXY.2];
        linear_combination (norm := (simp only [p]; ring)) -defining
  By recoveredS and recoveredXY, eval (φ z) α' = A ∧ eval (φ z) β' = B,
      and call this recoveredAB
    := by
      simp only [α', β', bezout_coefficients, beta, hom_add, hom_sub, hom_mul, hom_pow, hom_ofNat,
          hom_one, recoveredS, recoveredXY.1, recoveredXY.2, A, B, and_self]
  By coordinates, recoveredH, recoveredXY, recoveredAB and reconstruction,
      eval (φ z) u' = u ∧ eval (φ z) g' = v + u ⋅ w, and call this recoveredUG
    := by
      simpa only [u', g', inverse_u, inverse_g, hom_sub, hom_add, hom_mul,
          Arta.Almanac.Polynomial.evaluation_variable, coordinates.2.2, recoveredH,
          recoveredXY.1, recoveredXY.2, recoveredAB.1, recoveredAB.2] using
        And.intro reconstruction.1 reconstruction.2.1
  By recoveredS, recoveredH, recoveredXY, recoveredAB, recoveredUG and reconstruction,
      eval (φ z) w' = w, and call this recoveredW
    := by
      simpa only [w', inverse_w, hom_sub, hom_add, hom_mul, hom_pow, hom_one, hom_ofNat,
          recoveredS, recoveredH, recoveredXY.2, recoveredAB.1, recoveredAB.2,
          recoveredUG.1, recoveredUG.2] using reconstruction.2.2
  By recoveredUG and recoveredW, eval (φ z) v' = v
    := by
      simp only [v', hom_sub, hom_mul, recoveredUG.1, recoveredUG.2, recoveredW]; ring
  By recoveredUG and recoveredW, eval (φ z) (Ψ 1) = z 1 ∧
      (∀ j : Fin 2, eval (φ z) (Ψ j.succ.succ) = z j.succ.succ)
    := ⟨recoveredUG.1, forall_two.mpr ⟨this, recoveredW⟩⟩
  Hence eval (φ z) (Ψ 0) = z 0 ∧
      (∀ j : Fin 3, eval (φ z) (Ψ j.succ) = z j.succ) using recoveredH
    := ⟨recoveredH, forall_successor.mpr ‹eval (φ z) (Ψ 1) = z 1 ∧ (∀ j : Fin 2, eval (φ z) (Ψ j.succ.succ) = z j.succ.succ)›⟩
  Hence ∀ j, eval (φ z) (Ψ j) = z j, as desired
    := by
      simpa only [Ψ, vector_zero, vector_one, vector_at_two, vector_three,
        vector_head, vector_tail, h, u, v, w] using
        (forall_successor.mpr ‹eval (φ z) (Ψ 0) = z 0 ∧ (∀ j : Fin 3, eval (φ z) (Ψ j.succ) = z j.succ)› : ∀ j : Fin 4, eval (φ z) (Ψ j) = z j)

Theorem explicit_coordinates
  (∀ Q : Fin 3 → ℂ, eval (ψ Q) F = 0 ∧ φ (ψ Q) = Q) ∧
    ∀ z : Fin 4 → ℂ, eval z F = 0 → ψ (φ z) = z.
Proof
  We claim that ∀ Q : Fin 3 → ℂ, eval (ψ Q) F = 0 ∧ φ (ψ Q) = Q
    Let Q : Fin 3 → ℂ
    By substituted_coordinates, eval Q (aeval Ψ F) = 0
      := by rw [substituted_coordinates.1, hom_zero]
    Then eval (ψ Q) F = 0
      := by rw [← this]; exact (Arta.Almanac.Polynomial.evaluation_substitution Ψ Q F).symm
    We claim that ∀ i, φ (ψ Q) i = Q i
      Let i ∈ Fin 3
      By substituted_coordinates, eval Q (aeval Ψ (Φ i)) = Q i
        := by rw [substituted_coordinates.2, Arta.Almanac.Polynomial.evaluation_variable]
      Then φ (ψ Q) i = Q i, as desired
        := by rw [← this]; exact (Arta.Almanac.Polynomial.evaluation_substitution Ψ Q (Φ i)).symm
    Then φ (ψ Q) = Q
      := funext this
    Thus eval (ψ Q) F = 0 ∧ φ (ψ Q) = Q, as desired
      := ⟨‹eval (ψ Q) F = 0›, this⟩
  We claim that ∀ z : Fin 4 → ℂ, eval z F = 0 → ψ (φ z) = z
    Let z : Fin 4 → ℂ
    Suppose eval z F = 0
    By reconstructed_coordinates, ∀ j, ψ (φ z) j = z j
      := reconstructed_coordinates this
    Then ψ (φ z) = z, as desired
      := funext this
  Hence (∀ Q : Fin 3 → ℂ, eval (ψ Q) F = 0 ∧ φ (ψ Q) = Q) ∧
      ∀ z : Fin 4 → ℂ, eval z F = 0 → ψ (φ z) = z, as desired
    := ⟨‹∀ Q : Fin 3 → ℂ, eval (ψ Q) F = 0 ∧ φ (ψ Q) = Q›, this⟩

end Corpus.OpenAIMath.F049Book
