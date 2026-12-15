import ArtaReader.Almanac.Ring
import ArtaReader.Almanac.Algebra
import ArtaReader.Almanac.Matrix
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv


namespace Arta.Almanac.Polynomial

open Arta.Almanac.Sets
open Arta.Almanac.Functions

arta_chunk

attribute [local phrase "α is a Mathlib commutative ring"] CommRing

open Arta.Almanac.Ring

-- The junk value a source relies on deliberately when it gives the zero polynomial a degree,
-- `deg 0 = -∞` (`Arta.Junk.Convention`).
register_junk_convention "total polynomial degree" for "Polynomial.degree" on AddMonoidAlgebra
    at "x0 = 0"
  degree_of_zero : ∀ (S : Type) [Semiring S],
      _root_.Polynomial.degree (0 : _root_.Polynomial S) = ⊥ :=
    fun _ _ => _root_.Polynomial.degree_zero

Throughout, let R be a commutative ring.

Definition evaluate
  Let p : _root_.Polynomial R and a ∈ R.
  Define evaluate p a = _root_.Polynomial.eval a p.

@[junk_convention "total polynomial degree"]
Definition degree
  Let p : _root_.Polynomial R.
  Define degree p = _root_.Polynomial.degree p.

Definition root
  Let x ∈ R and p : _root_.Polynomial R.
  x is a root of p iff evaluate p x = 0.

Theorem evaluate_add
  Let p, q : _root_.Polynomial R and a ∈ R.
  Then evaluate (p + q) a = evaluate p a + evaluate q a.
Proof
  Then evaluate (p + q) a = evaluate p a + evaluate q a, as desired
    := _root_.Polynomial.eval_add

Theorem evaluate_mul
  Let p, q : _root_.Polynomial R and a ∈ R.
  Then evaluate (p ⋅ q) a = evaluate p a ⋅ evaluate q a.
Proof
  Then evaluate (p ⋅ q) a = evaluate p a ⋅ evaluate q a, as desired
    := _root_.Polynomial.eval_mul

Theorem evaluate_variable
  Let a ∈ R.
  Then evaluate _root_.Polynomial.X a = a.
Proof
  Then evaluate _root_.Polynomial.X a = a, as desired
    := _root_.Polynomial.eval_X

Theorem root_iff
  Let a ∈ R and p : _root_.Polynomial R.
  Then a is a root of p ↔ _root_.Polynomial.IsRoot p a.
Proof
  Then a is a root of p ↔ _root_.Polynomial.IsRoot p a, as desired
    := Iff.rfl

Theorem degree_zero
  degree (0 : _root_.Polynomial R) = ⊥.
Proof
  Then degree (0 : _root_.Polynomial R) = ⊥, as desired
    := _root_.Polynomial.degree_zero

Definition evaluate_many
  Let I be a set.
  Let p : MvPolynomial I R and x : I → R.
  Define evaluate_many p x = MvPolynomial.eval x p.

Theorem evaluate_many_mul
  Let I be a set.
  Let p, q : MvPolynomial I R and x : I → R.
  Then evaluate_many (p ⋅ q) x = evaluate_many p x ⋅ evaluate_many q x.
Proof
  Then evaluate_many (p ⋅ q) x = evaluate_many p x ⋅ evaluate_many q x, as desired
    := MvPolynomial.eval_mul

Theorem evaluate_many_variable
  Let I be a set.
  Let x : I → R and i ∈ I.
  Then evaluate_many (MvPolynomial.X i) x = x i.
Proof
  Then evaluate_many (MvPolynomial.X i) x = x i, as desired
    := MvPolynomial.eval_X (f := x) i



section Differentiation

variable {σ τ B : Type*}
Throughout, suppose B is a Mathlib commutative ring.

open MvPolynomial
open scoped BigOperators Classical

alias derivative_mul := MvPolynomial.pderiv_mul
alias derivative_constant := MvPolynomial.pderiv_C
alias derivative_variable := MvPolynomial.pderiv_X
alias derivative_variable_self := MvPolynomial.pderiv_X_self
alias derivative_natCast := Derivation.map_natCast
alias evaluation_add := MvPolynomial.eval_add
alias evaluation_mul := MvPolynomial.eval_mul
alias evaluation_pow := MvPolynomial.eval_pow
alias evaluation_constant := MvPolynomial.eval_C
alias evaluation_variable := MvPolynomial.eval_X
alias evaluation_ofNat := MvPolynomial.eval_ofNat
alias evaluation_sum := MvPolynomial.eval_sum

/-- Partial differentiation is additive. -/
theorem derivative_add (i : σ) (f g : MvPolynomial σ B) :
    pderiv i (f + g) = pderiv i f + pderiv i g :=
  (pderiv i).map_add f g

/-- The power rule for positive natural powers, with no truncated subtraction. -/
theorem derivative_pow (i : σ) (f : MvPolynomial σ B) (n : ℕ) :
    pderiv i (f ^ (n + 1)) = (n + 1) ⋅ f ^ n ⋅ pderiv i f := by
  Then pderiv i (f ^ (n + 1)) = (n + 1) ⋅ f ^ n ⋅ pderiv i f, as desired
    := by simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      (MvPolynomial.pderiv_pow (i := i) (f := f) (n := n + 1))

/-- Partial differentiation annihilates natural-number constants. -/
theorem derivative_ofNat (i : σ) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (ofNat(n) : MvPolynomial σ B) = 0 :=
  Derivation.map_natCast _ n

/-- Partial differentiation annihilates the constant one. -/
theorem derivative_one (i : σ) : pderiv i (1 : MvPolynomial σ B) = 0 :=
  MvPolynomial.pderiv_one

/-- Evaluation preserves one. -/
theorem evaluation_one (P : σ → B) : eval P 1 = 1 :=
  (eval P).map_one

/-- Splitting an additive conditional term preserves its constant summand. -/
theorem conditional_add (p : Prop) [Decidable p] (a b : MvPolynomial τ B) :
    (if p then a + b else a) = a + (if p then b else 0) := by
  Then (if p then a + b else a) = a + (if p then b else 0), as desired
    := by simp only [add_ite, add_zero]

/-- The chain rule for substitution of multivariate polynomials. -/
theorem polynomial_chain_rule [Fintype σ]
    (φ : MvPolynomial σ B →ₐ[B] MvPolynomial τ B)
    (f : MvPolynomial σ B) (j : τ) :
    pderiv j (φ f) = ∑ i, φ (pderiv i f) * pderiv j (φ (X i)) := by
  We use induction on f using MvPolynomial.induction_on
  Case C a
    Then pderiv j (φ (C a)) = ∑ i, φ (pderiv i (C a)) ⋅ pderiv j (φ (X i)), as desired
      := by simp [algHom_C]
  Case add f g
    By the induction hypothesis for f and the induction hypothesis for g,
      pderiv j (φ (f + g)) = ∑ i, φ (pderiv i (f + g)) ⋅ pderiv j (φ (X i)), as desired
      := by simp only [map_add, ihf, ihg, add_mul, Finset.sum_add_distrib]
  Case mul_X f a
    By the induction hypothesis for f,
      pderiv j (φ (f ⋅ X a)) = ∑ i, φ (pderiv i (f ⋅ X a)) ⋅ pderiv j (φ (X i)), as desired
      := by
        simp only [map_mul, pderiv_mul, map_add, ihf]
        simp [pderiv_X, Pi.single_apply, apply_ite, add_mul,
          Finset.mul_sum, mul_comm, mul_assoc]
        simp only [conditional_add, Finset.sum_add_distrib]
        simp

/-- Evaluating a substituted polynomial is evaluation at the image point. -/
theorem evaluation_comp (φ : MvPolynomial σ B →ₐ[B] MvPolynomial τ B)
    (P : τ → B) (f : MvPolynomial σ B) :
    eval P (φ f) = eval (fun i ↦ eval P (φ (X i))) f := by
  We claim that ∀ i, ((aeval P).comp φ) (X i) =
      (aeval (fun i : σ ↦ eval P (φ (X i))) : MvPolynomial σ B →ₐ[B] B) (X i)
    Let i : σ
    Then ((aeval P).comp φ) (X i) =
        (aeval (fun i : σ ↦ eval P (φ (X i))) : MvPolynomial σ B →ₐ[B] B) (X i), as desired
      := by simp
  Then (aeval P).comp φ = aeval (fun i ↦ eval P (φ (X i)))
    := MvPolynomial.algHom_ext this
  Then eval P (φ f) = eval (fun i ↦ eval P (φ (X i))) f, as desired
    := AlgHom.congr_fun this f

/-- Rows are polynomial automorphism components; columns are original variables. -/
noncomputable def jacobian (e : MvPolynomial σ B ≃ₐ[B] MvPolynomial σ B)
    (P : σ → B) : _root_.Matrix σ σ B :=
  fun i j ↦ eval P (pderiv j (e (X i)))

/-- The inverse automorphism supplies a left inverse of the Jacobian. -/
theorem jacobian_left_inverse [Fintype σ] [DecidableEq σ]
    (e : MvPolynomial σ B ≃ₐ[B] MvPolynomial σ B) (P : σ → B) :
    jacobian e.symm (fun i ↦ eval P (e (X i))) * jacobian e P = 1 := by
  Define Q : σ → B = fun i ↦ eval P (e (X i))
  Note that ∀ f, eval Q f = eval P (e f), and call this composition
    := fun f ↦ (evaluation_comp e.toAlgHom P f).symm
  We claim that ∀ i j, ∑ k, eval P (e (pderiv k (e.symm (X i)))) ⋅
      eval P (pderiv j (e (X k))) = if i = j then 1 else 0
    Let i, j : σ
    Note that pderiv j (e (e.symm (X i))) =
        ∑ k, e (pderiv k (e.symm (X i))) ⋅ pderiv j (e (X k))
      := polynomial_chain_rule e.toAlgHom (e.symm (X i)) j
    Then pderiv j (X i) = ∑ k, e (pderiv k (e.symm (X i))) ⋅ pderiv j (e (X k))
      := by simpa only [AlgEquiv.apply_symm_apply] using this
    Then eval P (pderiv j (X i)) =
        eval P (∑ k, e (pderiv k (e.symm (X i))) ⋅ pderiv j (e (X k)))
      := congrArg (eval P) this
    Hence ∑ k, eval P (e (pderiv k (e.symm (X i)))) ⋅
        eval P (pderiv j (e (X k))) = if i = j then 1 else 0, as desired
      := by simpa [pderiv_X, Pi.single_apply, eq_comm] using this.symm
  By composition, ∀ i j, (jacobian e.symm Q ⋅ jacobian e P) i j =
      (1 : _root_.Matrix σ σ B) i j
    := by
      simpa only [_root_.Matrix.mul_apply, _root_.Matrix.one_apply, jacobian,
        composition] using this
  Then jacobian e.symm (fun i ↦ eval P (e (X i))) ⋅ jacobian e P = 1, as desired
    := _root_.Matrix.ext this

/-- A polynomial automorphism has an invertible Jacobian at every point. -/
theorem jacobian_isUnit [Fintype σ] [DecidableEq σ]
    (e : MvPolynomial σ B ≃ₐ[B] MvPolynomial σ B) (P : σ → B) :
    IsUnit (jacobian e P) := by
  Define Q : σ → B = fun i ↦ eval P (e (X i))
  Define c : B = (jacobian e.symm Q).det
  Note that jacobian e.symm Q ⋅ jacobian e P = 1
    := jacobian_left_inverse e P
  Then c ⋅ (jacobian e P).det = 1
    := by simpa only [_root_.Matrix.det_mul, _root_.Matrix.det_one, c] using congrArg _root_.Matrix.det this
  Then (jacobian e P).det ⋅ c = 1
    := by rw [mul_comm]; exact this
  Then IsUnit (jacobian e P).det
    := isUnit_iff_exists_inv.mpr ⟨c, this⟩
  Hence IsUnit (jacobian e P), as desired
    := (_root_.Matrix.isUnit_iff_isUnit_det _).mpr this

end Differentiation



alias derivation_add_apply := Derivation.add_apply
alias derivation_sub_apply := Derivation.sub_apply
alias derivation_smul_apply := Derivation.smul_apply
alias scalar_multiply := smul_eq_mul
alias single_apply := Pi.single_apply

theorem derivative_sub {K σ : Type*} [CommRing K] (i : σ) (f g : MvPolynomial σ K) :
    MvPolynomial.pderiv i (f - g) = MvPolynomial.pderiv i f - MvPolynomial.pderiv i g :=
  map_sub _ _ _

theorem derivative_neg {K σ : Type*} [CommRing K] (i : σ) (f : MvPolynomial σ K) :
    MvPolynomial.pderiv i (-f) = -MvPolynomial.pderiv i f := map_neg _ _

section AdjoiningVariables

variable {K : Type*} {m n : ℕ}
Throughout, suppose K is a Mathlib commutative ring.

open MvPolynomial Arta.Almanac.Algebra

/-- Extend a point by zero in every added coordinate. -/
def extendPoint (P : Fin m → K) : Fin n → K :=
  fun i ↦ if h : i.val < m then P ⟨i.val, h⟩ else 0

/-- No added variable occurs in a polynomial on the initial block. -/
theorem derivative_unused (f : MvPolynomial (Fin m) K) (hn : m ≤ n) :
    ∀ i : Fin n, m ≤ i.val → pderiv i (rename ((fun i ↦ initialVariables i)) f) = 0 := by
  Let i ∈ Fin n
  Suppose m ≤ i.val
  We claim that i ∉ (rename ((fun i ↦ initialVariables i)) f).vars
    Suppose for a contradiction that i ∈ (rename ((fun i ↦ initialVariables i)) f).vars
    Then i ∈ Finset.image ((fun i ↦ initialVariables i)) f.vars
      := vars_rename (fun i ↦ initialVariables i) f this
    Choose j ∈ f.vars such that initialVariables j = i
      := Finset.mem_image.mp this
    Then j.val = i.val
      := congrArg Fin.val ‹j ∈ f.vars ∧ initialVariables j = i›.2
    This is a contradiction
  Hence pderiv i (rename ((fun i ↦ initialVariables i)) f) = 0, as desired
    := pderiv_eq_zero_of_notMem_vars this

/-- If the original derivatives vanish at a point, they also vanish at the extended point. -/
theorem extended_derivatives (f : MvPolynomial (Fin m) K) (P : Fin m → K)
    (hn : m ≤ n) (hP : ∀ i, eval P (pderiv i f) = 0) :
    ∀ i : Fin m, eval (extendPoint (n := n) P)
      (pderiv (initialVariables i) (rename ((fun i ↦ initialVariables i)) f)) = 0 := by
  Note that (fun i ↦ initialVariables i) is injective, and call this injective
    := Fin.castLE_injective hn
  We claim that ∀ i, (extendPoint (n := n) P ∘ (fun i ↦ initialVariables i)) i = P i
    Let i ∈ Fin m
    Then (extendPoint (n := n) P ∘ (fun i ↦ initialVariables i)) i = P i, as desired
      := by simp only [Function.comp_apply, initialVariables, Fin.castLE,
          extendPoint, dite_eq_left i.isLt]
  Note that extendPoint (n := n) P ∘ (fun i ↦ initialVariables i) = P, and call this point
    := funext this
  Let i ∈ Fin m
  By injective, point and hP, eval (extendPoint (n := n) P)
      (pderiv (initialVariables i) (rename ((fun i ↦ initialVariables i)) f)) = 0, as desired
    := by rw [pderiv_rename injective, eval_rename, point]; exact hP i

/-- Together the original and added derivatives exhaust all variables. -/
theorem all_extended_derivatives (f : MvPolynomial (Fin m) K) (P : Fin m → K)
    (hn : m ≤ n)
    (h₁ : ∀ i : Fin m, eval (extendPoint (n := n) P)
      (pderiv (initialVariables i) (rename ((fun i ↦ initialVariables i)) f)) = 0)
    (h₂ : ∀ i : Fin n, m ≤ i.val → pderiv i (rename ((fun i ↦ initialVariables i)) f) = 0) :
    ∀ i, eval (extendPoint (n := n) P) (pderiv i (rename ((fun i ↦ initialVariables i)) f)) = 0 := by
  Let i ∈ Fin n
  We consider the cases of i.val < m
  Case i.val < m
    Define j : Fin m = ⟨i.val, by assumption⟩
    Note that initialVariables j = i
      := Fin.ext rfl
    By h₁, eval (extendPoint (n := n) P) (pderiv i (rename ((fun i ↦ initialVariables i)) f)) = 0,
        as desired
      := by rw [← this]; exact h₁ j
  Case ¬ i.val < m
    By h₂, pderiv i (rename ((fun i ↦ initialVariables i)) f) = 0
      := h₂ i (by omega)
    Then eval (extendPoint (n := n) P) (pderiv i (rename ((fun i ↦ initialVariables i)) f)) = 0,
        as desired
      := by rw [this, map_zero]

/-- Polynomial evaluation commutes with substitution by a tuple of polynomials. -/
theorem evaluation_substitution {σ τ : Type*} (v : σ → MvPolynomial τ K)
    (P : τ → K) (f : MvPolynomial σ K) :
    eval P (aeval v f) = eval (fun i ↦ eval P (v i)) f := by
  Then eval P (aeval v f) = eval (fun i ↦ eval P (v i)) f, as desired
    := by simpa only [aeval_X] using evaluation_comp (aeval v) P f

end AdjoiningVariables

end Arta.Almanac.Polynomial
