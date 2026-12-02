import ArtaReader.Almanac.Ring
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Smooth.Basic

namespace Arta.Almanac.Algebra

arta_chunk

attribute [local phrase "α is a Mathlib commutative ring"] CommRing
attribute [local phrase "R makes A a Mathlib algebra"] Algebra

open Arta.Almanac.Ring
open Arta.Standing (Scalars)

Definition RingAlgebra (algebra)
  Let R be a commutative ring.
  An algebra over R is a commutative ring A together with
    a scalar multiplication, written r • a ∈ A, for r ∈ R and a ∈ A, and
    a scalar embedding, written embed r ∈ A, for r ∈ R,
  such that
    (preserves zero) embed (0 : R) = 0;
    (preserves one) embed (1 : R) = 1;
    (preserves addition) for all r, s ∈ R, embed (r + s) = embed r + embed s;
    (preserves multiplication) for all r, s ∈ R, embed (r ⋅ s) = embed r ⋅ embed s;
    (scalar action) for all r ∈ R and a ∈ A, r • a = embed r ⋅ a.

section Adaptor

attribute [local instance] Arta.Almanac.Ring.toCommRing

@[standing_adaptor, instance_reducible]
def toMathlib {R A : Type*} [CommutativeRing R] [RingAlgebra A R] : _root_.Algebra R A :=
  { algebraMap :=
      { toFun := RingAlgebra.embed, map_zero' := RingAlgebra.preserves_zero,
        map_one' := RingAlgebra.preserves_one, map_add' := RingAlgebra.preserves_addition,
        map_mul' := RingAlgebra.preserves_multiplication }
    commutes' := fun _ a ↦ mul_comm _ a
    smul_def' := RingAlgebra.scalar_action }

end Adaptor

Definition AlgebraMap (algebra homomorphism)
  Let R be a commutative ring.
  Let A and B be algebras over R.
  An algebra homomorphism over R from A to B is a function f : A → B such that
    (preserves zero) f 0 = 0;
    (preserves one) f 1 = 1;
    (preserves addition) for all a, b ∈ A, f (a + b) = f a + f b;
    (preserves multiplication) for all a, b ∈ A, f (a ⋅ b) = f a ⋅ f b;
    (preserves scalars) for all r ∈ R, f (embed r) = embed r.

Throughout, let R be a commutative ring, and let A be an algebra over R.

Definition subalgebra
  Let S ⊆ A.
  S is a subalgebra iff
    (0 : A) ∈ S ∧ (1 : A) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧
    (∀ a ∈ S, ∀ b ∈ S, a ⋅ b ∈ S) ∧ ∀ r : R, embed r ∈ S.

def toSubalgebra (S : Set A) (hS : subalgebra (R := R) S) : Subalgebra R A :=
  { carrier := S, zero_mem' := hS.1, one_mem' := hS.2.1,
    add_mem' := fun ha hb ↦ hS.2.2.1 _ ha _ hb,
    mul_mem' := fun ha hb ↦ hS.2.2.2.1 _ ha _ hb,
    algebraMap_mem' := hS.2.2.2.2 }

Theorem scalar_mul_product
  Let r ∈ R and a, b ∈ A.
  Then r • (a ⋅ b) = (r • a) ⋅ b.
Proof
  Then r • (a ⋅ b) = (r • a) ⋅ b, as desired
    := (smul_mul_assoc r a b).symm

Theorem embedding_add
  Let r, s ∈ R.
  Then (embed (r + s) : A) = embed r + embed s.
Proof
  Then (embed (r + s) : A) = embed r + embed s, as desired
    := (algebraMap R A).map_add r s

Theorem subalgebra_contains_scalars
  Let S ⊆ A.
  Suppose S is a subalgebra.
  Let r ∈ R.
  Then (embed r) ∈ S.
Proof
  Because S is a subalgebra, (embed r) ∈ S, as desired
    := (toSubalgebra S (‹S is a subalgebra›)).algebraMap_mem r

section Maps

attribute [local instance] toMathlib

def AlgebraMap.toMathlib {S : Type*} [RingAlgebra S R] (f : AlgebraMap R A S) : A →ₐ[R] S :=
  { toFun := f, map_zero' := f.preserves_zero, map_one' := f.preserves_one,
    map_add' := f.preserves_addition, map_mul' := f.preserves_multiplication,
    commutes' := f.preserves_scalars }

Theorem hom_preserves_scalars
  Let S be an algebra over R.
  Let f be an algebra homomorphism over R from A to S.
  Let r ∈ R and a ∈ A.
  Then f (r • a) = r • f a.
Proof
  Then f (r • a) = r • f a, as desired
    := map_smul (AlgebraMap.toMathlib f) r a

end Maps



attribute [justification_closer] Lean.Parser.Tactic.simpa

/-- Native map-class aliases retain their structural proofs in the chunk. -/
alias native_map_nonunital := AlgHom.instNonUnitalAlgHomClassOfAlgHomClass
alias native_map_linear := NonUnitalAlgHomClass.instLinearMapClass
attribute [instance 200] native_map_nonunital native_map_linear

section Presentations

variable {K : Type*} {P : Type*} {Q : Type*}
Throughout, suppose K is a Mathlib commutative ring, P is a Mathlib commutative ring, Q is a Mathlib commutative ring, K makes P a Mathlib algebra, and K makes Q a Mathlib algebra.

/-- If a pair generates the unit ideal, then it has a Bezout relation. -/
theorem bezout_of_span_pair (a b : K) (h : _root_.Ideal.span ({a, b}) = ⊤) :
    ∃ r s, r * a + s * b = 1 :=
  _root_.Ideal.mem_span_pair.mp (h ▸ Submodule.mem_top)

/-- Algebra maps respect the elementary ring operations used in presentations. -/
alias hom_add := _root_.map_add
alias hom_mul := _root_.map_mul
alias hom_sub := _root_.map_sub
alias hom_pow := _root_.map_pow
alias hom_neg := _root_.map_neg
alias hom_one := _root_.map_one
alias hom_ofNat := _root_.map_ofNat
alias hom_scalars := AlgHom.commutes
alias equiv_scalars := AlgEquiv.commutes
alias coefficient_map := MvPolynomial.algebraMap_eq
alias quotient_scalars := _root_.Ideal.Quotient.mk_algebraMap
alias polynomial_scalars := _root_.Polynomial.algebraMap_eq
alias evaluation_variable := MvPolynomial.aeval_X
alias vector_zero := Matrix.cons_val_zero
alias vector_one := Matrix.cons_val_one
theorem vector_two {T : Type*} (a b c : T) : ![a, b, c] (2 : Fin 3) = c := rfl
alias polynomial_evaluation_constant := _root_.Polynomial.eval_C
alias polynomial_evaluation_variable := _root_.Polynomial.eval_X
alias equiv_trans_apply := AlgEquiv.trans_apply

/-- Two generators and their images determine a unique polynomial algebra map. -/
theorem mv_two_unique (a b : P) :
    ∃! f : MvPolynomial (Fin 2) K →ₐ[K] P,
      f (MvPolynomial.X 0) = a ∧ f (MvPolynomial.X 1) = b := by
  Define f : MvPolynomial (Fin 2) K →ₐ[K] P = MvPolynomial.aeval ![a, b]
  Note that f (MvPolynomial.X 0) = a ∧ f (MvPolynomial.X 1) = b, and call this images
    := by simp only [f, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, and_self]
  We claim that ∀ g : MvPolynomial (Fin 2) K →ₐ[K] P,
      g (MvPolynomial.X 0) = a ∧ g (MvPolynomial.X 1) = b → g = f
    Let g : MvPolynomial (Fin 2) K →ₐ[K] P
    Suppose g (MvPolynomial.X 0) = a ∧ g (MvPolynomial.X 1) = b
    By images, g (MvPolynomial.X 0) = f (MvPolynomial.X 0) ∧
        g (MvPolynomial.X 1) = f (MvPolynomial.X 1)
      := ⟨this.1.trans images.1.symm, this.2.trans images.2.symm⟩
    Then ∀ i, g (MvPolynomial.X i) = f (MvPolynomial.X i)
      := Fin.forall_fin_two.mpr this
    Then g = f, as desired
      := MvPolynomial.algHom_ext this
  By images, ∃! f : MvPolynomial (Fin 2) K →ₐ[K] P,
      f (MvPolynomial.X 0) = a ∧ f (MvPolynomial.X 1) = b, as desired
    := ⟨f, images, this⟩

/-- An algebra map out of a polynomial algebra is specified by its indeterminate. -/
theorem polynomial_unique (a : P) :
    ∃! f : _root_.Polynomial K →ₐ[K] P, f _root_.Polynomial.X = a := by
  Define f : _root_.Polynomial K →ₐ[K] P = _root_.Polynomial.aeval a
  Note that f _root_.Polynomial.X = a, and call this image
    := _root_.Polynomial.aeval_X a
  We claim that ∀ g : _root_.Polynomial K →ₐ[K] P, g _root_.Polynomial.X = a → g = f
    Let g : _root_.Polynomial K →ₐ[K] P
    Suppose g _root_.Polynomial.X = a
    By image, g _root_.Polynomial.X = f _root_.Polynomial.X
      := this.trans image.symm
    Then g = f, as desired
      := _root_.Polynomial.algHom_ext this
  By image, ∃! f : _root_.Polynomial K →ₐ[K] P, f _root_.Polynomial.X = a, as desired
    := ⟨f, image, this⟩

/-- An algebra map out of a presented algebra is determined on its generators. -/
theorem quotient_mv_ext {ι : Type*} {I : _root_.Ideal (MvPolynomial ι K)}
    {f g : (MvPolynomial ι K ⧸ I) →ₐ[K] P}
    (h : ∀ i, f (_root_.Ideal.Quotient.mk I (MvPolynomial.X i)) =
      g (_root_.Ideal.Quotient.mk I (MvPolynomial.X i))) : f = g := by
  By h, f.comp (_root_.Ideal.Quotient.mkₐ K I) =
      g.comp (_root_.Ideal.Quotient.mkₐ K I)
    := MvPolynomial.algHom_ext h
  Then f = g, as desired
    := _root_.Ideal.Quotient.algHom_ext K this

/-- Polynomial generator images specify a unique automorphism when both composites fix them. -/
theorem mv_equiv_unique {ι : Type*}
    (f g : MvPolynomial ι K →ₐ[K] MvPolynomial ι K)
    (left : ∀ i, g (f (MvPolynomial.X i)) = MvPolynomial.X i)
    (right : ∀ i, f (g (MvPolynomial.X i)) = MvPolynomial.X i) :
    ∃! e : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K,
      e.toAlgHom = f ∧ e.symm.toAlgHom = g := by
  By right, f.comp g = AlgHom.id K (MvPolynomial ι K)
    := MvPolynomial.algHom_ext right
  By left, g.comp f = AlgHom.id K (MvPolynomial ι K)
    := MvPolynomial.algHom_ext left
  Define e : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K = AlgEquiv.ofAlgHom f g
    ‹f.comp g = AlgHom.id K (MvPolynomial ι K)›
    ‹g.comp f = AlgHom.id K (MvPolynomial ι K)›
  Note that e.toAlgHom = f ∧ e.symm.toAlgHom = g, and call this images
    := ⟨rfl, rfl⟩
  We claim that ∀ e' : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K,
      e'.toAlgHom = f ∧ e'.symm.toAlgHom = g → e' = e
    Let e' : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K
    Suppose e'.toAlgHom = f ∧ e'.symm.toAlgHom = g, and call this candidateImages
    By candidateImages and images, e'.toAlgHom = e.toAlgHom
      := candidateImages.1.trans images.1.symm
    Then e' = e, as desired
      := AlgEquiv.coe_toAlgHom_injective this
  By images, ∃! e : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K,
      e.toAlgHom = f ∧ e.symm.toAlgHom = g, as desired
    := ⟨e, images, this⟩

/-- Changing polynomial coordinates transports a quotient, with its full evaluation formula. -/
theorem quotient_equiv_unique (I : _root_.Ideal P) (e : P ≃ₐ[K] Q)
    (J : _root_.Ideal Q) (h : J = I.map (e : P →+* Q)) :
    ∃! f : (P ⧸ I) ≃ₐ[K] (Q ⧸ J),
      ∀ p, f (_root_.Ideal.Quotient.mk I p) = _root_.Ideal.Quotient.mk J (e p) := by
  Define q : (P ⧸ I) ≃ₐ[K] (Q ⧸ J) = _root_.Ideal.quotientEquivAlg I J e h
  Note that ∀ p, q (_root_.Ideal.Quotient.mk I p) =
      _root_.Ideal.Quotient.mk J (e p), and call this representatives
    := fun _ ↦ rfl
  We claim that ∀ q' : (P ⧸ I) ≃ₐ[K] (Q ⧸ J),
      (∀ p, q' (_root_.Ideal.Quotient.mk I p) = _root_.Ideal.Quotient.mk J (e p)) → q' = q
    Let q' : (P ⧸ I) ≃ₐ[K] (Q ⧸ J)
    Suppose ∀ p, q' (_root_.Ideal.Quotient.mk I p) =
        _root_.Ideal.Quotient.mk J (e p), and call this candidateImages
    By candidateImages and representatives, ∀ p,
        q' (_root_.Ideal.Quotient.mk I p) = q (_root_.Ideal.Quotient.mk I p)
      := fun p ↦ by rw [candidateImages p, representatives p]
    Then ∀ z : P ⧸ I, q' z = q z
      := _root_.Ideal.Quotient.mk_surjective.forall.mpr this
    Then q' = q, as desired
      := AlgEquiv.ext this
  By representatives, ∃! f : (P ⧸ I) ≃ₐ[K] (Q ⧸ J),
      ∀ p, f (_root_.Ideal.Quotient.mk I p) = _root_.Ideal.Quotient.mk J (e p), as desired
    := ⟨q, representatives, this⟩

/-- A coordinate change maps a generated ideal by mapping each generator. -/
theorem map_span_three (e : P ≃ₐ[K] Q) (a b c : P) :
    (_root_.Ideal.span {a, b, c}).map (e : P →+* Q) =
      _root_.Ideal.span {e a, e b, e c} := by
  Then (_root_.Ideal.span {a, b, c}).map (e : P →+* Q) =
      _root_.Ideal.span {e a, e b, e c}, as desired
    := by
      rw [_root_.Ideal.map_span]
      simp only [Set.image_insert_eq, Set.image_singleton, RingHom.coe_coe]

/-- Elementary replacements of generators preserve a three-generated ideal. -/
theorem span_three_replace (a b c a' b' c' u v : P)
    (ha : a = a' + u * b') (hb : b = b') (hc : c = c' + v * b') :
    _root_.Ideal.span ({a, b, c}) = _root_.Ideal.span ({a', b', c'}) := by
  Define I : _root_.Ideal P = _root_.Ideal.span ({a, b, c})
  Define J : _root_.Ideal P = _root_.Ideal.span ({a', b', c'} : Set P)
  Note that a' ∈ J
    := _root_.Ideal.subset_span (by simp)
  Also b' ∈ J
    := _root_.Ideal.subset_span (by simp)
  Also c' ∈ J
    := _root_.Ideal.subset_span (by simp)
  Note that a' ∈ J ∧ b' ∈ J ∧ c' ∈ J, and call this targetGenerators
    := ⟨‹a' ∈ J›, ‹b' ∈ J›, ‹c' ∈ J›⟩
  By ha and targetGenerators, a ∈ J, and call this forwardA
    := by
      rw [ha, _root_.Ideal.add_mem_iff_right J targetGenerators.1]
      exact _root_.Ideal.mul_mem_left J u targetGenerators.2.1
  By hb and targetGenerators, b ∈ J, and call this forwardB
    := by simpa only [hb] using targetGenerators.2.1
  By hc and targetGenerators, c ∈ J, and call this forwardC
    := by
      rw [hc, _root_.Ideal.add_mem_iff_right J targetGenerators.2.2]
      exact _root_.Ideal.mul_mem_left J v targetGenerators.2.1
  By forwardA, forwardB and forwardC, I ≤ J, and call this forward
    := by
      simpa only [I, _root_.Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe] using And.intro forwardA (And.intro forwardB forwardC)
  Note that a ∈ I
    := _root_.Ideal.subset_span (by simp)
  Also b ∈ I
    := _root_.Ideal.subset_span (by simp)
  Also c ∈ I
    := _root_.Ideal.subset_span (by simp)
  Note that a ∈ I ∧ b ∈ I ∧ c ∈ I, and call this sourceGenerators
    := ⟨‹a ∈ I›, ‹b ∈ I›, ‹c ∈ I›⟩
  By hb and sourceGenerators, b' ∈ I, and call this reverseB
    := by simpa only [hb] using sourceGenerators.2.1
  By ha, a' = a - u ⋅ b', and call this inverseA
    := by rw [ha]; ring
  By inverseA, sourceGenerators and reverseB, a' ∈ I, and call this reverseA
    := by
      rw [inverseA, _root_.Submodule.sub_mem_iff_right (p := I) sourceGenerators.1]
      exact _root_.Ideal.mul_mem_left I u reverseB
  By hc, c' = c - v ⋅ b', and call this inverseC
    := by rw [hc]; ring
  By inverseC, sourceGenerators and reverseB, c' ∈ I, and call this reverseC
    := by
      rw [inverseC, _root_.Submodule.sub_mem_iff_right (p := I) sourceGenerators.2.2]
      exact _root_.Ideal.mul_mem_left I v reverseB
  By reverseA, reverseB and reverseC, J ≤ I, and call this reverse
    := by
      simpa only [J, _root_.Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe] using And.intro reverseA (And.intro reverseB reverseC)
  By forward and reverse, I = J, as desired
    := le_antisymm forward reverse

/-- A displayed linear combination and two multiples identify a principal ideal. -/
theorem span_pair_eq_singleton (a b c r s u v : P)
    (hc : c = r * a + s * b) (ha : a = u * c) (hb : b = v * c) :
    _root_.Ideal.span ({a, b}) = _root_.Ideal.span ({c}) := by
  Define I : _root_.Ideal P = _root_.Ideal.span ({a, b})
  Define J : _root_.Ideal P = _root_.Ideal.span ({c} : Set P)
  Note that c ∈ J, and call this targetGenerator
    := _root_.Ideal.subset_span (by simp)
  By ha and targetGenerator, a ∈ J, and call this forwardA
    := by
      rw [ha]
      exact _root_.Ideal.mul_mem_left J u targetGenerator
  By hb and targetGenerator, b ∈ J, and call this forwardB
    := by
      rw [hb]
      exact _root_.Ideal.mul_mem_left J v targetGenerator
  By forwardA and forwardB, I ≤ J, and call this forward
    := by
      simpa only [I, _root_.Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe] using And.intro forwardA forwardB
  Note that a ∈ I
    := _root_.Ideal.subset_span (by simp)
  Also b ∈ I
    := _root_.Ideal.subset_span (by simp)
  Note that a ∈ I ∧ b ∈ I, and call this sourceGenerators
    := ⟨‹a ∈ I›, ‹b ∈ I›⟩
  By sourceGenerators, r ⋅ a ∈ I
    := _root_.Ideal.mul_mem_left I r sourceGenerators.1
  By hc and sourceGenerators, c ∈ I, and call this reverseMember
    := by
      rw [hc, _root_.Ideal.add_mem_iff_right I ‹r ⋅ a ∈ I›]
      exact _root_.Ideal.mul_mem_left I s sourceGenerators.2
  By reverseMember, J ≤ I, and call this reverse
    := _root_.Ideal.span_le.mpr (by
      simpa only [Set.singleton_subset_iff, SetLike.mem_coe] using reverseMember)
  By forward and reverse, I = J, as desired
    := le_antisymm forward reverse

/-- Quotienting by a polynomial evaluation kernel gives the coefficient algebra. -/
theorem evaluation_quotient_unique (I : _root_.Ideal (_root_.Polynomial P)) (a : P)
    (h : I = _root_.Ideal.span {_root_.Polynomial.X - _root_.Polynomial.C a}) :
    ∃! e : (_root_.Polynomial P ⧸ I) ≃ₐ[K] P,
      ∀ p, e (_root_.Ideal.Quotient.mk I p) = _root_.Polynomial.eval a p := by
  Define e : (_root_.Polynomial P ⧸ I) ≃ₐ[K] P =
    (_root_.Ideal.quotientEquivAlgOfEq K h).trans
      ((_root_.Polynomial.quotientSpanXSubCAlgEquiv a).restrictScalars K)
  Note that ∀ p, e (_root_.Ideal.Quotient.mk I p) =
      _root_.Polynomial.eval a p, and call this representatives
    := fun _ ↦ rfl
  We claim that ∀ e' : (_root_.Polynomial P ⧸ I) ≃ₐ[K] P,
      (∀ p, e' (_root_.Ideal.Quotient.mk I p) = _root_.Polynomial.eval a p) → e' = e
    Let e' : (_root_.Polynomial P ⧸ I) ≃ₐ[K] P
    Suppose ∀ p, e' (_root_.Ideal.Quotient.mk I p) =
        _root_.Polynomial.eval a p, and call this candidateImages
    By candidateImages and representatives, ∀ p,
        e' (_root_.Ideal.Quotient.mk I p) = e (_root_.Ideal.Quotient.mk I p)
      := fun p ↦ by rw [candidateImages p, representatives p]
    Then ∀ z : _root_.Polynomial P ⧸ I, e' z = e z
      := _root_.Ideal.Quotient.mk_surjective.forall.mpr this
    Then e' = e, as desired
      := AlgEquiv.ext this
  By representatives, ∃! e : (_root_.Polynomial P ⧸ I) ≃ₐ[K] P,
      ∀ p, e (_root_.Ideal.Quotient.mk I p) = _root_.Polynomial.eval a p, as desired
    := ⟨e, representatives, this⟩

/-- Isolating the last indeterminate preserves the preceding variable order. -/
noncomputable def splitLast (K : Type*) [CommRing K] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] _root_.Polynomial (MvPolynomial (Fin n) K) :=
  (MvPolynomial.renameEquiv K finSuccEquivLast).trans
    (MvPolynomial.optionEquivLeft K (Fin n))

@[simp] theorem splitLast_variable (n : ℕ) (i : Fin n) :
    splitLast K n (MvPolynomial.X i.castSucc) = _root_.Polynomial.C (MvPolynomial.X i) := by
  Then splitLast K n (MvPolynomial.X i.castSucc) =
      _root_.Polynomial.C (MvPolynomial.X i), as desired
    := by
      simp only [splitLast, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_X, finSuccEquivLast_castSucc,
        MvPolynomial.optionEquivLeft_X_some]

@[simp] theorem splitLast_last (n : ℕ) :
    splitLast K n (MvPolynomial.X (Fin.last n)) = _root_.Polynomial.X := by
  Then splitLast K n (MvPolynomial.X (Fin.last n)) = _root_.Polynomial.X, as desired
    := by
      simp only [splitLast, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_X, finSuccEquivLast_last,
        MvPolynomial.optionEquivLeft_X_none]

@[simp] theorem splitLast_constant (n : ℕ) (c : K) :
    splitLast K n (MvPolynomial.C c) = _root_.Polynomial.C (MvPolynomial.C c) := by
  Then splitLast K n (MvPolynomial.C c) =
      _root_.Polynomial.C (MvPolynomial.C c), as desired
    := by simp [splitLast]

/-- The first three variables in a three-variable presentation keep their written order. -/
theorem split_three_zero : splitLast K 2 (MvPolynomial.X (0 : Fin 3)) =
    _root_.Polynomial.C (MvPolynomial.X 0) := splitLast_variable 2 0

theorem split_three_one : splitLast K 2 (MvPolynomial.X (1 : Fin 3)) =
    _root_.Polynomial.C (MvPolynomial.X 1) := splitLast_variable 2 1

theorem split_three_two : splitLast K 2 (MvPolynomial.X (2 : Fin 3)) =
    _root_.Polynomial.X := splitLast_last 2

/-- Constants in a polynomial quotient are the embedded coefficients. -/
theorem quotient_coefficient {ι : Type*} (I : _root_.Ideal (MvPolynomial ι K)) (a : K) :
    _root_.Ideal.Quotient.mk I (MvPolynomial.C a) = algebraMap K (MvPolynomial ι K ⧸ I) a :=
  _root_.Ideal.Quotient.mk_algebraMap K I a

/-- Expose the standard semiring to instance search for nested polynomial quotients. -/
noncomputable instance (priority := high) polynomialQuotientSemiring {ι : Type*}
    (I : _root_.Ideal (MvPolynomial ι K)) : Semiring (_root_.Polynomial (MvPolynomial ι K ⧸ I)) :=
  @CommSemiring.toSemiring _ (@CommRing.toCommSemiring _ _root_.Polynomial.commRing)

/-- Taking a coefficient quotient commutes with adjoining one indeterminate. -/
theorem quotient_stages_unique {n : ℕ}
    (r : MvPolynomial (Fin n) K) (f₀ f₁ f₂ : MvPolynomial (Fin (n + 1)) K)
    (a b : _root_.Polynomial (MvPolynomial (Fin n) K ⧸ _root_.Ideal.span {r}))
    (h₀ : splitLast K n f₀ = _root_.Polynomial.C r)
    (h₁ : (splitLast K n f₁).map (_root_.Ideal.Quotient.mk (_root_.Ideal.span {r})) = a)
    (h₂ : (splitLast K n f₂).map (_root_.Ideal.Quotient.mk (_root_.Ideal.span {r})) = b) :
    ∃! e : (MvPolynomial (Fin (n + 1)) K ⧸ _root_.Ideal.span {f₀, f₁, f₂}) ≃ₐ[K]
      (_root_.Polynomial (MvPolynomial (Fin n) K ⧸ _root_.Ideal.span {r}) ⧸
        _root_.Ideal.span {a, b}),
      ∀ p, e (_root_.Ideal.Quotient.mk _ p) = _root_.Ideal.Quotient.mk _
        ((splitLast K n p).map (_root_.Ideal.Quotient.mk (_root_.Ideal.span {r}))) := by
  Define I : _root_.Ideal (MvPolynomial (Fin n) K) = _root_.Ideal.span {r}
  Define κ = splitLast K n
  Define J : _root_.Ideal (_root_.Polynomial (MvPolynomial (Fin n) K)) =
    _root_.Ideal.span {κ f₁, κ f₂}
  Note that (I.map _root_.Polynomial.C) ⊔ J =
      (_root_.Ideal.span {f₀, f₁, f₂}).map (κ : _ →+* _)
    := by
      simp only [I, J, κ]
      rw [_root_.Ideal.map_span, _root_.Ideal.map_span]
      simp only [Set.image_insert_eq, Set.image_singleton, RingHom.coe_coe, h₀,
        _root_.Ideal.span_insert]
  We claim that ∀ z : K,
      (_root_.Ideal.polynomialQuotientEquivQuotientPolynomial I).symm
        (_root_.Ideal.Quotient.mk (I.map _root_.Polynomial.C) (_root_.Polynomial.C (MvPolynomial.C z))) =
      _root_.Polynomial.C (_root_.Ideal.Quotient.mk I (MvPolynomial.C z))
    Let z ∈ K
    We have (_root_.Ideal.polynomialQuotientEquivQuotientPolynomial I).symm
        (_root_.Ideal.Quotient.mk (I.map _root_.Polynomial.C) (_root_.Polynomial.C (MvPolynomial.C z))) =
        _root_.Polynomial.C (_root_.Ideal.Quotient.mk I (MvPolynomial.C z)), as desired
      := by
        rw [_root_.Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk,
          _root_.Polynomial.map_C]
  Define ρ : (_root_.Polynomial (MvPolynomial (Fin n) K) ⧸ (I.map _root_.Polynomial.C)) ≃ₐ[K]
      _root_.Polynomial (MvPolynomial (Fin n) K ⧸ I) =
    AlgEquiv.ofRingEquiv (f := (_root_.Ideal.polynomialQuotientEquivQuotientPolynomial I).symm) this
  Note that ∀ p : _root_.Polynomial (MvPolynomial (Fin n) K),
      ρ (_root_.Ideal.Quotient.mkₐ K _ p) = p.map (_root_.Ideal.Quotient.mk I),
      and call this coefficients
    := _root_.Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk I
  By coefficients, _root_.Ideal.span {a, b} =
      (J.map (_root_.Ideal.Quotient.mkₐ K (I.map _root_.Polynomial.C))).map (ρ : _ →+* _)
    := by
      simp only [J, _root_.Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
        RingHom.coe_coe, coefficients, h₁, h₂, κ, I]
  Define e = (_root_.Ideal.quotientEquivAlg (_root_.Ideal.span {f₀, f₁, f₂}) _ κ
      ‹(I.map _root_.Polynomial.C) ⊔ J = (_root_.Ideal.span {f₀, f₁, f₂}).map κ›).trans
    ((DoubleQuot.quotQuotEquivQuotSupₐ K (I.map _root_.Polynomial.C) J).symm.trans
      (_root_.Ideal.quotientEquivAlg _ _ ρ this))
  We claim that ∀ p, e (_root_.Ideal.Quotient.mk _ p) = _root_.Ideal.Quotient.mk _
      ((splitLast K n p).map (_root_.Ideal.Quotient.mk I))
    Let p : MvPolynomial (Fin (n + 1)) K
    By coefficients, e (_root_.Ideal.Quotient.mk _ p) = _root_.Ideal.Quotient.mk _
        ((splitLast K n p).map (_root_.Ideal.Quotient.mk I)), as desired
      := by
        simp only [e, AlgEquiv.trans_apply, _root_.Ideal.quotientEquivAlg_mk]
        rw [← coefficients]
        exact rfl
  Note that ∀ p, e (_root_.Ideal.Quotient.mk _ p) = _root_.Ideal.Quotient.mk _
      ((splitLast K n p).map (_root_.Ideal.Quotient.mk I)), and call this action
    := this
  We claim that ∀ e' : (MvPolynomial (Fin (n + 1)) K ⧸ _root_.Ideal.span {f₀, f₁, f₂}) ≃ₐ[K]
      (_root_.Polynomial (MvPolynomial (Fin n) K ⧸ I) ⧸ _root_.Ideal.span {a, b}),
      (∀ p, e' (_root_.Ideal.Quotient.mk _ p) = _root_.Ideal.Quotient.mk _
        ((splitLast K n p).map (_root_.Ideal.Quotient.mk I))) → e' = e
    Let e' : (MvPolynomial (Fin (n + 1)) K ⧸ _root_.Ideal.span {f₀, f₁, f₂}) ≃ₐ[K]
      (_root_.Polynomial (MvPolynomial (Fin n) K ⧸ I) ⧸ _root_.Ideal.span {a, b})
    Suppose ∀ p, e' (_root_.Ideal.Quotient.mk _ p) = _root_.Ideal.Quotient.mk _
        ((splitLast K n p).map (_root_.Ideal.Quotient.mk I)), and call this specification
    By specification and action, ∀ p, e' (_root_.Ideal.Quotient.mk _ p) = e (_root_.Ideal.Quotient.mk _ p)
      := fun p ↦ by rw [specification p, action p]
    Then ∀ z, e' z = e z
      := _root_.Ideal.Quotient.mk_surjective.forall.mpr this
    Then e' = e, as desired
      := AlgEquiv.ext this
  By action, ∃! e : (MvPolynomial (Fin (n + 1)) K ⧸ _root_.Ideal.span {f₀, f₁, f₂}) ≃ₐ[K]
      (_root_.Polynomial (MvPolynomial (Fin n) K ⧸ _root_.Ideal.span {r}) ⧸
        _root_.Ideal.span {a, b}),
      ∀ p, e (_root_.Ideal.Quotient.mk _ p) = _root_.Ideal.Quotient.mk _
        ((splitLast K n p).map (_root_.Ideal.Quotient.mk (_root_.Ideal.span {r}))), as desired
    := ⟨e, action, this⟩

/-- Three specified polynomial images and inverse images determine a unique equivalence. -/
theorem mv_three_equiv_unique
    (f g : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K)
    (h₀ : g (f (MvPolynomial.X 0)) = MvPolynomial.X 0)
    (h₁ : g (f (MvPolynomial.X 1)) = MvPolynomial.X 1)
    (h₂ : g (f (MvPolynomial.X 2)) = MvPolynomial.X 2)
    (k₀ : f (g (MvPolynomial.X 0)) = MvPolynomial.X 0)
    (k₁ : f (g (MvPolynomial.X 1)) = MvPolynomial.X 1)
    (k₂ : f (g (MvPolynomial.X 2)) = MvPolynomial.X 2) :
    ∃! e : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K,
      e.toAlgHom = f ∧ e.symm.toAlgHom = g := by
  By h₀, h₁ and h₂, g (f (MvPolynomial.X 0)) = MvPolynomial.X 0 ∧
      (∀ i : Fin 2, g (f (MvPolynomial.X i.succ)) = MvPolynomial.X i.succ),
      and call this leftPremise
    := ⟨h₀, Fin.forall_fin_two.mpr ⟨h₁, h₂⟩⟩
  By leftPremise, ∀ i : Fin 3, g (f (MvPolynomial.X i)) = MvPolynomial.X i,
      and call this leftInverse
    := Fin.forall_fin_succ.mpr leftPremise
  By k₀, k₁ and k₂, f (g (MvPolynomial.X 0)) = MvPolynomial.X 0 ∧
      (∀ i : Fin 2, f (g (MvPolynomial.X i.succ)) = MvPolynomial.X i.succ),
      and call this rightPremise
    := ⟨k₀, Fin.forall_fin_two.mpr ⟨k₁, k₂⟩⟩
  By rightPremise, ∀ i : Fin 3, f (g (MvPolynomial.X i)) = MvPolynomial.X i,
      and call this rightInverse
    := Fin.forall_fin_succ.mpr rightPremise
  By leftInverse and rightInverse,
      ∃! e : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K,
        e.toAlgHom = f ∧ e.symm.toAlgHom = g, as desired
    := mv_equiv_unique f g leftInverse rightInverse

/-- A polynomial relation vanishing under a map gives its unique descended map. -/
theorem quotient_single_lift_unique (r : P) (f : P →ₐ[K] Q) (hr : f r = 0) :
    ∃! g : (P ⧸ _root_.Ideal.span {r}) →ₐ[K] Q,
      ∀ p, g (_root_.Ideal.Quotient.mk _ p) = f p := by
  By hr, ({r} : Set P) ⊆ RingHom.ker f.toRingHom
    := by simpa only [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using hr
  Then _root_.Ideal.span {r} ≤ RingHom.ker f.toRingHom
    := _root_.Ideal.span_le.mpr this
  Define g : (P ⧸ _root_.Ideal.span {r}) →ₐ[K] Q =
    _root_.Ideal.Quotient.liftₐ _ f (fun _ hp ↦ this hp)
  Note that ∀ p, g (_root_.Ideal.Quotient.mk _ p) = f p, and call this representatives
    := fun _ ↦ rfl
  We claim that ∀ g' : (P ⧸ _root_.Ideal.span {r}) →ₐ[K] Q,
      (∀ p, g' (_root_.Ideal.Quotient.mk _ p) = f p) → g' = g
    Let g' : (P ⧸ _root_.Ideal.span {r}) →ₐ[K] Q
    Suppose ∀ p, g' (_root_.Ideal.Quotient.mk _ p) = f p, and call this candidateImages
    By candidateImages and representatives, ∀ p,
        g' (_root_.Ideal.Quotient.mk _ p) = g (_root_.Ideal.Quotient.mk _ p)
      := fun p ↦ by rw [candidateImages p, representatives p]
    Then ∀ z : P ⧸ _root_.Ideal.span {r}, g' z = g z
      := _root_.Ideal.Quotient.mk_surjective.forall.mpr this
    Then g' = g, as desired
      := AlgHom.ext this
  By representatives, ∃! g : (P ⧸ _root_.Ideal.span {r}) →ₐ[K] Q,
      ∀ p, g (_root_.Ideal.Quotient.mk _ p) = f p, as desired
    := ⟨g, representatives, this⟩

/-- Inverse checks on a presented algebra's two generators and a polynomial's variable suffice. -/
theorem inverse_quotient_two_polynomial_unique (I : _root_.Ideal (MvPolynomial (Fin 2) K))
    (f : (MvPolynomial (Fin 2) K ⧸ I) →ₐ[K] _root_.Polynomial K)
    (g : _root_.Polynomial K →ₐ[K] (MvPolynomial (Fin 2) K ⧸ I))
    (h₀ : g (f (_root_.Ideal.Quotient.mk I (MvPolynomial.X 0))) =
      _root_.Ideal.Quotient.mk I (MvPolynomial.X 0))
    (h₁ : g (f (_root_.Ideal.Quotient.mk I (MvPolynomial.X 1))) =
      _root_.Ideal.Quotient.mk I (MvPolynomial.X 1))
    (h₂ : f (g _root_.Polynomial.X) = _root_.Polynomial.X) :
    ∃! e : (MvPolynomial (Fin 2) K ⧸ I) ≃ₐ[K] _root_.Polynomial K,
      e.toAlgHom = f ∧ e.symm.toAlgHom = g := by
  By h₂, f.comp g = AlgHom.id K (_root_.Polynomial K)
    := _root_.Polynomial.algHom_ext h₂
  By h₀ and h₁, ∀ i : Fin 2,
      g (f (_root_.Ideal.Quotient.mk I (MvPolynomial.X i))) =
        _root_.Ideal.Quotient.mk I (MvPolynomial.X i)
    := Fin.forall_fin_two.mpr ⟨h₀, h₁⟩
  Then g.comp f = AlgHom.id K (MvPolynomial (Fin 2) K ⧸ I)
    := quotient_mv_ext this
  Define e : (MvPolynomial (Fin 2) K ⧸ I) ≃ₐ[K] _root_.Polynomial K =
    AlgEquiv.ofAlgHom f g
      ‹f.comp g = AlgHom.id K (_root_.Polynomial K)›
      ‹g.comp f = AlgHom.id K (MvPolynomial (Fin 2) K ⧸ I)›
  Note that e.toAlgHom = f ∧ e.symm.toAlgHom = g, and call this images
    := ⟨rfl, rfl⟩
  We claim that ∀ e' : (MvPolynomial (Fin 2) K ⧸ I) ≃ₐ[K] _root_.Polynomial K,
      e'.toAlgHom = f ∧ e'.symm.toAlgHom = g → e' = e
    Let e' : (MvPolynomial (Fin 2) K ⧸ I) ≃ₐ[K] _root_.Polynomial K
    Suppose e'.toAlgHom = f ∧ e'.symm.toAlgHom = g, and call this candidateImages
    By candidateImages and images, e'.toAlgHom = e.toAlgHom
      := candidateImages.1.trans images.1.symm
    Then e' = e, as desired
      := AlgEquiv.coe_toAlgHom_injective this
  By images, ∃! e : (MvPolynomial (Fin 2) K ⧸ I) ≃ₐ[K] _root_.Polynomial K,
      e.toAlgHom = f ∧ e.symm.toAlgHom = g, as desired
    := ⟨e, images, this⟩

/-- Quotient relations vanish, with no choice of representatives. -/
theorem quotient_generator_zero {ι : Type*} (r : MvPolynomial ι K) :
    _root_.Ideal.Quotient.mk (_root_.Ideal.span {r}) r = 0 :=
  _root_.Ideal.Quotient.eq_zero_iff_mem.mpr (_root_.Ideal.subset_span (by simp))

/-- The coefficients and residue generators of a linear polynomial presentation satisfy its relation. -/
theorem quotient_two_linear_relation (h x y : K) :
    let I : _root_.Ideal (MvPolynomial (Fin 2) K) :=
      _root_.Ideal.span {MvPolynomial.C h * MvPolynomial.X 1 -
        MvPolynomial.C y * MvPolynomial.X 0 - MvPolynomial.C x}
    algebraMap K (MvPolynomial (Fin 2) K ⧸ I) h * _root_.Ideal.Quotient.mk I (MvPolynomial.X 1) -
      algebraMap K (MvPolynomial (Fin 2) K ⧸ I) y * _root_.Ideal.Quotient.mk I (MvPolynomial.X 0) =
      algebraMap K (MvPolynomial (Fin 2) K ⧸ I) x := by
  Define I : _root_.Ideal (MvPolynomial (Fin 2) K) =
    _root_.Ideal.span {MvPolynomial.C h ⋅ MvPolynomial.X 1 -
      MvPolynomial.C y ⋅ MvPolynomial.X 0 - MvPolynomial.C x}
  Note that _root_.Ideal.Quotient.mk I
      (MvPolynomial.C h ⋅ MvPolynomial.X 1 -
        MvPolynomial.C y ⋅ MvPolynomial.X 0 - MvPolynomial.C x) = 0
    := quotient_generator_zero _
  Then algebraMap K (MvPolynomial (Fin 2) K ⧸ I) h ⋅
      _root_.Ideal.Quotient.mk I (MvPolynomial.X 1) -
      algebraMap K (MvPolynomial (Fin 2) K ⧸ I) y ⋅
        _root_.Ideal.Quotient.mk I (MvPolynomial.X 0) =
      algebraMap K (MvPolynomial (Fin 2) K ⧸ I) x, as desired
    := by simpa only [map_sub, map_mul, quotient_coefficient, _root_.sub_eq_zero] using this

/-- Equality of algebra homomorphisms gives their pointwise action. -/
theorem equiv_apply_of_hom_eq (e : P ≃ₐ[K] Q) (f : P →ₐ[K] Q)
    (h : e.toAlgHom = f) (p : P) : e p = f p := congrArg (fun k : P →ₐ[K] Q ↦ k p) h

alias polynomial_map_add := _root_.Polynomial.map_add
alias polynomial_map_sub := _root_.Polynomial.map_sub
alias polynomial_map_mul := _root_.Polynomial.map_mul
alias polynomial_map_pow := _root_.Polynomial.map_pow
alias polynomial_map_constant := _root_.Polynomial.map_C
alias polynomial_map_variable := _root_.Polynomial.map_X
alias polynomial_map_ofNat := _root_.Polynomial.map_ofNat
alias one_times := _root_.one_mul
alias subtract_then_add := _root_.sub_add_cancel
alias add_then_subtract := _root_.add_sub_cancel_right
alias difference_self := _root_.sub_self
alias subtract_sum := _root_.sub_add_eq_sub_sub
alias subtract_difference := _root_.sub_add

end Presentations




section FinitePresentations

variable {K P Q : Type*}
Throughout, suppose K is a Mathlib commutative ring, P is a Mathlib commutative ring, Q is a Mathlib commutative ring, K makes P a Mathlib algebra, and K makes Q a Mathlib algebra.

/-- Vanishing on a set of relations gives the unique descended algebra map. -/
theorem quotient_lift_unique (r : Set P) (f : P →ₐ[K] Q) (hr : ∀ a ∈ r, f a = 0) :
    ∃! g : (P ⧸ _root_.Ideal.span r) →ₐ[K] Q,
      ∀ p, g (_root_.Ideal.Quotient.mk _ p) = f p := by
  By hr, r ⊆ RingHom.ker f.toRingHom
    := hr
  Then _root_.Ideal.span r ≤ RingHom.ker f.toRingHom
    := _root_.Ideal.span_le.mpr this
  Define g : (P ⧸ _root_.Ideal.span r) →ₐ[K] Q =
    _root_.Ideal.Quotient.liftₐ _ f (fun _ hp ↦ this hp)
  Note that ∀ p, g (_root_.Ideal.Quotient.mk _ p) = f p, and call this images
    := fun _ ↦ rfl
  We claim that ∀ g' : (P ⧸ _root_.Ideal.span r) →ₐ[K] Q,
      (∀ p, g' (_root_.Ideal.Quotient.mk _ p) = f p) → g' = g
    Let g' : (P ⧸ _root_.Ideal.span r) →ₐ[K] Q
    Suppose ∀ p, g' (_root_.Ideal.Quotient.mk _ p) = f p, and call this candidate
    By candidate and images, ∀ p, g' (_root_.Ideal.Quotient.mk _ p) = g (_root_.Ideal.Quotient.mk _ p)
      := fun p ↦ by rw [candidate p, images p]
    Then ∀ z, g' z = g z
      := _root_.Ideal.Quotient.mk_surjective.forall.mpr this
    Then g' = g, as desired
      := AlgHom.ext this
  By images, ∃! g : (P ⧸ _root_.Ideal.span r) →ₐ[K] Q,
      ∀ p, g (_root_.Ideal.Quotient.mk _ p) = f p, as desired
    := ⟨g, images, this⟩

/-- A pair of verified defining relations suffices for descent. -/
theorem quotient_pair_lift_unique (a b : P) (f : P →ₐ[K] Q)
    (ha : f a = 0) (hb : f b = 0) :
    ∃! g : (P ⧸ _root_.Ideal.span {a, b}) →ₐ[K] Q,
      ∀ p, g (_root_.Ideal.Quotient.mk _ p) = f p := by
  By ha and hb, ∀ r ∈ ({a, b} : Set P), f r = 0
    := by simpa using And.intro ha hb
  Then ∃! g : (P ⧸ _root_.Ideal.span {a, b}) →ₐ[K] Q,
      ∀ p, g (_root_.Ideal.Quotient.mk _ p) = f p, as desired
    := quotient_lift_unique _ f this

/-- Three verified defining relations suffice for descent. -/
theorem quotient_triple_lift_unique (a b c : P) (f : P →ₐ[K] Q)
    (ha : f a = 0) (hb : f b = 0) (hc : f c = 0) :
    ∃! g : (P ⧸ _root_.Ideal.span {a, b, c}) →ₐ[K] Q,
      ∀ p, g (_root_.Ideal.Quotient.mk _ p) = f p := by
  By ha, hb and hc, ∀ r ∈ ({a, b, c} : Set P), f r = 0
    := by simpa using And.intro ha (And.intro hb hc)
  Then ∃! g : (P ⧸ _root_.Ideal.span {a, b, c}) →ₐ[K] Q,
      ∀ p, g (_root_.Ideal.Quotient.mk _ p) = f p, as desired
    := quotient_lift_unique _ f this

/-- Two algebra maps with verified inverse composites specify a unique equivalence. -/
theorem inverse_maps_unique (f : P →ₐ[K] Q) (g : Q →ₐ[K] P)
    (hf : f.comp g = AlgHom.id K Q) (hg : g.comp f = AlgHom.id K P) :
    ∃! e : P ≃ₐ[K] Q, e.toAlgHom = f ∧ e.symm.toAlgHom = g := by
  Define e : P ≃ₐ[K] Q = AlgEquiv.ofAlgHom f g hf hg
  Note that e.toAlgHom = f ∧ e.symm.toAlgHom = g, and call this images
    := ⟨rfl, rfl⟩
  We claim that ∀ e' : P ≃ₐ[K] Q,
      e'.toAlgHom = f ∧ e'.symm.toAlgHom = g → e' = e
    Let e' : P ≃ₐ[K] Q
    Suppose e'.toAlgHom = f ∧ e'.symm.toAlgHom = g, and call this candidate
    By candidate and images, e'.toAlgHom = e.toAlgHom
      := candidate.1.trans images.1.symm
    Then e' = e, as desired
      := AlgEquiv.coe_toAlgHom_injective this
  By images, ∃! e : P ≃ₐ[K] Q, e.toAlgHom = f ∧ e.symm.toAlgHom = g, as desired
    := ⟨e, images, this⟩

/-- Relations in the generating set vanish in its quotient. -/
theorem quotient_relation_zero (r : Set P) (a : P) (ha : a ∈ r) :
    _root_.Ideal.Quotient.mk (_root_.Ideal.span r) a = 0 :=
  _root_.Ideal.Quotient.eq_zero_iff_mem.mpr (_root_.Ideal.subset_span ha)

/-- The generators of a two-generated ideal vanish in its quotient. -/
theorem quotient_pair_zero (a b : P) :
    _root_.Ideal.Quotient.mk (_root_.Ideal.span {a, b}) a = 0 ∧
    _root_.Ideal.Quotient.mk (_root_.Ideal.span {a, b}) b = 0 :=
  ⟨quotient_relation_zero _ _ (by simp), quotient_relation_zero _ _ (by simp)⟩

/-- The generators of a three-generated ideal vanish in its quotient. -/
theorem quotient_triple_zero (a b c : P) :
    _root_.Ideal.Quotient.mk (_root_.Ideal.span {a, b, c}) a = 0 ∧
    _root_.Ideal.Quotient.mk (_root_.Ideal.span {a, b, c}) b = 0 ∧
    _root_.Ideal.Quotient.mk (_root_.Ideal.span {a, b, c}) c = 0 :=
  ⟨quotient_relation_zero _ _ (by simp), quotient_relation_zero _ _ (by simp),
    quotient_relation_zero _ _ (by simp)⟩

alias hom_zero := _root_.map_zero
alias algebra_comp_apply := AlgHom.comp_apply
alias algebra_identity_apply := AlgHom.id_apply
alias mv_ext := MvPolynomial.algHom_ext
alias algebra_ext := AlgHom.ext
alias quotient_ext := _root_.Ideal.Quotient.algHom_ext
alias quotient_trivial_iff := _root_.Ideal.Quotient.subsingleton_iff
alias trivial_of_one_eq_zero := subsingleton_of_zero_eq_one
alias forall_two := Fin.forall_fin_two
alias forall_successor := Fin.forall_fin_succ
alias vector_three := Matrix.cons_val_three
alias vector_at_two := Matrix.cons_val_two
alias vector_head := Matrix.head_cons
alias vector_tail := Matrix.tail_cons
alias polynomial_equiv := _root_.Polynomial.mapAlgEquiv

/-- Universal properties over a coefficient algebra also work over its scalar ring. -/
theorem tower_mv_ext {ι : Type*}
    {f g : MvPolynomial ι P →ₐ[K] Q}
    (hc : ∀ a, f (MvPolynomial.C a) = g (MvPolynomial.C a))
    (hx : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g :=
  MvPolynomial.algHom_ext' (AlgHom.ext hc) hx

alias tower_variable := MvPolynomial.aevalTower_X
alias tower_coefficient := MvPolynomial.aevalTower_C
alias hom_pointwise := AlgHom.congr_fun
alias nonempty_map := Nonempty.map

/-- Existence of algebra equivalences is transitive, without choosing a distinguished map. -/
theorem equivalences_trans {T : Type*} [CommRing T] [Algebra K T]
    (h : Nonempty (P ≃ₐ[K] Q)) (k : Nonempty (Q ≃ₐ[K] T)) : Nonempty (P ≃ₐ[K] T) := by
  We consider the cases of h
  Case intro e
    We consider the cases of k
    Case intro f
      Define g = e.trans f
      Then Nonempty (P ≃ₐ[K] T), as desired
        := ⟨g⟩

/-- Scalar restriction supplies the coefficient map of a tower algebra. -/
noncomputable def tower_scalars {T : Type*} [CommRing T] [Algebra K T]
    [Algebra P T] [IsScalarTower K P T] : P →ₐ[K] T := IsScalarTower.toAlgHom K P T

/-- The coefficient map into a polynomial quotient sends a coefficient to its residue class. -/
theorem tower_scalars_quotient {ι : Type*} (I : _root_.Ideal (MvPolynomial ι P)) (a : P) :
    tower_scalars (K := K) (P := P) (T := MvPolynomial ι P ⧸ I) a =
      _root_.Ideal.Quotient.mk I (MvPolynomial.C a) :=
  (quotient_coefficient I a).symm

/-- Generator tests for a quotient of a polynomial algebra over a larger coefficient ring. -/
theorem inverse_tower_presentations_unique {ι κ : Type*}
    (I : _root_.Ideal (MvPolynomial ι P)) (J : _root_.Ideal (MvPolynomial κ K))
    (f : (MvPolynomial ι P ⧸ I) →ₐ[K] (MvPolynomial κ K ⧸ J))
    (g : (MvPolynomial κ K ⧸ J) →ₐ[K] (MvPolynomial ι P ⧸ I))
    (hc : ∀ a, g (f (algebraMap P (MvPolynomial ι P ⧸ I) a)) =
      algebraMap P (MvPolynomial ι P ⧸ I) a)
    (hf : ∀ i, g (f (_root_.Ideal.Quotient.mk I (MvPolynomial.X i))) =
      _root_.Ideal.Quotient.mk I (MvPolynomial.X i))
    (hg : ∀ i, f (g (_root_.Ideal.Quotient.mk J (MvPolynomial.X i))) =
      _root_.Ideal.Quotient.mk J (MvPolynomial.X i)) :
    ∃! e : (MvPolynomial ι P ⧸ I) ≃ₐ[K] (MvPolynomial κ K ⧸ J),
      e.toAlgHom = f ∧ e.symm.toAlgHom = g := by
  By hc and hf, (g.comp f).comp (_root_.Ideal.Quotient.mkₐ K I) =
      (AlgHom.id K _).comp (_root_.Ideal.Quotient.mkₐ K I)
    := tower_mv_ext hc hf
  Then g.comp f = AlgHom.id K _
    := _root_.Ideal.Quotient.algHom_ext K this
  By hg, f.comp g = AlgHom.id K _
    := quotient_mv_ext hg
  Then ∃! e : (MvPolynomial ι P ⧸ I) ≃ₐ[K] (MvPolynomial κ K ⧸ J),
      e.toAlgHom = f ∧ e.symm.toAlgHom = g, as desired
    := inverse_maps_unique f g this ‹g.comp f = AlgHom.id K _›

/-- Inverse checks on the generators of two presentations suffice. -/
theorem inverse_presentations_unique {ι κ : Type*}
    (I : _root_.Ideal (MvPolynomial ι K)) (J : _root_.Ideal (MvPolynomial κ K))
    (f : (MvPolynomial ι K ⧸ I) →ₐ[K] (MvPolynomial κ K ⧸ J))
    (g : (MvPolynomial κ K ⧸ J) →ₐ[K] (MvPolynomial ι K ⧸ I))
    (hf : ∀ i, g (f (_root_.Ideal.Quotient.mk I (MvPolynomial.X i))) =
      _root_.Ideal.Quotient.mk I (MvPolynomial.X i))
    (hg : ∀ i, f (g (_root_.Ideal.Quotient.mk J (MvPolynomial.X i))) =
      _root_.Ideal.Quotient.mk J (MvPolynomial.X i)) :
    ∃! e : (MvPolynomial ι K ⧸ I) ≃ₐ[K] (MvPolynomial κ K ⧸ J),
      e.toAlgHom = f ∧ e.symm.toAlgHom = g := by
  By hf, g.comp f = AlgHom.id K _
    := quotient_mv_ext hf
  By hg, f.comp g = AlgHom.id K _
    := quotient_mv_ext hg
  Then ∃! e : (MvPolynomial ι K ⧸ I) ≃ₐ[K] (MvPolynomial κ K ⧸ J),
      e.toAlgHom = f ∧ e.symm.toAlgHom = g, as desired
    := inverse_maps_unique f g this ‹g.comp f = AlgHom.id K _›

/-- A presentation and a free polynomial algebra have the same generator test. -/
theorem inverse_presentation_free_unique {ι κ : Type*}
    (I : _root_.Ideal (MvPolynomial ι K))
    (f : (MvPolynomial ι K ⧸ I) →ₐ[K] MvPolynomial κ K)
    (g : MvPolynomial κ K →ₐ[K] (MvPolynomial ι K ⧸ I))
    (hf : ∀ i, g (f (_root_.Ideal.Quotient.mk I (MvPolynomial.X i))) =
      _root_.Ideal.Quotient.mk I (MvPolynomial.X i))
    (hg : ∀ i, f (g (MvPolynomial.X i)) = MvPolynomial.X i) :
    ∃! e : (MvPolynomial ι K ⧸ I) ≃ₐ[K] MvPolynomial κ K,
      e.toAlgHom = f ∧ e.symm.toAlgHom = g := by
  By hf, g.comp f = AlgHom.id K _
    := quotient_mv_ext hf
  By hg, f.comp g = AlgHom.id K _
    := MvPolynomial.algHom_ext hg
  Then ∃! e : (MvPolynomial ι K ⧸ I) ≃ₐ[K] MvPolynomial κ K,
      e.toAlgHom = f ∧ e.symm.toAlgHom = g, as desired
    := inverse_maps_unique f g this ‹g.comp f = AlgHom.id K _›

/-- Polynomial extension of an algebra equivalence keeps the smaller scalar ring. -/
noncomputable def extend_polynomial (e : P ≃ₐ[K] Q) :
    _root_.Polynomial P ≃ₐ[K] _root_.Polynomial Q := _root_.Polynomial.mapAlgEquiv e

end FinitePresentations




section AdjoiningVariables

variable {K : Type*} {m n k ℓ : ℕ}
Throughout, suppose K is a Mathlib commutative ring.

/-- Inclusion of an initial block of variables. -/
def initialVariables (i : Fin m) (h : m ≤ n := by assumption) : Fin n := Fin.castLE h i

/-- Adjoining independent variables preserves a polynomial quotient presentation. -/
theorem adjoin_quotient_variables (f : MvPolynomial (Fin m) K)
    (he : Nonempty ((MvPolynomial (Fin m) K ⧸ Ideal.span {f}) ≃ₐ[K]
      MvPolynomial (Fin k) K)) (hn : m ≤ n) (hℓ : n - m + k = ℓ) :
    Nonempty ((MvPolynomial (Fin n) K ⧸ Ideal.span {MvPolynomial.rename ((fun i ↦ initialVariables i)) f})
      ≃ₐ[K] MvPolynomial (Fin ℓ) K) := by
  We consider the cases of he
  Case intro e
    Define a : Fin (n - m) ⊕ Fin m ≃ Fin n =
      (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn)))
    Define b : Fin (n - m) ⊕ Fin k ≃ Fin ℓ =
      finSumFinEquiv.trans (finCongr hℓ)
    Define σ : MvPolynomial (Fin n) K ≃ₐ[K]
        MvPolynomial (Fin (n - m)) (MvPolynomial (Fin m) K) =
      (MvPolynomial.renameEquiv K a.symm).trans (MvPolynomial.sumAlgEquiv K _ _)
    We claim that ∀ i, a (Sum.inr i) = initialVariables i
      Let i ∈ Fin m
      Then a (Sum.inr i) = initialVariables i, as desired
        := Fin.ext rfl
    Note that ∀ i, a (Sum.inr i) = initialVariables i, and call this inclusion
      := this
    We claim that ∀ i, σ (MvPolynomial.rename ((fun i ↦ initialVariables i)) (MvPolynomial.X i)) =
        MvPolynomial.C (MvPolynomial.X i)
      Let i ∈ Fin m
      By inclusion, a.symm (initialVariables i) = Sum.inr i
        := by rw [← inclusion, Equiv.symm_apply_apply]
      Hence σ (MvPolynomial.rename ((fun i ↦ initialVariables i)) (MvPolynomial.X i)) =
          MvPolynomial.C (MvPolynomial.X i), as desired
        := by simp only [σ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
            MvPolynomial.rename_X, this, MvPolynomial.sumAlgEquiv_X_inr]
    Then σ.toAlgHom.comp (MvPolynomial.rename ((fun i ↦ initialVariables i))) =
        IsScalarTower.toAlgHom K (MvPolynomial (Fin m) K) _
      := MvPolynomial.algHom_ext this
    Hence σ (MvPolynomial.rename ((fun i ↦ initialVariables i)) f) = MvPolynomial.C f,
        and call this coefficient
      := AlgHom.congr_fun this f
    Define principal = fun q : MvPolynomial (Fin (n - m)) (MvPolynomial (Fin m) K) ↦
      Ideal.span {q}
    Define J : Ideal (MvPolynomial (Fin (n - m)) (MvPolynomial (Fin m) K)) =
      (Ideal.span {f}).map MvPolynomial.C
    By coefficient, (σ : MvPolynomial (Fin n) K →+*
        MvPolynomial (Fin (n - m)) (MvPolynomial (Fin m) K))
        (MvPolynomial.rename ((fun i ↦ initialVariables i)) f) = MvPolynomial.C f,
        and call this ringCoefficient
      := coefficient
    By ringCoefficient, J = (Ideal.span {MvPolynomial.rename ((fun i ↦ initialVariables i)) f}).map
        (σ : _ →+* _)
       := by simpa only [J, principal, Ideal.map_span, Set.image_singleton] using
        congrArg principal ringCoefficient.symm
    Define q = Ideal.quotientEquivAlg _ J σ this
    Define t = ((MvPolynomial.quotientEquivQuotientMvPolynomial
      (σ := Fin (n - m)) (Ideal.span {f})).restrictScalars K).symm
    Define u = MvPolynomial.mapAlgEquiv (Fin (n - m)) e
    Define v = (MvPolynomial.sumAlgEquiv K (Fin (n - m)) (Fin k)).symm.trans
      (MvPolynomial.renameEquiv K b)
    Define result = q.trans (t.trans (u.trans v))
    Then Nonempty ((MvPolynomial (Fin n) K ⧸ Ideal.span {MvPolynomial.rename ((fun i ↦ initialVariables i)) f})
        ≃ₐ[K] MvPolynomial (Fin ℓ) K), as desired
      := ⟨result⟩

/-- An algebra isomorphic to a polynomial algebra in finitely many variables is smooth. -/
theorem smooth_of_polynomial_equiv {P : Type*} [CommRing P] [Algebra K P]
    (he : Nonempty (P ≃ₐ[K] MvPolynomial (Fin k) K)) : Algebra.Smooth K P := by
  We consider the cases of he
  Case intro e
    Note that Algebra.Smooth K (MvPolynomial (Fin k) K)
      := ⟨inferInstance, inferInstance⟩
    Then Algebra.Smooth K P, as desired
      := @Algebra.Smooth.of_equiv K _ _ _ _ _ _ _ this e.symm

end AdjoiningVariables



-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "the classes of Mathlib.Algebra.Algebra.Defs"
  classes in Mathlib.Algebra.Algebra.Defs
arta_plumbing "the classes of Mathlib.Algebra.Module.Defs"
  classes in Mathlib.Algebra.Module.Defs
arta_plumbing "Prop-valued instances"
  AlgEquiv.instAlgEquivClass, AlgEquivClass.toAlgHomClass, AlgHom.algHomClass,
  AlgHomClass.toRingHomClass, DistribMulActionSemiHomClass.toAddMonoidHomClass,
  Ideal.Quotient.isScalarTower, Ideal.instIsTwoSided_1, IsScalarTower.right,
  NonUnitalAlgSemiHomClass.toDistribMulActionSemiHomClass, NonUnitalAlgSemiHomClass.toMulHomClass,
  SemilinearMapClass.toAddHomClass
arta_plumbing "data that holds proofs"
  AddMonoidAlgebra.instMul, AlgEquiv.instFunLike, AlgEquiv.symm, AlgEquiv.toAlgHom, AlgEquiv.trans,
  AlgHom.funLike, Derivation.instAdd, Derivation.instFunLike, Derivation.instSMul,
  Derivation.instSub, Finsupp.instAdd, Ideal.Quotient.mk, Ideal.Quotient.mkₐ, Ideal.map, Ideal.span,
  MvPolynomial.C, MvPolynomial.X, MvPolynomial.aeval, MvPolynomial.pderiv, Polynomial.C,
  Polynomial.X, Polynomial.instAdd, Polynomial.instMul, Polynomial.instNatCast, Polynomial.instNeg,
  Polynomial.instOne, Polynomial.instSub, Polynomial.map, Submodule.instTop
-- END scope plumbing

end Arta.Almanac.Algebra
