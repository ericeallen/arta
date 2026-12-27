import ArtaReader.Almanac.RealOrComplex
import ArtaReader.Almanac.Sets
import ArtaReader.Almanac.RingIdentities

open Arta.Almanac.RealOrComplex Arta.Almanac.Field


namespace Corpus.LinearAlgebraAndSequences.Axler

arta_book

Definition 1.20 VectorSpace (vector space)
  Let F be ℝ or ℂ
  A vector space over F is a set V together with
    an addition, written u + v ∈ V, for u, v ∈ V, and
    a scalar multiplication, written a • v ∈ V, for a ∈ F and v ∈ V,
  such that
    (commutativity) for all u, v ∈ V, u + v = v + u;
    (associativity) for all u, v, w ∈ V, (u + v) + w = u + (v + w);
    (scalar associativity) for all a, b ∈ F and v ∈ V, (a ⋅ b) • v = a • (b • v);
    (additive identity) there is an element 0 ∈ V such that ∀ v : V, v + 0 = v;
    (additive inverse) for all v ∈ V, ∃ w : V, v + w = 0;
    (multiplicative identity) for all v ∈ V, (1 : F) • v = v;
    (distributivity over vectors) for all a ∈ F and u, v ∈ V, a • (u + v) = a • u + a • v;
    (distributivity over scalars) for all a, b ∈ F and v ∈ V, (a + b) • v = a • v + b • v

Throughout, let F be ℝ or ℂ
Throughout, let V be a vector space over F

Theorem 1.26 additive_identity_unique (unique additive identity)
  Let z ∈ V
  Suppose for all v ∈ V, v + z = v
  Then z = 0
Proof
  We have z = z + 0
                := (VectorSpace.additive_identity z).symm
            = 0 + z
                := VectorSpace.commutativity z 0
            = 0
                := ‹∀ v : V, v + z = v› 0

Theorem 1.27 additive_inverse_unique (unique additive inverse)
  For all v ∈ V, there is a unique w ∈ V such that v + w = 0
Proof of existence
  Let v ∈ V
  Choose w ∈ V such that v + w = 0
    := VectorSpace.additive_inverse v
  Take w
  Then v + w = 0, as desired
    := ‹v + w = 0›
Proof of uniqueness
  Let v ∈ V
  Let w, w' ∈ V
  Suppose v + w = 0
  Suppose v + w' = 0
  We have w = w + 0
                := (VectorSpace.additive_identity w).symm
            = w + (v + w')
                := by rw [‹v + w' = 0›]
            = (w + v) + w'
                := (VectorSpace.associativity w v w').symm
            = 0 + w'
                := by rw [VectorSpace.commutativity (F := F) w v, ‹v + w = 0›]
            = w'
                := by rw [VectorSpace.commutativity (F := F) 0 w', VectorSpace.additive_identity]

Definition 1.28 neg (−v)
  Let v ∈ V
  Define -v to be the unique u ∈ V such that v + u = 0
Proof of existence and uniqueness
  By 1.27, there is a unique u ∈ V such that v + u = 0, as desired
    := additive_inverse_unique v

Definition 1.28(b) sub (w − v)
  Let v, w ∈ V
  Define w - v = w + -v

Theorem inverse_equation
  For all v ∈ V, v + -v = 0
Proof
  Let v ∈ V
  By 1.28, v + -v = 0, as desired
    := neg_spec v

Theorem sub_eq_zero
  Let u, v ∈ V
  Then u - v = 0 ↔ u = v
Proof
  First suppose u - v = 0
    We have -v + u = 0
      := by rw [VectorSpace.commutativity, ← sub]; exact this
    We have -v + v = 0
      := by rw [VectorSpace.commutativity]; exact inverse_equation v
    By 1.27, u = v, as desired
      := by rw [(additive_inverse_unique (-v)).choose_spec.2 u ‹-v + u = 0›,
        ← (additive_inverse_unique (-v)).choose_spec.2 v this]
  Conversely, suppose u = v
    Then u - v = 0, as desired
      := by rw [this]; exact inverse_equation v

Theorem 1.30 zero_smul (the number 0 times a vector)
  For all v ∈ V, 0 • v = 0
Proof
  Let v ∈ V
  We have 0 • v = (0 + 0) • v
                    := by rw [ScalarField.additive_identity]
                = 0 • v + 0 • v
                    := VectorSpace.distributivity_over_scalars 0 0 v
  Adding (-(0 • v)) to both sides of the equation above gives
      0 • v + -(0 • v) = (0 • v + 0 • v) + -(0 • v)
    := this
  Hence 0 = 0 • v, as desired
    := by rw [inverse_equation, VectorSpace.associativity, inverse_equation, VectorSpace.additive_identity] at this; exact this

Theorem 1.31 smul_zero (a number times the vector 0)
  For all a ∈ F, a • (0 : V) = 0
Proof
  Let a ∈ F
  We have a • (0 : V) = a • (0 + 0)
                         := by rw [VectorSpace.additive_identity]
                      = a • 0 + a • 0
                         := VectorSpace.distributivity_over_vectors a 0 0
  Adding (-(a • 0)) to both sides of the equation above gives
      a • (0 : V) + -(a • 0) = (a • 0 + a • 0) + -(a • 0)
    := this
  Hence 0 = a • (0 : V), as desired
    := by rw [inverse_equation, VectorSpace.associativity, inverse_equation, VectorSpace.additive_identity] at this; exact this

Theorem 1.32 neg_one_smul (the number −1 times a vector)
  For all v ∈ V, (-1) • v = -v
Proof
  Let v ∈ V
  We have v + (-1) • v = 1 • v + (-1) • v
                           := by rw [VectorSpace.multiplicative_identity]
                       = (1 + -1) • v
                           := (VectorSpace.distributivity_over_scalars 1 (-1) v).symm
                       = 0 • v
                           := by norm_num
                       = 0
                           := zero_smul v
  By 1.28, (-1) • v = -v, as desired
    := neg_unique v _ this

Definition 1.33 Subspace (subspace)
  Let U ⊆ V
  U is a subspace of V iff
    U, with the additive identity, addition and scalar multiplication of V, is a vector space over F

Theorem 1.34 subspace_conditions (conditions for a subspace)
  Let U ⊆ V
  Then U is a subspace of V iff
    (additive identity) 0 ∈ U;
    (closed under addition) for all u ∈ U and w ∈ U, u + w ∈ U;
    (closed under scalar multiplication) for all a ∈ F and u ∈ U, a • u ∈ U
Proof
  First suppose U is a subspace of V
    By 1.33, (additive identity)–(closed under scalar multiplication) hold, as desired
      := by rw [Subspace] at this; exact ⟨this.2.2.1, this.1, this.2.1⟩
  Conversely, suppose (additive identity)–(closed under scalar multiplication) hold
    We claim that for all u ∈ U, -u ∈ U
      Let u ∈ U
      By 1.32 and (closed under scalar multiplication), -u ∈ U
        := by rw [← neg_one_smul u]; exact ‹0 ∈ U ∧ (∀ u ∈ U, ∀ w ∈ U, u + w ∈ U) ∧ ∀ a : F, ∀ u ∈ U, a • u ∈ U›.2.2 (-1) u ‹u ∈ U›
    Hence ∀ u ∈ U, ∃ w ∈ U, u + w = 0
      := fun u hu ↦ ⟨-u, this u hu, neg_spec u⟩
    Thus U is a subspace of V, as desired
      := ⟨‹0 ∈ U ∧ (∀ u ∈ U, ∀ w ∈ U, u + w ∈ U) ∧ ∀ a : F, ∀ u ∈ U, a • u ∈ U›.2.1, ‹0 ∈ U ∧ (∀ u ∈ U, ∀ w ∈ U, u + w ∈ U) ∧ ∀ a : F, ∀ u ∈ U, a • u ∈ U›.2.2, ‹0 ∈ U ∧ (∀ u ∈ U, ∀ w ∈ U, u + w ∈ U) ∧ ∀ a : F, ∀ u ∈ U, a • u ∈ U›.1, fun u _ v _ ↦ VectorSpace.commutativity u v,
          fun u _ v _ w _ ↦ VectorSpace.associativity u v w,
          fun a b v _ ↦ VectorSpace.scalar_associativity a b v,
          fun v _ ↦ VectorSpace.additive_identity v, this,
          fun v _ ↦ VectorSpace.multiplicative_identity v,
          fun a u _ v _ ↦ VectorSpace.distributivity_over_vectors a u v,
          fun a b v _ ↦ VectorSpace.distributivity_over_scalars a b v⟩

end Corpus.LinearAlgebraAndSequences.Axler
