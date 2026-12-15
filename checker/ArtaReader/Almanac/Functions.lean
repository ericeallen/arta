import ArtaReader.Almanac.Sets
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

namespace Arta.Almanac.Functions

open Arta.Almanac.Sets

attribute [fills_proofs] Fin.cast

arta_chunk

export Function (Injective Surjective Bijective)

attribute [scoped phrase "f is injective"] Function.Injective
attribute [scoped phrase "f is surjective"] Function.Surjective
attribute [scoped phrase "f is a bijection"] Function.Bijective

/-- A composition of injective functions is injective. -/
Theorem injective_composition
  Let X be a set.
  Let Y be a set.
  Let Z be a set.
  Let f : Y → Z and g : X → Y.
  Suppose f is injective.
  Suppose g is injective.
  Then (f ∘ g) is injective.
Proof
  Because f is injective, (f ∘ g) is injective, since g is injective
    := (‹f is injective›).comp (‹g is injective›)



Theorem invFun_left
  Let X be a set.
  Let Y be a set.
  Let f : X → Y.
  Suppose Nonempty X and f is injective.
  Let x ∈ X.
  Then Function.invFun f (f x) = x.
Proof
  Then Function.invFun f (f x) = x, as desired
    := Function.leftInverse_invFun ‹Function.Injective f› x

Theorem subtype_injective
  Let X be a set.
  Let p : X → Prop.
  Then (Subtype.val : {x // p x} → X) is injective.
Proof
  Then (Subtype.val : {x // p x} → X) is injective, as desired
    := Subtype.val_injective



Theorem function_of_unique_representation
  Let A be a set.
  Let B be a set.
  Let C be a set.
  Let f : A → B.
  Suppose ∀ x, ∃! a, x = f a.
  Let g : A → C.
  Then ∃ T : B → C, ∀ a, T (f a) = g a.
Proof
  Choose r ∈ B → A such that ∀ x, x = f (r x)
    := Classical.axiomOfChoice (fun x ↦ ((‹∀ x, ∃! a, x = f a›) x).exists)
  We claim that (∀ a, r (f a) = a)
    Let a ∈ A
    Note that f a = f (r (f a))
      := ‹∀ x, x = f (r x)› (f a)
    Because ∀ x, ∃! a, x = f a, r (f a) = a
      := ((‹∀ x, ∃! a, x = f a›) (f a)).unique this rfl
  Take fun x ↦ g (r x)
  Let a ∈ A
  Then g (r (f a)) = g a, as desired
    := by rw [this a]

Theorem equal_two_variables
  Let X be a set.
  Let Y be a set.
  Let Z be a set.
  Let f, g : X → Y → Z.
  Suppose ∀ x y, f x y = g x y.
  Then f = g.
Proof
  We claim that (∀ x, f x = g x)
    Let x ∈ X
    Because ∀ x y, f x y = g x y, f x = g x
      := funext fun y ↦ (‹∀ x y, f x y = g x y›) x y
  Then f = g
    := funext this



/-- Choose from an explicitly stated nonempty type without a proof term in the formula. -/
noncomputable def choose_of_nonempty {X : Type*} (h : Nonempty X := by assumption) : X :=
  Classical.choice h

Theorem boolean_changed
  Let a, b ∈ Bool.
  Suppose a ≠ b.
  Then a = Bool.not b.
Proof
  We consider the cases of a
  Case false
    We consider the cases of b
    Case true
      Then false = Bool.not true, as desired
        := rfl
  Case true
    We consider the cases of b
    Case false
      Then true = Bool.not false, as desired
        := rfl

Theorem subtype_values_distinct
  Let X be a set.
  Let p : X → Prop and x, y : {a // p a}.
  Suppose x ≠ y.
  Then x.val ≠ y.val.
Proof
  Suppose x.val = y.val
  We have x = y
    := Subtype.ext ‹x.val = y.val›
  This is a contradiction



open Arta.Almanac.Logic

Theorem finite_function_heq
  Let X be a sort.
  Let n, m ∈ ℕ.
  Suppose n = m.
  Let f : Fin n → X and g : Fin m → X.
  Then HEq f g ↔ ∀ i, f i = g (Fin.cast (i := i)).
Proof
  Because n = m, HEq f g ↔ ∀ i, f i = g (Fin.cast (i := i)), as desired
    := _root_.Fin.heq_fun_iff (‹n = m›)

Theorem finite_function₂_heq
  Let X be a sort.
  Let n, m, n', m' ∈ ℕ.
  Suppose n = m.
  Suppose n' = m'.
  Let f : Fin n → Fin n' → X and g : Fin m → Fin m' → X.
  Then HEq f g ↔ ∀ i j, f i j = g (Fin.cast (i := i)) (Fin.cast (i := j)).
Proof
  Because n = m, HEq f g ↔ ∀ i j, f i j = g (Fin.cast (i := i)) (Fin.cast (i := j)), since n' = m'
    := _root_.Fin.heq_fun₂_iff (‹n = m›) (‹n' = m'›)

Theorem finite_cons_zero
  Let X be a sort.
  Let n ∈ ℕ.
  Let x ∈ X and f : Fin n → X.
  Then Fin.cons (α := fun _ ↦ X) x f 0 = x.
Proof
  Then Fin.cons (α := fun _ ↦ X) x f 0 = x, as desired
    := Fin.cons_zero (α := fun _ ↦ X) x f

Theorem finite_cons_successor
  Let X be a sort.
  Let n ∈ ℕ.
  Let x ∈ X and f : Fin n → X.
  Let i : Fin n.
  Then Fin.cons (α := fun _ ↦ X) x f i.succ = f i.
Proof
  Then Fin.cons (α := fun _ ↦ X) x f i.succ = f i, as desired
    := Fin.cons_succ (α := fun _ ↦ X) x f i



open Arta.Almanac.Sets

Theorem equivalence_inverse
  Let X be a set.
  Let Y be a set.
  Let e : X ≃ Y and x ∈ X.
  Then e.symm (e x) = x.
Proof
  The desired result follows from the definition of Equiv.symm
    := by rw [Equiv.symm]; exact e.left_inv x

section ConditionalApplication
Throughout, let X be a sort.
variable {P : Prop}
/-- Apply a function defined under a condition stated in the surrounding text. -/
abbrev apply_conditionally (f : P → X) (condition : P := by assumption) : X := f condition
end ConditionalApplication



section FunctionUpdates

variable {X Y : Type*} [DecidableEq X]

Theorem update_value
  Let f : X → Y and j ∈ X and y ∈ Y.
  Then Function.update f j y j = y.
Proof
  Then Function.update f j y j = y
    := Function.update_self j y f

Theorem update_other
  Let f : X → Y and j, k ∈ X and y ∈ Y.
  Suppose j ≠ k.
  Then Function.update f k y j = f j.
Proof
  Then Function.update f k y j = f j
    := Function.update_of_ne ‹j ≠ k› y f

Theorem update_unchanged
  Let f : X → Y and j ∈ X.
  Then Function.update f j (f j) = f.
Proof
  Then Function.update f j (f j) = f
    := Function.update_eq_self j f

Theorem update_commute
  Let f : X → Y and j, k ∈ X and x, y ∈ Y.
  Suppose j ≠ k.
  Then Function.update (Function.update f j x) k y = Function.update (Function.update f k y) j x.
Proof
  Then Function.update (Function.update f j x) k y = Function.update (Function.update f k y) j x
    := Function.update_comm ‹j ≠ k› x y f

end FunctionUpdates

-- bijections.

Theorem bijective_compose
  Let X be a set.
  Let Y be a set.
  Let Z be a set.
  Let f : X → Y and g : Y → Z.
  Suppose f is a bijection.
  Suppose g is a bijection.
  Then (g ∘ f) is a bijection.
Proof
  Then (g ∘ f) is a bijection
    := ‹Function.Bijective g›.comp ‹Function.Bijective f›

Theorem bijective_identity
  Let X be a set.
  Then (fun x : X ↦ x) is a bijection.
Proof
  Then (fun x : X ↦ x) is a bijection
    := Function.bijective_id



section Updates

Throughout, let X be a set.

Throughout, let Y be a set.

variable [DecidableEq X]

Theorem update_same
  Let f : X → Y and x ∈ X and y ∈ Y.
  Then Function.update f x y x = y.
Proof
  The desired result follows from the definition of Function.update
    := by simp only [Function.update, dite_true]

end Updates

section Factoring

Throughout, let X be a set.

Throughout, let Y be a set.

Throughout, let Z be a set.

Theorem factor_through
  Suppose Nonempty Z.
  Let f : X → Y and g : X → Z.
  Suppose g.FactorsThrough f.
  Then ∃ h : Y → Z, g = h ∘ f.
Proof
  Because g.FactorsThrough f, ∃ h : Y → Z, g = h ∘ f, as desired
    := (Function.factorsThrough_iff g).mp (‹g.FactorsThrough f›)

end Factoring

-- Universal quantification over a finite tabulation.

Theorem list_tabulated_forall
  Let X be a set.
  Let n ∈ ℕ and f : Fin n → X and P : X → Prop.
  Then (∀ x ∈ List.ofFn f, P x) ↔ ∀ i, P (f i).
Proof
  The desired result follows from the definition of List.ofFn
    := by simp only [List.ofFn]; exact (List.forall_mem_ofFn_iff (f := f) (P := P))



Theorem equivalence_equal
  Let X be a set.
  Let Y be a set.
  Let e : X ≃ Y and x, y ∈ X.
  Then e x = e y ↔ x = y.
Proof
  First suppose e x = e y
    We have x
        = e.symm (e x) using equivalence_inverse
          := (equivalence_inverse e x).symm
        = e.symm (e y), since e x = e y
          := congrArg e.symm ‹e x = e y›
        = y using equivalence_inverse
          := equivalence_inverse e y
  Conversely, suppose x = y
    Then e x = e y
      := congrArg e this

Theorem finite_one_forall
  Let P : Fin 1 → Prop.
  Then (∀ i, P i) ↔ P 0.
Proof
  We have ∀ i : Fin 1, i = 0
    := Fin.eq_zero
  Hence (∀ i, P i) ↔ P 0
    := ⟨fun h ↦ h 0, fun h i ↦ by rw [this i]; exact h⟩



theorem composition_update {I X Y : Type*} [DecidableEq I]
    (f : X → Y) (u : I → X) (k : I) (v : X) :
    (fun j ↦ f (Function.update u k v j)) = Function.update (fun j ↦ f (u j)) k (f v) := by
  We claim that ∀ j, f (Function.update u k v j) = Function.update (fun j ↦ f (u j)) k (f v) j
    Let j ∈ I
    We consider the cases of j = k
    Case j = k
      Substituting k for j
      The desired result follows from the definition of Function.update
        := by simp only [Function.update, dite_true]
    Case j ≠ k
      The desired result follows from the definition of Function.update
        := by simp only [Function.update, dite_eq_right ‹j ≠ k›]
  Hence (fun j ↦ f (Function.update u k v j)) = Function.update (fun j ↦ f (u j)) k (f v)
    := funext this

section DependentUpdates

variable {I : Type*} {X : I → Type*} [DecidableEq I]

Theorem update_at
  Let u : (i : I) → X i and k ∈ I and v ∈ X k.
  Then Function.update u k v k = v.
Proof
  The desired result follows from the definition of Function.update
    := by simp only [Function.update, dite_true]

Theorem update_elsewhere
  Let u : (i : I) → X i and k, j ∈ I and v ∈ X k.
  Suppose j ≠ k.
  Then Function.update u k v j = u j.
Proof
  The desired result follows from the definition of Function.update
    := by simp only [Function.update, dite_eq_right ‹j ≠ k›]

Theorem dependent_update_unchanged
  Let u : (i : I) → X i and k ∈ I.
  Then Function.update u k (u k) = u.
Proof
  We claim that ∀ j, Function.update u k (u k) j = u j
    Let j ∈ I
    We consider the cases of j = k
    Case j = k
      Substituting k for j
      The desired result follows from update_at
        := update_at (u := u) (k := k) (v := u k)
    Case j ≠ k
      The desired result follows from update_elsewhere
        := update_elsewhere (u := u) (k := k) (j := j) (v := u k) ‹j ≠ k›
  Hence Function.update u k (u k) = u
    := funext this

end DependentUpdates

theorem swap_composition {I X : Type*} [DecidableEq I] (u : I → X) (j k : I) :
    (fun i ↦ u (Equiv.swap j k i)) = Function.update (Function.update u j (u k)) k (u j) := by
  The desired result follows from the definitions of Equiv.swap and Function.update
    := by rw [Equiv.swap_comm j k]; exact Equiv.comp_swap_eq_update k j u

end Arta.Almanac.Functions
