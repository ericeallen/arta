import ArtaReader.Almanac.Logic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Basic

attribute [premise_name "the forward inclusion" 0] Set.Subset.antisymm
attribute [premise_name "the reverse inclusion" 1] Set.Subset.antisymm
attribute [premise_name "the other direction" 0 as other_direction] Set.Subset.antisymm
attribute [premise_name "the other direction" 1 as other_direction] Set.Subset.antisymm
attribute [premise_name "the opposite direction" 0 as other_direction] Set.Subset.antisymm
attribute [premise_name "the opposite direction" 1 as other_direction] Set.Subset.antisymm
attribute [premise_name "the inclusion in the other direction" 0 as other_direction] Set.Subset.antisymm
attribute [premise_name "the inclusion in the other direction" 1 as other_direction] Set.Subset.antisymm
attribute [premise_name "the inclusion in the opposite direction" 0 as other_direction] Set.Subset.antisymm
attribute [premise_name "the inclusion in the opposite direction" 1 as other_direction] Set.Subset.antisymm

namespace Arta.Almanac.Sets

-- A nested alias lets clients hide this phrase without shadowing type-level Nonempty.
namespace Predicate
export Set (Nonempty)
end Predicate

arta_chunk

export Set (Nonempty Finite)

-- Negated relations use the same interpretation and instances as their positive forms.
notation:50 a:51 " ⊈ " b:51 => ¬ (a ⊆ b)
binder_predicate x " ⊈ " y:term => `($x ⊈ $y)
notation:50 a:51 " ⊄ " b:51 => ¬ (a ⊂ b)
binder_predicate x " ⊄ " y:term => `($x ⊄ $y)
notation:50 a:51 " ⊉ " b:51 => ¬ (a ⊇ b)
binder_predicate x " ⊉ " y:term => `($x ⊉ $y)
notation:50 a:51 " ⊅ " b:51 => ¬ (a ⊃ b)
binder_predicate x " ⊅ " y:term => `($x ⊅ $y)
-- These too are read before their variable is bound: the latest macro is tried first.
attribute [macro Lean.«termSatisfies_binder_pred%__»] Bounds.readPredicateBefore

attribute [scoped phrase "s is nonempty"] Set.Nonempty
attribute [scoped phrase "s is finite"] Set.Finite

/-- Two sets are disjoint when they share no element. -/
Definition disjoint_sets
  Let X be a set
  Let A, B ⊆ X
  A is disjoint from B iff Disjoint A B

/-- Every proper subset is a subset. -/
Theorem subset_of_proper_subset
  Let X be a set
  Let A, B ⊆ X
  Suppose A ⊂ B
  Then A ⊆ B
Proof
  Because A ⊂ B, A ⊆ B, as desired
    := ‹A ⊂ B›.1

/-- A proper subset is a subset unequal to the containing set. -/
Theorem proper_subset_iff_subset_ne
  Let X be a set
  Let A, B ⊆ X
  Then A ⊂ B ↔ A ⊆ B ∧ A ≠ B
Proof
  Then A ⊂ B ↔ A ⊆ B ∧ A ≠ B, as desired
    := Set.ssubset_iff_subset_ne

/-- A proper subset has an inclusion with no reverse inclusion. -/
Theorem proper_subset_iff_subset_not_subset
  Let X be a set
  Let A, B ⊆ X
  Then A ⊂ B ↔ A ⊆ B ∧ ¬ B ⊆ A
Proof
  By definition, A ⊂ B ↔ A ⊆ B ∧ ¬ B ⊆ A, as desired
    := Iff.rfl

/-- A proper subset omits an element of the containing set. -/
Theorem exists_of_proper_subset
  Let X be a set
  Let A, B ⊆ X
  Suppose A ⊂ B
  Then there exists x ∈ B such that x ∉ A
Proof
  Because A ⊂ B, there exists x ∈ B such that x ∉ A, as desired
    := Set.exists_of_ssubset ‹A ⊂ B›

/-- A proper subset of a subset is a proper subset of the containing set. -/
Theorem proper_subset_of_proper_subset_of_subset
  Let X be a set
  Let A, B, C ⊆ X
  Suppose A ⊂ B and B ⊆ C
  Then A ⊂ C
Proof
  Then A ⊂ C, as desired
    := Set.ssubset_of_ssubset_of_subset ‹A ⊂ B› ‹B ⊆ C›

/-- A subset of a proper subset is a proper subset of the containing set. -/
Theorem proper_subset_of_subset_of_proper_subset
  Let X be a set
  Let A, B, C ⊆ X
  Suppose A ⊆ B and B ⊂ C
  Then A ⊂ C
Proof
  Then A ⊂ C, as desired
    := Set.ssubset_of_subset_of_ssubset ‹A ⊆ B› ‹B ⊂ C›

/-- Every proper superset is a superset. -/
Theorem superset_of_proper_superset
  Let X be a set
  Let A, B ⊆ X
  Suppose A ⊃ B
  Then A ⊇ B
Proof
  Because A ⊃ B, A ⊇ B, as desired
    := ‹A ⊃ B›.1

/-- A proper superset is a superset unequal to the contained set. -/
Theorem proper_superset_iff_superset_ne
  Let X be a set
  Let A, B ⊆ X
  Then A ⊃ B ↔ A ⊇ B ∧ A ≠ B
Proof
  Then A ⊃ B ↔ A ⊇ B ∧ A ≠ B, as desired
    := lt_iff_le_and_ne' (a := A) (b := B)

/-- A proper superset has an inclusion with no reverse inclusion. -/
Theorem proper_superset_iff_superset_not_superset
  Let X be a set
  Let A, B ⊆ X
  Then A ⊃ B ↔ A ⊇ B ∧ ¬ B ⊇ A
Proof
  By definition, A ⊃ B ↔ A ⊇ B ∧ ¬ B ⊇ A, as desired
    := Iff.rfl

/-- A proper superset contains an element omitted by the smaller set. -/
Theorem exists_of_proper_superset
  Let X be a set
  Let A, B ⊆ X
  Suppose A ⊃ B
  Then there exists x ∈ A such that x ∉ B
Proof
  Because A ⊃ B, there exists x ∈ A such that x ∉ B, as desired
    := Set.exists_of_ssubset ‹A ⊃ B›

/-- A proper superset of a superset is a proper superset of the contained set. -/
Theorem proper_superset_of_proper_superset_of_superset
  Let X be a set
  Let A, B, C ⊆ X
  Suppose A ⊃ B and B ⊇ C
  Then A ⊃ C
Proof
  Then A ⊃ C, as desired
    := Set.ssubset_of_subset_of_ssubset ‹B ⊇ C› ‹A ⊃ B›

/-- A superset of a proper superset is a proper superset of the contained set. -/
Theorem proper_superset_of_superset_of_proper_superset
  Let X be a set
  Let A, B, C ⊆ X
  Suppose A ⊇ B and B ⊃ C
  Then A ⊃ C
Proof
  Then A ⊃ C, as desired
    := Set.ssubset_of_ssubset_of_subset ‹B ⊃ C› ‹A ⊇ B›

Theorem subset_reflexive
  Let X be a set
  Let A ⊆ X
  Then A ⊆ A
Proof
  Then A ⊆ A, as desired
    := Set.Subset.refl A

/-- A type has no elements when any putative element yields a contradiction. -/
abbrev HasNoElements (X : Type*) : Prop := ∀ _ : X, False

attribute [scoped phrase "X has no elements"] HasNoElements

/-- A type with no elements is empty. -/
Theorem empty_of_no_element
  Let X be a set
  Suppose X has no elements
  Then IsEmpty X
Proof
  Because X has no elements, IsEmpty X, as desired
    := ⟨(‹X has no elements›)⟩



Theorem equal_singleton
  Let X be a set
  Let S ⊆ X and a ∈ X
  Then S = {a} ↔ a ∈ S ∧ ∀ x ∈ S, x = a
Proof
  Then S = {a} ↔ a ∈ S ∧ ∀ x ∈ S, x = a, as desired
    := Set.eq_singleton_iff_unique_mem



Theorem subset_antisymm
  Let X be a set
  Let A, B ⊆ X
  Suppose A ⊆ B
  Suppose B ⊆ A
  Then A = B
Proof
  Because A ⊆ B, A = B, since B ⊆ A
    := Set.Subset.antisymm (‹A ⊆ B›) (‹B ⊆ A›)

Theorem eq_univ_of_forall
  Let X be a set
  Let A ⊆ X
  Suppose ∀ x, x ∈ A
  Then A = Set.univ
Proof
  Because ∀ x, x ∈ A, A = Set.univ, as desired
    := Set.eq_univ_of_forall (‹∀ x, x ∈ A›)



Theorem equal_of_membership
  Let X be a set
  Let A, B ⊆ X
  Suppose ∀ x, x ∈ A ↔ x ∈ B
  Then A = B
Proof
  Because ∀ x, x ∈ A ↔ x ∈ B, A = B, as desired
    := Set.ext (‹∀ x, x ∈ A ↔ x ∈ B›)

Theorem equal_of_membership_eq
  Let X be a set
  Let A, B ⊆ X
  Suppose ∀ x, (x ∈ A) = (x ∈ B)
  Then A = B
Proof
  It suffices to show that ∀ x, x ∈ A ↔ x ∈ B
    := equal_of_membership
  Let x ∈ X
  We have (x ∈ A) = (x ∈ B)
    := ‹∀ x, (x ∈ A) = (x ∈ B)› x
  Thus x ∈ A ↔ x ∈ B, as desired
    := eq_iff_iff.mp this



Theorem nonempty_iff_ne_empty
  Let X be a set
  Let S ⊆ X
  Then S is nonempty ↔ S ≠ ∅
Proof
  Then S is nonempty ↔ S ≠ ∅
    := Set.nonempty_iff_ne_empty

-- Mathlib reads `⊂` on sets as `LT.lt`, inherited from this instance.
-- Admit the datum by name only: its stored proofs remain unavailable for extraction.
arta_plumbing "proper-subset notation on sets" Set.instBooleanAlgebra

-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "the classes of Mathlib.Data.Fintype.Defs"
  classes in Mathlib.Data.Fintype.Defs
arta_plumbing "the classes of Mathlib.Basic.FunLike.Basic"
  classes in Mathlib.Basic.FunLike.Basic
arta_plumbing "the classes of Mathlib.Basic.FunLike.Equiv"
  classes in Mathlib.Basic.FunLike.Equiv
arta_plumbing "the classes of Mathlib.Basic.SetLike.Basic"
  classes in Mathlib.Basic.SetLike.Basic
arta_plumbing "the classes of Mathlib.Order.BoundedOrder.Basic"
  classes in Mathlib.Order.BoundedOrder.Basic
arta_plumbing "the classes of Mathlib.Order.Defs.LinearOrder"
  classes in Mathlib.Order.Defs.LinearOrder
arta_plumbing "the classes of Mathlib.Order.Defs.PartialOrder"
  classes in Mathlib.Order.Defs.PartialOrder
arta_plumbing "the classes of Mathlib.Order.Heyting.Basic"
  classes in Mathlib.Order.Heyting.Basic
arta_plumbing "the classes of Mathlib.Order.Defs.Lattice"
  classes in Mathlib.Order.Defs.Lattice
arta_plumbing "Prop-valued instances"
  Finite.of_fintype, instIsEmptyFalse, instIsPreorder_mathlib, instReflLe,
  List.instNeZeroNatLengthCons, Nat.instAtLeastTwoHAddOfNat, Nat.instNontrivial, One.instNonempty,
  Subtype.finite
arta_plumbing "data that holds proofs"
  Equiv.prodComm, Equiv.refl, Equiv.sigmaEquivProd, Equiv.swap, Equiv.symm, Equiv.toEmbedding,
  Equiv.trans, Equiv.uniqueProd, EquivLike.toFunLike, Fin.instUnique, Fin.revPerm, Fin.succAbove,
  Finset.equivFin, Finset.erase, Finset.filter, Finset.image, Finset.inhabitedFinset,
  Finset.instEmptyCollection, Finset.instInsert, Finset.instMax, Finset.instSDiff,
  Finset.instSingleton, Finset.map, Finset.range, Finset.univ, Fintype.equivFinOfCardEq,
  Function.instFunLikeEmbedding, finCongr, instFunLikeOrderIso, instTransLE, instTransLELT
arta_plumbing "decision procedures"
  Finset.decidableDisjoint, Finset.decidableEq, Finset.decidableMem, Finset.decidableNonempty,
  Fintype.decidableExistsFintype, Fintype.decidableForallFintype, Fintype.decidableInjectiveFintype,
  Fintype.decidablePiFintype
arta_plumbing "sources of proofs taken out of data" sources
  Equiv.instEquivLike, EquivLike.toFunLike
-- END scope plumbing

end Arta.Almanac.Sets
