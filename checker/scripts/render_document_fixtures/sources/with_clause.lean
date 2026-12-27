import ArtaReader
import ArtaReader.Almanac.Sets

/-! The operations of a `with` clause. Lean's grammar reads the clause as one token, and what it holds is still
mathematics: an operation's definition is an equation, and `V` is a set, whether the clause is a statement by itself
or stands inside a larger formula. -/

namespace WithClause

arta_book

Definition 1.1 ChoosingSet (choosing set)
  A choosing set is a set V together with
    a choice, written u ⋄ v ∈ V, for u, v ∈ V,
  such that
    (one) ∀ x ∈ V, ∀ y ∈ V, x ⋄ y = x ∨ x ⋄ y = y

Theorem 1.2 alone
  Nat, with the choice u ⋄ v = u, is a choosing set
Proof
  Then Nat, with the choice u ⋄ v = u, is a choosing set, as desired
    := fun _ _ _ _ ↦ Or.inl rfl

Theorem 1.3 insideAFormula
  (Nat, with the choice u ⋄ v = u, is a choosing set) ∧ 0 = 0
Proof
  Then (Nat, with the choice u ⋄ v = u, is a choosing set) ∧ 0 = 0, as desired
    := ⟨fun _ _ _ _ ↦ Or.inl rfl, rfl⟩

Theorem 1.4 aSignOfItsOwn
  Int, with the choice u ⊞ v = u, is a choosing set
Proof
  Then Int, with the choice u ⊞ v = u, is a choosing set, as desired
    := fun _ _ _ _ ↦ Or.inl rfl

Theorem 1.5 takenFromASet
  Let V be a choosing set
  Let U ⊆ V
  Then (U, with the choice of V, is a choosing set) → U = U
Proof
  Then (U, with the choice of V, is a choosing set) → U = U, as desired
    := fun _ ↦ rfl

Theorem 1.6 inAChain
  True ↔ (Nat, with the choice u ⋄ v = u, is a choosing set) ∧ 0 = 0
Proof
  By 1.3, (Nat, with the choice u ⋄ v = u, is a choosing set) ∧ 0 = 0
    := insideAFormula
  Then True ↔ 0 = 0
              := by simp
            ↔ (Nat, with the choice u ⋄ v = u, is a choosing set) ∧ 0 = 0, as desired
              := iff_of_true rfl this

end WithClause
