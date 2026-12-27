import ArtaReader
import ArtaReader.Almanac.LeanLibrary.Nat

/-! Sentences that go on after a formula, with a word that the formula's own logic could be said by. The first
supposition of `suppositions` states two claims, and the third states one. -/

namespace ClaimsInASentence

arta_book

Theorem suppositions
  Let p, q, r, s, t : Prop
  Suppose p → q and r
  Suppose p → q /- why -/ and r
  Suppose p → q ∧ r
  Suppose p ∨ q, r ∨ s, and p → t
  Suppose p and q ∨ r
  Suppose p ↔ q and r
  Suppose ¬ p and q
  Suppose ¬ (p ∧ q) and r
  Suppose ¬ (p ∧ q)
  Suppose ∀ n : ℕ, n = n ∧ p and q
  Suppose ∃ n : ℕ, n = n ∧ p, and q
  Suppose p ∨ q
  Then p ∨ q
Proof
  Then p ∨ q, as desired
    := ‹p ∨ q›

Theorem clauses
  Let p, q, r : Prop
  Suppose if p ∨ q, then r
  Suppose if p → q, then r
  Suppose if ∃ n : ℕ, n = n ∧ p, then r
  Suppose for every n ∈ ℕ, p ∨ q
  Suppose for every n ∈ ℕ such that n = n ∨ p, q ∧ r
  Suppose for every n ∈ ℕ such that p → q, r
  Then there exists n ∈ ℕ such that n = n ∧ (p ∨ ¬ p)
Proof
  Then there exists n ∈ ℕ such that n = n ∧ (p ∨ ¬ p), as desired
    := ⟨0, rfl, Classical.em p⟩

Theorem cases
  Let p, q, r : Prop
  Suppose p ∧ q ∨ r
  Then r ∨ p ∧ q
Proof
  We consider the cases p ∧ q and r
    := ‹p ∧ q ∨ r›
  Case p ∧ q
    Then r ∨ p ∧ q, as desired
      := Or.inr this
  Case r
    Then r ∨ p ∧ q, as desired
      := Or.inl this

Theorem names
  Let p, q, r : Prop
  Suppose p ∧ (q ∨ r)
  Then q ∨ r
Proof
  We have p → q ∨ r, and call this arrow
    := fun _ ↦ ‹p ∧ (q ∨ r)›.2
  By arrow, q ∨ r, as desired
    := arrow ‹p ∧ (q ∨ r)›.1

/- A remark may go on after a claim too: where `∀ n : ℕ, n = n ∧ p` and we have `q`, it states two. -/

Theorem endings
  Let p : Prop
  Suppose ∀ n : ℕ, n = n ∧ p
  Then ∃ n : ℕ, n = n ∧ p
Proof
  Because ∀ n : ℕ, n = n ∧ p, we have p, and call this truth
    := (‹∀ n : ℕ, n = n ∧ p› 0).2
  Then ∃ n : ℕ, n = n ∧ p, as desired using truth
    := ⟨0, rfl, truth⟩

Theorem steps
  Let p, q, r : Prop
  Suppose p → q
  Suppose r
  Then p ↔ (p ∧ q) ∧ r
Proof
  Because p → q, p ↔ p ∧ q ∧ r, since r
                     := ⟨fun h ↦ ⟨h, ‹p → q› h, ‹r›⟩, And.left⟩
                   ↔ (p ∧ q) ∧ r, as desired
                     := and_assoc.symm

end ClaimsInASentence
