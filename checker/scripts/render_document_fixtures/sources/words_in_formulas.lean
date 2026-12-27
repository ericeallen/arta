import ArtaReader

/-! Phrases, word formulas and notations in words, inside formulas. Their words are words, whatever their length, and
the letters that stand for a term are the only ones in italics. -/

namespace WordsInFormulas

namespace Signs

scoped notation:50 n:51 " is " "a " "positive " "number" => 0 < n
scoped notation "e" => (2 : Nat)

end Signs

arta_book

Definition 1.1 Double (double)
  Let n ∈ Nat
  n is a double iff ∃ k : Nat, n = k + k

Theorem 1.2 phraseInFormula
  Let a ∈ Nat
  Then a is a double ↔ a is a double
Proof
  Then a is a double ↔ a is a double, as desired
    := Iff.rfl

Theorem 1.3 phraseUnderQuantifier
  0 = 0 ∧ ∀ a : Nat, a is a double → a is a double
Proof
  Then 0 = 0 ∧ ∀ a : Nat, a is a double → a is a double, as desired
    := ⟨rfl, fun _ h ↦ h⟩

Theorem 1.4 wordFormulaInFormula
  Let a ∈ Nat
  Then a = a ∨ (there exists a unique b ∈ Nat such that b = a)
Proof
  Then a = a ∨ (there exists a unique b ∈ Nat such that b = a), as desired
    := Or.inl rfl

section
open scoped Signs

Theorem 1.5 notationInWords
  Let n ∈ Nat
  Then 0 < n ↔ n is a positive number
Proof
  Then 0 < n ↔ n is a positive number, as desired
    := Iff.rfl

Theorem 1.6 signOfOneLetter
  Let n ∈ Nat
  Then e + n = e + n
Proof
  Then e + n = e + n, as desired
    := rfl

end

end WordsInFormulas
