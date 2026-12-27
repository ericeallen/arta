import ArtaReader

/-! Phrases, word formulas and notations in words, inside formulas. Their words are words, whatever their length, and
the letters that stand for a term are the only ones in italics. -/

namespace WordsInFormulas

namespace Signs

scoped notation:50 n:51 " is " "a " "positive " "number" => 0 < n
scoped notation "e" => (2 : Nat)
scoped notation "every " "number " "satisfies " P => ∀ _ : Nat, P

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

Theorem 1.7 severalVariables
  (∀ m n : Nat, m = n → n = m) ∧ ∃ m n : Nat, m = n
Proof
  Then (∀ m n : Nat, m = n → n = m) ∧ ∃ m n : Nat, m = n, as desired
    := ⟨fun _ _ h ↦ h.symm, 0, 0, rfl⟩

Theorem 1.8 severalVariablesWithoutAType
  (∀ m n, Nat.succ m = Nat.succ n → m = n) ∧ ∃ m n, Nat.succ m = n
Proof
  Then (∀ m n, Nat.succ m = Nat.succ n → m = n) ∧ ∃ m n, Nat.succ m = n, as desired
    := ⟨fun _ _ h ↦ Nat.succ.inj h, 0, 1, rfl⟩

Theorem 1.9 severalVariablesInParentheses
  (∀ (m n : Nat) (k : Nat), m = n → m + k = n + k) ∧ ∃ (m n : Nat) (k : Nat), m + n = k
Proof
  Then (∀ (m n : Nat) (k : Nat), m = n → m + k = n + k) ∧ ∃ (m n : Nat) (k : Nat), m + n = k, as desired
    := ⟨fun _ _ k h ↦ congrArg (fun i ↦ i + k) h, 0, 0, 0, rfl⟩

Theorem 1.10 quantifierBeforeIff
  (0 = 0 ∧ ∀ a : Nat, a = a) ↔ 1 = 1
Proof
  Then (0 = 0 ∧ ∀ a : Nat, a = a) ↔ 1 = 1, as desired
    := ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩

Theorem 1.11 negationBeforeAnd
  Let n ∈ Nat
  Suppose ¬ (n = 0 ↔ n = 1)
  Then ¬ (n = 0 ↔ n = 1) ∧ n = n
Proof
  Then ¬ (n = 0 ↔ n = 1) ∧ n = n, as desired
    := ⟨‹¬ (n = 0 ↔ n = 1)›, rfl⟩

Theorem 1.12 negationBeforeARelation
  Let n ∈ Nat
  Suppose ¬ (n = 0 ∧ n = 1)
  Then ¬ (n = 0 ∧ n = 1) ↔ 1 = 1
Proof
  Then ¬ (n = 0 ∧ n = 1) ↔ 0 = 0
                           := iff_of_true ‹¬ (n = 0 ∧ n = 1)› rfl
                         ↔ 1 = 1, as desired
                           := iff_of_true rfl rfl

Theorem 1.13 severalFunctions
  (∀ f g : Nat → Nat, f = g → g = f) ∧ ∃ (n : Nat) (f g : Nat → Nat), f n = g n + 0
Proof
  Then (∀ f g : Nat → Nat, f = g → g = f) ∧ ∃ (n : Nat) (f g : Nat → Nat), f n = g n + 0, as desired
    := ⟨fun _ _ h ↦ h.symm, 0, id, id, rfl⟩

Theorem 1.14 noneOfSeveralVariables
  Suppose ¬ ∃ m n : Nat, m + n = n
  Then ¬ ∃ m n : Nat, m + n = n
Proof
  Then ¬ ∃ m n : Nat, m + n = n, as desired
    := ‹¬ ∃ m n : Nat, m + n = n›

section
open scoped Signs

Theorem 1.15 aNotationThatEndsInAClaim
  (0 = 0 ∧ every number satisfies 1 = 1) ↔ 1 = 1
Proof
  Then (0 = 0 ∧ every number satisfies 1 = 1) ↔ 1 = 1, as desired
    := ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩

end

Theorem 1.16 aFamilyOfFunctions
  ∃ F : ∀ m : Nat, Fin (m + 1) → Nat, ∀ m : Nat, ∀ i : Fin (m + 1), F m i = m
Proof
  Then ∃ F : ∀ m : Nat, Fin (m + 1) → Nat, ∀ m : Nat, ∀ i : Fin (m + 1), F m i = m, as desired
    := ⟨fun m _ ↦ m, fun _ _ ↦ rfl⟩

Definition 1.17 Family
  Define family : ∀ m : Nat, Fin (m + 1) → Nat by family m i = m

end WordsInFormulas
