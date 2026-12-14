namespace KernelTest

axiom witness : True
axiom otherWitness : True
axiom helperWitness : True
axiom groupWitness : True

theorem first : True := True.intro
def AuxPred (x : Nat) : Prop := x = 0
theorem localClaim (x : Nat) (h : AuxPred x) : AuxPred x := h
theorem middle : True := first
theorem outline : True := middle
theorem second : 3 + 4 = 7 := rfl
def flag := true
theorem mentionsFlag : flag = flag := rfl

theorem sentenceOne (n : Nat) (_unused : Bool) : n = n := rfl
theorem sentenceTwo (n : Nat) (b : Bool) : n = n := sentenceOne n b
theorem assembled (n : Nat) (b : Bool) : n = n := sentenceTwo n b
theorem alternate (n : Nat) (_b : Bool) : n = n := rfl
theorem stableSentence (p : Prop) (h : p) : p := h
theorem stableAssembly (p : Prop) (h : p) : p := stableSentence p h

theorem naturalLiterals :
    [Nat.zero, Nat.succ 3, Nat.pred 3, Nat.add 6 3, Nat.sub 6 3, Nat.mul 6 3, Nat.pow 6 3,
      Nat.div 6 3, Nat.mod 6 3, Nat.gcd 6 3, Nat.land 6 3, Nat.lor 6 3, Nat.xor 6 3,
      Nat.shiftLeft 6 3, Nat.shiftRight 6 3, Nat.bitwise Bool.and 6 3] =
    [0, 4, 2, 9, 3, 18, 216, 2, 0, 3, 2, 7, 5, 48, 0, 2] := by
  rw [show Nat.bitwise Bool.and = Nat.land from rfl]
  rfl

theorem comparisons : (Nat.beq 6 3, Nat.ble 3 6) = (false, true) := rfl

theorem unicodeLiteral : "Aλ" = String.ofList [Char.ofNat 65, Char.ofNat 955] := rfl

-- Closed, well-typed control bodies for the operation checks.
def keep (x : Nat) := x
def left (x _ : Nat) := x
def yes (_ _ : Nat) := true
def pick (_ : Bool → Bool → Bool) (x _ : Nat) := x
def noChars : List Char := []
def zero : Nat := Nat.zero

end KernelTest
