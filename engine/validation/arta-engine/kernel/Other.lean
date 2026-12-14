namespace KernelTest

theorem first : True := True.intro
def AuxPred (_x : Nat) : Prop := True
theorem localClaim (x : Nat) (h : AuxPred x) : AuxPred x := h
theorem middle : True := id first
theorem outline : True := middle
theorem second : 3 + 5 = 8 := rfl
def flag := false
theorem mentionsFlag : flag = flag := rfl

theorem sentenceOne (n : Nat) : n = n := rfl
theorem sentenceTwo (n : Nat) (_b : Bool) : n = n := sentenceOne n
theorem assembled (n : Nat) (b : Bool) : n = n := sentenceTwo n b
theorem alternate (n : Nat) (_b : Bool) : n = n := rfl
theorem stableSentence (p : Prop) (h : p) : p := h
theorem stableAssembly (p : Prop) (h : p) : p := h

end KernelTest
