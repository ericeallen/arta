import ArtaReader.ControlTexts

/-! What the certified check finds open behind a proof (`Arta.Certify.Admissions`): a `sorry` of its own,
the open results that it rests on, and those with which a definition computes. Last, what the validator says of
an open reason for a unique object. -/

open Lean Elab Command Meta Arta.Certify

/-- What is open behind a theorem. -/
structure Open where
  /-- It has a `sorry` of its own. -/
  own : Bool := false
  /-- The other declarations that have one. -/
  results : Array Name := #[]
  /-- Those with which the check of the theorem's text would compute. -/
  computing : Array Name := #[]
  deriving BEq, Repr

/-- Checks that the module finds `expected` behind `theorem_`, and the same behind its proof under the
name of another. -/
def expect (theorem_ : Name) (expected : Open) : CommandElabM Unit := liftTermElabM do
  let .thmInfo info ← getConstInfo theorem_ | throwError "{theorem_} is not a theorem"
  let { own, results } ← Admissions.ofProof theorem_ info.type info.value
  let computing := (← Admissions.computedWith info.type info.value).map (·.name)
  let found : Open := { own, results := results.map (·.name), computing }
  unless found == expected do throwError "{theorem_}: found {repr found}"
  unless results.all (·.module?.isNone) do throwError "{theorem_}: takes this file for another"
  let borrowed ← Admissions.ofProof ``Eq.symm info.type info.value
  unless found == {} || borrowed.own || !borrowed.results.isEmpty do throwError "{theorem_}: trusts a name"

/-! A message names each file once, and as it is on the disk, though Lean writes the module `«Part-1»`. -/

run_cmd
  let early := some `Book.«Part-1».Early
  let shown := Admissions.describe #[{ name := `Early.last, module? := early }, { name := `Here.next, module? := none },
    { name := `Early.later, module? := early }]
  unless shown == "Early.last, Early.later (Book/Part-1/Early.lean); Here.next (this file)" do
    throwError "a message says {shown}"

namespace AdmissionControls

set_option warn.sorry false

theorem finished : 1 = 1 := rfl
theorem later (n : Nat) : 0 + n = n := sorry
theorem another : 2 = 2 := by sorry
theorem middle (n : Nat) : 0 + n = n := later n

run_cmd
  expect ``finished {}
  expect ``later { own := true }
  expect ``another { own := true }
  expect ``middle { results := #[``later] }

/-! Every open result is named, once, however the proof comes to it, and beside a `sorry` of its own. -/

theorem all : 0 + 1 = 1 ∧ 0 + 2 = 2 ∧ 2 = 2 := ⟨middle 1, later 2, another⟩
theorem all_and_own : 0 + 1 = 1 ∧ 3 = 3 := ⟨middle 1, sorry⟩

run_cmd
  expect ``all { results := #[``another, ``later] }
  expect ``all_and_own { own := true, results := #[``later] }

/-! A lemma that Lean makes for a declaration is part of it. Lean records no place in the file for one. -/

set_option linter.auxLemma false

run_cmd liftTermElabM do
  let type ← mkEq (mkNatLit 4) (mkNatLit 4)
  let value ← mkSorry type false
  addDecl <| .thmDecl { name := `AdmissionControls.parted._proof_1, levelParams := [], type, value }
theorem parted : 4 = 4 := parted._proof_1
theorem cites_parted : 4 = 4 := parted

run_cmd
  expect ``parted { own := true }
  expect ``cites_parted { results := #[``parted] }

/-! An author may name a result so. It is not part of another then, and its own name is told: also where nothing has the
name before the dot. -/

theorem numbered : 5 = 5 := rfl
theorem numbered.proof_1 : 6 = 6 := sorry
theorem numbered.proof_2 : 6 = 6 := numbered.proof_1
theorem proof_1 : 7 = 7 := sorry
theorem proof_2 : 8 = 8 := sorry
theorem cites_numbered : 6 = 6 ∧ 7 = 7 ∧ 8 = 8 := ⟨numbered.proof_2, proof_1, proof_2⟩

run_cmd
  expect ``numbered.proof_1 { own := true }
  expect ``numbered.proof_2 { results := #[``numbered.proof_1] }
  expect ``cites_numbered { results := #[``proof_1, ``proof_2, ``numbered.proof_1] }

/-! A definition that computes with a `sorry` cannot be unfolded, however far behind the proof it is. -/

def unknown : Nat := sorry
def later_still : Nat := unknown + 1
theorem of_unknown : unknown = unknown := rfl
theorem of_later_still : later_still = later_still := rfl
instance guess : Inhabited Nat := ⟨sorry⟩
theorem of_guess : @default Nat guess = @default Nat guess := rfl
theorem unknown_is_small : unknown < 5 := sorry
theorem cites_unknown : unknown < 5 := unknown_is_small
def meaningless : Prop := sorry
theorem of_meaningless : meaningless → meaningless := id

run_cmd
  expect ``of_unknown { results := #[``unknown], computing := #[``unknown] }
  expect ``of_later_still { results := #[``unknown], computing := #[``unknown] }
  expect ``of_guess { results := #[``guess], computing := #[``guess] }
  expect ``cites_unknown { results := #[``unknown, ``unknown_is_small], computing := #[``unknown] }
  expect ``of_meaningless { results := #[``meaningless], computing := #[``meaningless] }

/-! One that only holds an open proof can. -/

def pair : { n : Nat // 0 + n = n } := ⟨3, later 3⟩
def gap : { n : Nat // 0 + n = n } := ⟨3, sorry⟩
theorem of_pair : pair.val = 3 := rfl
theorem of_gap : gap.val = 3 := rfl
instance seven : Decidable (0 + 7 = 7) := isTrue (later 7)
theorem of_seven : @decide (0 + 7 = 7) seven = true := rfl
class Small (n : Nat) : Prop where
  small : n < 5
instance three_small : Small 3 := ⟨sorry⟩
theorem of_three_small : 3 < 5 := Small.small
def halves (n : Nat) : Nat := if n < 2 then 0 else 1 + halves (n / 2)
  termination_by n
  decreasing_by sorry
theorem of_halves : halves = halves := rfl
theorem one_double (n : Nat) : ∃ m : Nat, m = n + n := sorry
noncomputable def double (n : Nat) : Nat := Classical.choose (one_double n)
theorem of_double : double = double := rfl

run_cmd
  expect ``of_pair { results := #[``later] }
  expect ``of_gap { results := #[``gap] }
  expect ``of_seven { results := #[``later] }
  expect ``of_three_small { results := #[``three_small] }
  expect ``of_halves { results := #[``halves] }
  expect ``of_double { results := #[``one_double] }

/-! What nothing unfolds hides its value, but not its type. -/

opaque sealed : Nat := sorry
theorem of_sealed : sealed = sealed := rfl
opaque sealed_type : Fin (unknown + 1)
theorem of_sealed_type : sealed_type = sealed_type := rfl

run_cmd
  expect ``of_sealed { results := #[``sealed] }
  expect ``of_sealed_type { results := #[``unknown], computing := #[``unknown] }

/-! A structure is known only as far as the types of its fields. -/

structure Bounded where
  number : Nat
  small : number < unknown
theorem of_bounded (b : Bounded) : b.number = b.number := rfl

run_cmd
  expect ``of_bounded { results := #[``unknown], computing := #[``unknown] }

/-! The validator judges the reason for a unique object by itself. A cited result may be open there too, but only
if the proof that Lean recorded rests on an open result as well: else nothing would refuse the file for it. -/

theorem twice (n : ℕ) : ∃ k, k = n + n ∧ ∀ j, j = n + n → j = k := ⟨_, rfl, fun _ h => h⟩
theorem twice_open (n : ℕ) : ∃ k, k = n + n ∧ ∀ j, j = n + n → j = k := sorry

#walks "a unique object by an open result"
Theorem by_open
  Let n ∈ ℕ
  Then ∃ m : ℕ, m = n + n
Proof
  Define k to be the unique k ∈ ℕ such that k = n + n
    := twice_open n
  Then ∃ m : ℕ, m = n + n, as desired
    := ⟨k, ‹k = n + n›⟩

#refuses_reread "an open reason where Lean recorded a finished one" saying "it uses nonstandard axioms"
Theorem by_open
  Let n ∈ ℕ
  Then ∃ m : ℕ, m = n + n
Proof
  Define k to be the unique k ∈ ℕ such that k = n + n
    := twice n
  Then ∃ m : ℕ, m = n + n, as desired
    := ⟨k, ‹k = n + n›⟩
#read_as
Theorem by_open
  Let n ∈ ℕ
  Then ∃ m : ℕ, m = n + n
Proof
  Define k to be the unique k ∈ ℕ such that k = n + n
    := twice_open n
  Then ∃ m : ℕ, m = n + n, as desired
    := ⟨k, ‹k = n + n›⟩

end AdmissionControls
