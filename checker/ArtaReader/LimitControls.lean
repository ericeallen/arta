import ArtaReader
import ArtaReader.Almanac.LeanLibrary.Nat
import ArtaReader.Certify.Certify
import Mathlib.Data.Set.Defs

/-!
# What a check says where a search of Lean's stopped

Lean's own `catch` passes a bare limit on, but a search for an instance puts the limit in an error of its own, as
does Arta where it says what it cannot tell. A check that catches such an error and goes on has taken "stopped" for
"no". Each control here reads something that rests on a search that no budget ends, and has to end without an answer.
`caught-errors.tsv` names the catches, and says of each other one what a limit does there.
-/

namespace Arta.LimitControls

open Lean Meta Elab Term Command

-- `[Endless 0]` below has no variable.
set_option linter.concreteInstances false

/-- What a search that no budget ends looks for: each of its instances asks for the next. The loop is closed only
after the declarations that rest on it, whose linters would search too. -/
class Endless (n : Nat) : Prop

/-- A type whose zero is behind the search, and so is the junk value of a division by it. -/
structure Wrapped where
  value : Nat

instance : Div Wrapped := ⟨fun a _ => a⟩
instance [Endless 0] : Zero Wrapped := ⟨⟨0⟩⟩

/-- The same, with an empty value that no search guards. -/
structure Emptied where
  value : Nat

instance [Endless 0] : Zero Emptied := ⟨⟨0⟩⟩
instance : EmptyCollection Emptied := ⟨⟨1⟩⟩

/-- A type into which the naturals go by a cast that respects sums, which only the search shows. -/
structure Cast where
  value : Nat

instance : NatCast Cast := ⟨fun n => ⟨n⟩⟩
instance : Add Cast := ⟨fun a b => ⟨a.value + b.value⟩⟩

@[push_cast, norm_cast] theorem cast_add [Endless 0] (a b : Nat) : ((a + b : Nat) : Cast) = a + b := rfl

theorem quotient (a b : Wrapped) : a / b = a / b := rfl
theorem by_itself (a : Wrapped) : a / a = a := rfl

def one : Wrapped := ⟨1⟩

/-- A rule with a premise of a class that only the search shows. -/
theorem both {p q : Prop} [Zero Wrapped] (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

/-- A value found for the type that is wanted, which is a type only by the search. -/
class Chosen (α : Type 1) where
  value : α

instance [Endless 0] : Chosen Type := ⟨Nat⟩

def chosen {α : Type 1} [Chosen α] : α := Chosen.value

/-- What stands for a type only by the search. -/
structure Coll where

instance [Endless 0] : CoeSort Coll Type := ⟨fun _ => Nat⟩

def coll : Coll := ⟨⟩

/-- A type that a class gives. -/
class Carrier (n : Nat) where
  carrier : Type

/-- The same with a sum, which only the search shows to be one. -/
class Summed (n : Nat) extends Carrier n where
  add : carrier → carrier → carrier

instance (n : Nat) [summed : Summed n] : Add (@Carrier.carrier n summed.toCarrier) := ⟨summed.add⟩
instance [Endless 0] : Summed 0 := { carrier := Nat, add := Nat.add }

/-- A cited result whose proof only the search finds. -/
class Discharged : Prop

theorem discharge [Endless 0] : Discharged := ⟨⟩
attribute [instance] discharge

mutual
/-- Two types whose rules take turns. The zero of this one is behind the search, and that of the second is not. -/
inductive Front : Type
  | base : Front
  | before : Back → Front
inductive Back : Type
  | origin : Back
  | after : Front → Back
end

instance [Endless 0] : Zero Front := ⟨.base⟩
instance : Zero Back := ⟨.origin⟩

/-- A type in the naturals by a map that two theorems show to be an embedding, the second only by the search. -/
structure Kept where
  value : Nat

instance : Coe Kept Nat := ⟨Kept.value⟩

Definition embedding
  Let X, Y : Type
  Let f : X → Y
  X is an embedding of Y via f iff Function.Injective f

theorem kept_embeds : Kept is an embedding of Nat via Kept.value :=
  show Function.Injective Kept.value from fun ⟨_⟩ ⟨_⟩ h => congrArg Kept.mk h

theorem kept_embeds_again [Zero Wrapped] : Kept is an embedding of Nat via Kept.value := kept_embeds

arta_identification embedding

/-- A part of the naturals, which is a set only by the search, and a type without it. -/
structure Part where
  holds : Nat → Prop

instance : CoeSort Part Type := ⟨fun _ => Nat⟩
instance [Endless 0] : Coe Part (Set Nat) := ⟨fun part => {n | part.holds n}⟩

def nothing : Part := ⟨fun _ => False⟩

def Part.beyond (part : Part) (n : Nat) : Part := ⟨fun m => n < m ∧ part.holds m⟩

def HasMember (s : Set Nat) : Prop := ∃ n, n ∈ s

/-- What stands for a set, and for a type only by the search. -/
structure Family where

instance [Endless 0] : CoeSort Family Type := ⟨fun _ => Nat⟩
instance : Coe Family (Set Nat) := ⟨fun _ => ∅⟩

def family : Family := ⟨⟩

def evens : Set Nat := {n | n % 2 = 0}

/-- What stands for the set of all numbers, and has inclusions of its own by the search. -/
structure Area where

instance : Coe Area (Set Nat) := ⟨fun _ => Set.univ⟩
instance [Endless 0] : HasSubset Area := ⟨fun _ _ => False⟩

/-- What stands for a type and for an area. -/
structure Region where

instance : CoeSort Region Type := ⟨fun _ => Nat⟩
instance : Coe Region Area := ⟨fun _ => ⟨⟩⟩

/-- What a convention applies to a number, and Lean only by the search. -/
structure Factor where
  value : Nat

instance [Endless 0] : CoeFun Factor (fun _ => Nat → Nat) := ⟨fun f n => f.value + n⟩

def Factor.times (f : Factor) (n : Nat) : Nat := f.value * n

arta_application Factor.times "multiplication by a factor"

/-- What two conventions apply to a number, the second only by the search. -/
structure Rate where
  value : Nat

/-- A value that a search finds. -/
class Offset (n : Nat) where
  value : Nat

instance [Endless 0] : Offset 0 := ⟨0⟩

def Rate.times (r : Rate) (n : Nat) : Nat := r.value * n
def Rate.plus [Offset 0] (r : Rate) (n : Nat) : Nat := r.value + n

arta_application Rate.times "multiplication by a rate"
arta_application Rate.plus "addition of a rate"

/-- What a number stands for only by the search. -/
structure Speed where
  value : Nat

instance [Endless 0] : Coe Nat Speed := ⟨Speed.mk⟩

/-- What two conventions apply to a number, the second to it as a speed. -/
structure Motor where
  value : Nat

def Motor.times (m : Motor) (n : Nat) : Nat := m.value * n
def Motor.at (m : Motor) (s : Speed) : Nat := m.value + s.value

arta_application Motor.times "multiplication by a motor"
arta_application Motor.at "the power at a speed"

/-- What Lean applies to a number for a part, and a convention for a set. -/
structure Layout where

instance : CoeFun Layout (fun _ => Nat → Part) := ⟨fun _ _ => nothing⟩

def Layout.whole (_ : Layout) (_ : Nat) : Set Nat := Set.univ

arta_application Layout.whole "the whole set of a layout"

/-- What is a set only by the search, and no type. -/
structure Sketch where

instance [Endless 0] : Coe Sketch (Set Nat) := ⟨fun _ => ∅⟩

/-- What two conventions apply to a number, the first for a set and the second for a sketch. -/
structure Outline where

def Outline.whole (_ : Outline) (_ : Nat) : Set Nat := Set.univ
def Outline.sketch (_ : Outline) (_ : Nat) : Sketch := ⟨⟩

arta_application Outline.whole "the whole set of an outline"
arta_application Outline.sketch "the sketch of an outline"

/-- A number that Lean coerces, whose sums are behind the search, and what a convention applies a function to. -/
structure Boxed where
  value : Nat

instance : Coe Boxed Nat := ⟨Boxed.value⟩
instance [Endless 0] : Add Boxed := ⟨fun a _ => a⟩

def onBoxed (f : Nat → Nat) (b : Boxed) : Nat := f (b.value + 1)

arta_application onBoxed "functions of boxed numbers"

/-- A type that acts on itself, whose product is behind the search. -/
structure Scaled where
  value : Nat

instance [Endless 0] : Mul Scaled := ⟨fun a b => ⟨a.value * b.value⟩⟩
instance : HSMul Scaled Scaled Scaled := ⟨fun _ b => b⟩

/-- A type for each number, whose zero is behind the search for the first of them. -/
structure Layer (n : Nat) where
  value : Nat
  deriving DecidableEq

instance [Endless 0] : Zero (Layer 0) := ⟨⟨0⟩⟩
instance {n : Nat} : Zero (Layer (n + 1)) := ⟨⟨0⟩⟩

def level : (n : Nat) → Layer n → Nat
  | 0, w => if w.value = 0 then 1 else 2
  | _ + 1, w => if w = 0 then 3 else 4

/-- What each number is, as only the search shows. -/
class Marked (n : Nat) : Prop

instance (n : Nat) [Endless 0] : Marked n := ⟨⟩

/-- `x`. A reading that is only tried logs two errors here, as Lean does for a term that it had postponed: one of the
text's own, and then the limit. -/
elab "tried " x:term:max : term => do
  unless (← read).errToSorry do
    logError "this is no number"
    logError (ResourceLimit.heartbeats.tagMessage m!"the search stopped")
  elabTerm x none

instance {n : Nat} [Endless (n + 1)] : Endless n := ⟨⟩

/-- Fail the file unless `read` stops at the limit of the search in it. -/
def mustStop {α : Type} (what : String) (read : CommandElabM α) : CommandElabM Unit := do
  let why ← try discard read; pure "gives an answer" catch error =>
    if Unanswered.ofMessage? error.toMessageData matches some (.limit _) then return
    pure s!"ends in {← error.toMessageData.toString}"
  logError m!"LIMIT_CONTROL_FAILED: where a search stops, {what} {why}"

/-- The reader has to stop at `text`, where it can log the limit as well as throw it. -/
elab "#reader_stops " what:str text:command : command => do
  let before ← modifyGet fun state => (state.messages, { state with messages := {} })
  let said ← try
      withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) do elabCommand text
      pure (← get).messages.toList
    finally modify ({ · with messages := before })
  mustStop what.getString do
    if let some error := said.find? (·.severity == .error) then throwError error.data

-- A program reads why there is no answer by the word that another writes.
#guard [Unanswered.limit .memory, .unknownStep, .fault].all fun why => (fromJson? (toJson why)).toOption == some why

/-! ## The junk-value check -/

run_cmd do
  let found ← liftTermElabM (junkValueFindings #[``quotient])
  unless found.map (·.unanswered?) matches #[some (Unanswered.limit _)] do
    logError m!"LIMIT_CONTROL_FAILED: a division whose zero the search did not reach is {found.map (·.messageData)}"

run_cmd mustStop "the test of a type for a zero" <| liftTermElabM do
  Junk.hasInstance ``Zero (mkConst ``Wrapped)

run_cmd mustStop "the test of a convention's equation" <| liftTermElabM do
  let convention : Junk.Convention :=
    { name := "total division", operation := "division", carrier? := none, case := "x1 = x1"
      equation := ``by_itself, module := .anonymous }
  Junk.isDefiningEquation convention (← getConstInfo ``by_itself).type

run_cmd mustStop "a formula with its casts moved" <| liftTermElabM do
  Junk.castNormalized (← elabType (← `(∀ a b : Nat, ((a : Cast) + b) = ((a + b : Nat) : Cast))))

/-! ## The degenerate witness -/

run_cmd mustStop "the check for a degenerate witness" <| liftTermElabM do
  junkWitnesses? (← elabType (← `(∃ w : Wrapped, w = w)))

-- Another witness still shows the fault.
run_cmd do
  let found ← liftTermElabM do junkWitnesses? (← elabType (← `(∃ w : Emptied, w = w)))
  unless found == some #["∅"] do logError m!"LIMIT_CONTROL_FAILED: a degenerate witness is lost: {found}"

/-! ## A sentence's words -/

/-- Ask `read`, a question of a tactic's, in a proof of `True`. -/
def inProof {α : Type} (read : Tactic.TacticM α) : TermElabM Unit := do
  let goal ← mkFreshExprMVar (mkConst ``True)
  discard <| Tactic.run goal.mvarId! do discard read

run_cmd mustStop "whether a domain is a type" <| liftTermElabM do elaboratesToType (← `((0 : Wrapped)))

run_cmd mustStop "whether a domain that is no term is a type" <| liftTermElabM do elaboratesToType (← `(chosen))

-- Lean postpones this search, and only logs that it stopped.
run_cmd mustStop "whether a `Let` names a proposition" <| liftTermElabM <| inProof do isProposition (← `(0 = one))

run_cmd mustStop "the type of what an application's head takes a field of" <| liftTermElabM do
  Justification.resolveHead? (← `((0 : Wrapped).value))

run_cmd mustStop "whether an application's head is an eliminator" <| liftTermElabM do
  Justification.resolve (← `((0 : Wrapped).value fun x => x))

run_cmd mustStop "whether an ellipsis's index is a natural number" <| liftTermElabM <| withoutErrToSorry do
  elabTerm (← `(1 + ⋯ + (0 : Wrapped).value)) none

run_cmd mustStop "the premise that a phrase names" <| liftTermElabM do
  let entry : PremiseNames.Declaration := { rule := ``both, words := ["the", "rest"], premise := 1, kind := .goal }
  PremiseNames.remainingPremise? #[entry] (← elabType (← `(True ∧ True)))

/-! ## What a formula says -/

#reader_stops "a name where a set is wanted"
Theorem a_member_of_nothing
  HasMember nothing
Proof
  Then HasMember nothing, as desired
    := ⟨0, trivial⟩

#reader_stops "an application where a set is wanted"
Theorem a_member_beyond
  HasMember (nothing.beyond 3)
Proof
  Then HasMember (nothing.beyond 3), as desired
    := ⟨0, trivial⟩

section
local instance [Endless 0] : Membership Nat Type := ⟨fun _ _ => False⟩

#reader_stops "membership in what is a type"
Theorem three_in_nat
  3 ∈ Nat
Proof
  Then 3 ∈ Nat, as desired
    := trivial
end

#reader_stops "a relation to what is a type, and a set by the search"
Theorem everything_in_nothing
  Set.univ ⊆ nothing
Proof
  Then Set.univ ⊆ nothing, as desired
    := fun _ h ↦ h

#reader_stops "a relation to what is a set, and a type by the search"
Theorem a_family
  Suppose evens = family
  Then evens = family
Proof
  Then evens = family, as desired
    := ‹evens = family›

#reader_stops "a relation that the search gives, beside one to the set of a type"
Theorem an_area
  Let a : Area and r : Region
  Then a ⊆ r
Proof
  Then a ⊆ r, as desired
    := fun _ _ ↦ trivial

section
Throughout, we apply multiplication by a factor

#reader_stops "an application that Lean reads by the search, and a convention without it"
Theorem a_factor
  Let f : Factor
  Then f(3) = f.value ⋅ 3
Proof
  Then f(3) = f.value ⋅ 3, as desired
    := rfl
end

section
Throughout, we apply multiplication by a rate
Throughout, we apply addition of a rate

#reader_stops "an application that two conventions read, one by the search"
Theorem a_rate
  Let r : Rate
  Then r(3) = r.value ⋅ 3
Proof
  Then r(3) = r.value ⋅ 3, as desired
    := rfl
end

section
Throughout, we apply multiplication by a motor
Throughout, we apply the power at a speed

#reader_stops "an application that two conventions read, one of an argument that the search coerces"
Theorem a_motor
  Let m : Motor and n ∈ ℕ
  Then m(n) = m.value ⋅ n
Proof
  Then m(n) = m.value ⋅ n, as desired
    := rfl
end

section
Throughout, we apply the whole set of a layout

#reader_stops "an application that Lean reads as a set by the search, and a convention without it"
Theorem a_layout
  Let l : Layout
  Then HasMember (l(3))
Proof
  Then HasMember (l(3)), as desired
    := ⟨0, trivial⟩
end

section
Throughout, we apply the whole set of an outline
Throughout, we apply the sketch of an outline

#reader_stops "an application that two conventions read as a set, one by the search"
Theorem an_outline
  Let l : Outline
  Then HasMember (l(3))
Proof
  Then HasMember (l(3)), as desired
    := ⟨0, trivial⟩
end

section
Throughout, we apply functions of boxed numbers

#reader_stops "whether Lean coerces an argument whose type the search gives"
Theorem a_sum_of_boxed_numbers
  Let f : ℕ → ℕ and a, b : Boxed
  Then f(a + b) = f (a.value + b.value)
Proof
  Then f(a + b) = f (a.value + b.value), as desired
    := rfl
end

run_cmd mustStop "a relation to what is a type, where a trial reading only logs that it stopped," <| liftTermElabM do
  elabTerm (← `(Nat = tried evens)) none

section
Throughout, we apply multiplication by a motor

run_cmd mustStop "an application, where a trial reading only logs that it stopped," <| liftTermElabM do
  elabTerm (← `(fun m : Motor => m(tried (3 : Nat)))) none
end

/-! ## A statement -/

run_cmd mustStop "whether a noun supposes anything" <| liftTermElabM do Preamble.unconstrainedSubjectType? ``Marked

run_cmd mustStop "whether a range is a type" <| liftTermElabM do Preamble.isType (← `(coll))

run_cmd mustStop "the type of a range, in the statement's check" <| liftTermElabM do
  StatementCheck.rangeType? (← `(binderPred| ⊆ coll))

/-- Ask how the items of `sentences` read. -/
elab "#preamble_stops " what:str sentences:arta_preamble_sentence+ : command =>
  mustStop what.getString <| liftTermElabM do
    Preamble.decide (← sentences.flatMapM (Preamble.sentenceItems ·))

#preamble_stops "what stands after a noted fact"
  Note that (0 : Wrapped) = 0
    := rfl

#preamble_stops "what stands after a variable"
  Let n : Fin (0 : Wrapped).value

/-! ## An operation on both sides -/

#reader_stops "which declaration of an operation applies"
Theorem multiplied
  Let a, b, c : Scaled
  Suppose a = b, and call this h
  Then c • a = c • b
Proof
  Multiplying both sides of h by c on the left gives c • a = c • b, as desired
    := this

/-! ## A case -/

/-- A branch for a value of `Wrapped`, which no pattern names by its rule. -/
def branch : Cases.Alt :=
  let value := mkApp (mkConst ``Wrapped.mk) (mkRawNatLit 1)
  { name := `rule, value, binders := #[], hypothesisFor := #[], values := #[value] }

run_cmd mustStop "whether a case names a branch by its value" <| liftTermElabM do
  Cases.patternNames? (← `(0)) branch

run_cmd mustStop "whether a computation's case names a branch by its values" <| liftTermElabM do
  Cases.computationPatternNames? #[(← `(0)).raw] branch

run_cmd mustStop "which types have a rule that a case names" <| liftTermElabM do
  let goal ← mkFreshExprMVar (mkConst ``True)
  patternTypes (← `(0)) [(goal.mvarId!, 0, branch)]

/-- The validator has to stop at `text`, whose proof is elaborated first. -/
elab "#validator_stops " what:str text:command : command => do
  elabCommand text
  mustStop what.getString (Validate.validateCommand text)

-- The case `0` stands after that of `Front`, so the elaborator asks it of `Back` alone.
#validator_stops "which types have a rule that a case of a simultaneous induction names"
Theorem fronts
  Let t ∈ Front
  Then t = t
Proof
  We prove the following simultaneously, by induction on t:
    (a) ∀ u : Front, u = u
    (b) ∀ s : Back, s = s
  Case Front.base
    Then Front.base = Front.base, as desired
      := rfl
  Case Front.before s
    Then Front.before s = Front.before s, as desired
      := rfl
  Case 0
    Then Back.origin = Back.origin, as desired
      := rfl
  Case Back.after u
    Then Back.after u = Back.after u, as desired
      := rfl

#reader_stops "which branch a case of a computation names by its condition"
Theorem levels
  Let n ∈ ℕ and w : Layer n
  Then level n w = level n w
Proof
  We consider how level n w was computed
  Case _, w, where ¬ w = 0
    Then 4 = 4, as desired
      := rfl
  In each remaining case,
    The desired result follows
      := rfl

/-- Ask whether the validator takes the first `Case` of `text` for a branch of a computation whose value is `w`. -/
elab "#branch_stops " what:str text:command : command => do
  let some item := text.raw.find? (·.isOfKind ``Arta.caseSentence) | throwErrorAt text "the text has no case"
  mustStop what.getString <| liftTermElabM <| withLocalDeclD `w (mkConst ``Wrapped) fun w => do
    let alt : Cases.Alt :=
      { name := `rule, value := w, binders := #[w], hypothesisFor := #[none], values := #[w], isComputation := true }
    StateRefT'.run' (s := #[]) <|
      (Validate.computationItemFor [item] #[] alt #[w]).run { blocks := ← IO.mkRef #[] }

#branch_stops "whether the validator finds a branch by its values"
Theorem by_values
  True
Proof
  We consider how f was computed
  Case 0
    Then True, as desired
      := trivial

#branch_stops "whether the validator finds a branch by its condition"
Theorem by_condition
  True
Proof
  We consider how f was computed
  Case v, where 0 = v
    Then True, as desired
      := trivial

/-! ## A heading -/

/-- Ask whether `left`, as the left side of a definition, means something already. -/
elab "#left_side_stops " left:term : command =>
  mustStop "whether a definition's left side means something already" (Definitions.refuseDefined left default #[])

#left_side_stops (0 : Wrapped).value

run_cmd mustStop "whether a statement holds a proof" do
  let statement ← `((0 : Wrapped) = one)
  Theorems.refuseProofsInStatement { (default : Theorems.Heading) with body := statement } #[] statement

run_cmd mustStop "the class that a field's notation comes from" <| liftTermElabM do
  withLocalDeclD `given (← elabType (← `(Carrier 0))) fun given => do
    let carrier ← mkAppOptM ``Carrier.carrier #[none, some given]
    withLocalDeclD `x carrier fun x => withLocalDeclD `y carrier fun y =>
      withTheReader Meta.Context ({ · with localInstances := #[] }) do
        Structures.extendedClass ``Add.add #[x, y] carrier none

run_cmd modifyEnv fun env =>
  [``kept_embeds, ``kept_embeds_again].foldl (init := env) fun env name =>
    Identification.instances.addEntry env (``embedding, name)

/-- The adoption `adopted` has to stop. -/
elab "#adoption_stops " adopted:command : command =>
  mustStop "whether one theorem alone shows an identification" (Identification.elabAdoptIdentification adopted)

#adoption_stops
Throughout, we think of Kept as an embedding of Nat

/-! ## The certificate, and the check of a book's citations -/

run_cmd mustStop "whether a bound's set is a type" <| liftTermElabM do
  let snap : Validate.Snapshot := { sentence := .missing, lctx := {}, localInstances := #[], goal := mkConst ``True }
  Certify.Slots.boundAsType {} snap (← `(coll))

run_cmd mustStop "which axioms a cited result rests on" <| liftTermElabM do
  CitedCheck.nonstandardAxioms ``Discharged ``discharge

/-! ## An instance of many parts

Lean passes over an instance of 128 parts, and says no more of it than that there is none. The one that this noun needs
has 255. -/

class Parts (n : Nat) : Prop

instance : Parts 0 := ⟨⟩
set_option linter.overlappingInstances false in
instance {n : Nat} [Parts n] [Parts n] : Parts (n + 1) := ⟨⟩

class IsCounted (x : Nat) : Prop

instance (x : Nat) [Parts 7] : IsCounted x := ⟨⟩

attribute [phrase "x is a counted number"] IsCounted

/-- Every number is one, so the text supposes nothing, and the theorem has no premise. -/
Theorem of_counted_numbers
  Let x be a counted number
  Then x = x
Proof
  Then x = x, as desired
    := rfl

example : ∀ {x : Nat}, x = x := @of_counted_numbers

end Arta.LimitControls
