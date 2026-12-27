import ArtaReader
import ArtaReader.Almanac.LeanLibrary.Nat
import Mathlib.Analysis.Real.Sqrt

/-!
# The types that the reader writes into a command

Some types stand in no text: that of `x` in `Let x be a bounded number`, that of a function which equations define, the
class that a structure's notation comes from. The reader finds such a type and writes it into a command, which Lean
reads later. Lean's print of a type can say another one: `{n : Int // n ≤ 5}` prints as `{ n // n ≤ 5 }`, which is read
over ℕ. So each `example` here states the type that was found.
-/

namespace Arta.ReadBackControls

universe u

open Lean Meta Elab in
/-- Fail the file unless the type of `name` is `type`. A type that is defined as another one is not that one, though an
`example` takes the one for the other. -/
elab "#states " name:ident " : " type:term : command => Command.liftTermElabM do
  let found := (← getConstInfo (← realizeGlobalConstNoOverload name)).type
  unless ← withReducible <| isDefEq found (← Term.elabType type) do
    logErrorAt name m!"READ_BACK_CONTROL_FAILED: the type is written as{indentExpr found}"

/-! ## A noun phrase, whose class every subject satisfies -/

abbrev Bounded : Type := {n : Int // n ≤ 5}

class IsBounded (x : Bounded) : Prop
instance (x : Bounded) : IsBounded x := ⟨⟩
attribute [phrase "x is a bounded number"] IsBounded

/-- The print reads over ℕ. -/
Theorem of_integers
  Let x be a bounded number
  Then x = x
Proof
  Then x = x, as desired
    := rfl

example : ∀ x : {n : Int // n ≤ 5}, x = x := of_integers

/-- The same in a proof. -/
Theorem in_a_proof
  ∀ x : {n : Int // n ≤ 5}, x = x
Proof
  Let x be a bounded number
  Then x = x, as desired
    := rfl

class IsSmall (x : {n : ℕ // n ≤ 5}) : Prop
instance (x : {n : ℕ // n ≤ 5}) : IsSmall x := ⟨⟩
attribute [phrase "x is a small number"] IsSmall

/-- The print leaves the type of `x` open to what the statement says next. -/
Theorem of_naturals
  Let x be a small number
  Then x.val = (x.val : Int)
Proof
  Then x.val = (x.val : Int), as desired
    := rfl

example : ∀ x : {n : ℕ // n ≤ 5}, (x.val : Int) = x.val := of_naturals

structure Scalar where
  value : ℕ

class IsScalar (x : Scalar) : Prop
instance (x : Scalar) : IsScalar x := ⟨⟩
attribute [phrase "x is a scalar"] IsScalar

/-- A variable of the text has the name that the print has. -/
Theorem of_scalars
  Let Scalar : Type and y : Scalar
  Let x be a scalar
  Then (x, y) = (x, y)
Proof
  Then (x, y) = (x, y), as desired
    := rfl

example : ∀ (α : Type) (y : α) (x : Scalar), (x, y) = (x, y) := fun _ y x => of_scalars y x

class IsLifted (x : ULift.{1} ℕ) : Prop
instance (x : ULift.{1} ℕ) : IsLifted x := ⟨⟩
attribute [phrase "x is a lifted number"] IsLifted

/-- The print leaves a universe out. -/
Theorem of_lifted_numbers
  Let x be a lifted number
  Then x = x
Proof
  Then x = x, as desired
    := rfl

class IsStatement (p : Prop) : Prop
instance (p : Prop) : IsStatement p := ⟨⟩
attribute [phrase "p is a statement"] IsStatement

/-- `Sort _` says that `p` can be a type. -/
Theorem of_statements
  Let p be a statement
  Then p = p
Proof
  Then p = p, as desired
    := rfl

class IsSmallType (α : Type) : Prop
instance (α : Type) : IsSmallType α := ⟨⟩
attribute [phrase "α is a small type"] IsSmallType

/-- `Type _` says that `α` can be a type of any universe. -/
Theorem of_small_types
  Let α be a small type
  Then α = α
Proof
  Then α = α, as desired
    := rfl

open Lean in
run_cmd do
  for name in [``of_lifted_numbers, ``of_statements, ``of_small_types] do
    unless (← getConstInfo name).levelParams.isEmpty do
      logError m!"READ_BACK_CONTROL_FAILED: {name}, a statement about one universe, is about each"

class IsAnyType (α : Type u) : Prop
instance (α : Type u) : IsAnyType α := ⟨⟩
attribute [phrase "α is any type"] IsAnyType

/-- This class is about each universe, and so is the statement. -/
Theorem of_any_types
  Let α be any type
  Then α = α
Proof
  Then α = α, as desired
    := rfl

example : ∀ α : Type u, α = α := of_any_types

/-- The natural numbers in the other order. -/
def Flipped : Type := ℕ

instance : LE Flipped := ⟨fun a b => Nat.le b a⟩

class IsFlipped (x : Flipped) : Prop
instance (x : Flipped) : IsFlipped x := ⟨⟩
attribute [phrase "x is a flipped number"] IsFlipped

/-- Here a type that is defined as another one has another order. -/
Theorem of_flipped_numbers
  Let x be a flipped number
  Let y be a flipped number
  Suppose x ≤ y
  Then x ≤ y
Proof
  Then x ≤ y, as desired
    := ‹x ≤ y›

#states of_flipped_numbers : ∀ {x y : Flipped}, x ≤ y → x ≤ y

/-- This print is read as what was printed. -/
Theorem of_plain_scalars
  Let x be a scalar
  Then x = x
Proof
  Then x = x, as desired
    := rfl

example : ∀ x : Scalar, x = x := of_plain_scalars

/-! ## A definition -/

def five : {n : Int // n ≤ 5} := ⟨5, Int.le_refl 5⟩

Definition down
  Define down by down 0 = five and down (n + 1) = down n

example : ℕ → {n : Int // n ≤ 5} := down

def double (x : {n : Int // n ≤ 5}) : Int := 2 * x.val

Definition twice
  Define twice by twice x = double x

example : {n : Int // n ≤ 5} → Int := twice

def under (x : {n : Flipped // Nat.le n 5}) : ℕ := x.1

/-- The print is read over ℕ, which `Flipped` is only by its definition. -/
Definition copied
  Define copied by copied x = under x

#states copied : {n : Flipped // Nat.le n 5} → ℕ

noncomputable def root (x : {r : ℝ // 0 ≤ r}) : ℝ := Real.sqrt x.1

/-- Mathlib takes the natural numbers into the nonnegative reals, so the equation has a reading over ℕ too. -/
noncomputable Definition twiceTheRoot
  Define twiceTheRoot by twiceTheRoot x = 2 * root x

noncomputable example : {r : ℝ // 0 ≤ r} → ℝ := twiceTheRoot

/--
error: Type mismatch
  twiceTheRoot
has type
  { r : ℝ // 0 ≤ r } → ℝ
but is expected to have type
  { r : ℕ // 0 ≤ r } → ℝ
-/
#guard_msgs in
noncomputable example : {r : ℕ // 0 ≤ r} → ℝ := twiceTheRoot

Definition scaled
  A scaled set is a set V
    together with
      a scaling, written a • v ∈ V, for a : {n : Int // n ≤ 5} and v ∈ V
    such that
      (same) ∀ v ∈ V, v = v

example {V : Type} [scaled V] : SMul {n : Int // n ≤ 5} V := inferInstance

Definition marked
  A marked set is a set V
    such that
      (least) there is an element 0 ∈ {n : Int // n ≤ 5} such that ∀ v ∈ V, v = v

example {V : Type} [marked V] : Zero {n : Int // n ≤ 5} := inferInstance

Definition fan
  Let F : Type
  A fan over F is a set V
    together with
      a scaling, written a • v ∈ V, for a ∈ F and v ∈ V
    such that
      (same) ∀ v ∈ V, v = v

/-- `V` determines `k` through its scalars, so the definition also takes in that these are the scalars. -/
Definition fixed
  Let k ∈ ℕ and V be a fan over {n : Int // n ≤ 5 ∧ 0 < k}
  Let v ∈ V
  v is fixed iff 0 < k ∧ v = v

example (k : ℕ) (V : Type) [fan V {n : Int // n ≤ 5 ∧ 0 < k}] (v : V) : Prop := v is fixed

/-! ## The print itself -/

open Lean Meta Elab in
run_cmd Command.liftTermElabM do
  let plain ← Term.elabType (← `(Fin 5 → ℕ))
  unless (← syntaxOf plain) == (← PrettyPrinter.delab plain) do
    logError "READ_BACK_CONTROL_FAILED: a print that is read as what was printed does not stay as it is"
  -- No print names a variable that another one hides.
  withLocalDeclD `n (mkConst ``Nat) fun hidden => withLocalDeclD `n (mkConst ``Nat) fun _ => do
    let said ← try discard <| syntaxOf (mkApp (mkConst ``Fin) hidden); pure "nothing"
      catch error => error.toMessageData.toString
    unless (said.splitOn "Fin n").length == 2 do
      logError m!"READ_BACK_CONTROL_FAILED: where no print is read as `Fin n`, the error says: {said}"

end Arta.ReadBackControls
