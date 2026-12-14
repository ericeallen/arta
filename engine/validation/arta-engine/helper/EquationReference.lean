import Fixture

/-! Independently elaborated whole-value equations for the book-view controls. -/
namespace EquationReference
open HelperFixture

theorem eqD : D = True := Eq.refl D
theorem eqA : A = Nat := Eq.refl A
theorem eqX : x = (0 : Nat) := Eq.refl x

theorem eqPick.{u} : pick.{u} = fun (X : Sort u) (x y : X) => (fun _ : X => x) y :=
  Eq.refl pick

theorem eqSpecialized (n : Nat) : specialized n = fun (x y : Nat) => n + x + y :=
  Eq.refl (specialized n)

def aliasPick.{u} : (X : Sort u) → (x y : X) → X := pick

theorem eqAliasPick.{u} (X : Sort u) (x : X) : aliasPick X x = pick X x :=
  Eq.refl (aliasPick X x)

def keep.{u} {X : Sort u} (x : X) : X → X :=
  let kept := x
  fun _ => kept

theorem eqKeep.{u} {X : Sort u} (x : X) : @keep X x = (let kept := x; fun _ : X => kept) :=
  Eq.refl (@keep X x)

end EquationReference
