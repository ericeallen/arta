import Init

namespace HelperFixture
def D : Prop := True
def D.arta_eq : Nat := 7
theorem earlier : D := True.intro
theorem bracket (a b : Nat) (h : True) (r : D → a = b) : a = b := r h
def pick.{u} (X : Sort u) (x y : X) : X := (fun _ => x) y
def specialized (n x y : Nat) := n + x + y
structure Pair where
  left : Nat
  right : Nat
def field := Pair.left
def A : Type := Nat
def x : A := (0 : Nat)
end HelperFixture
