import ArtaReader.Theorems

/-! Fixture for the heading's reader state. A
theorem whose statement resolves an instance in its own module's import closure. -/
namespace ArtaCore.Input.HeadingScope

class Pick where
  value : Nat

instance basePick : Pick := ⟨0⟩

-- The test needs instance selection at each use, even when a global Pick exists.
set_option linter.concreteInstances false in
def picked [Pick] : Nat := Pick.value

/-- Elaborated here, its statement uses `basePick`. -/
theorem baseTheorem : picked = picked := rfl

-- Deliberately no instance here, so a plain semireducible value.
set_option warn.classDefReducibility false in
/-- A value of `Pick` that is no instance here; `HeadingScopeLater` makes it one. -/
def altPick : Pick := ⟨2⟩

/-- Elaborated here, its statement names `altPick` explicitly. -/
theorem altTheorem : @picked altPick = @picked altPick := rfl

/-- A notation that reads `0` here; `HeadingScopeLater` adds a rule reading it `1`. -/
syntax "pk" : term
macro_rules | `(pk) => `((0 : Nat))

/-- Elaborated here, `pk = 0` is `0 = 0`. -/
theorem pkTheorem : pk = 0 := rfl

/-- `1 = 1`, the statement `pk = 1` reads only where the later rule applies. -/
theorem oneTheorem : (1 : Nat) = 1 := rfl

/-- A class with no default instance here; `HeadingScopeLater` makes `natDflt` one. -/
class Dflt (α : Type) where
  val : α

instance natDflt : Dflt Nat := ⟨0⟩

/-- Elaborated here, the statement must name its type: no default instance decides it. -/
theorem dfltTheorem : (Dflt.val : Nat) = Dflt.val := rfl

infixl:68 " ⋄₅ " => Nat.add

theorem sumTheorem : 1 ⋄₅ 2 = 3 := rfl

end ArtaCore.Input.HeadingScope
