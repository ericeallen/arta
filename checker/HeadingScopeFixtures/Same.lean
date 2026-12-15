import ArtaReader.Theorems

/-! Pass 10, Z1: a library module that changes its own reader state after stating theorems. An
`attribute [instance high]` and a second `macro_rules` come later in the same module than the
theorems they would change. Each theorem records what its statement meant where it stands. -/
namespace HeadingScopeFixtures

class Pick where
  value : Nat

instance basePick : Pick := ⟨0⟩

@[instance_reducible] def altPick : Pick := ⟨1⟩

-- The test needs instance selection at each use, even when a global Pick exists.
set_option linter.concreteInstances false in
def picked [Pick] : Nat := Pick.value

/-- Elaborated here: `picked` resolves to `basePick`. -/
theorem baseTheorem : picked = picked := rfl

/-- States `altPick` explicitly. -/
theorem altTheorem : @picked altPick = @picked altPick := rfl

/-- A notation the library declares: here `pk` is the numeral `0`. -/
syntax "pk" : term
macro_rules | `(pk) => `((0 : Nat))

/-- Elaborated here, where `pk` is `0`. -/
theorem pkTheorem : pk = 0 := rfl

/-- States `1 = 1`, with no notation, before `pk` changes. -/
theorem oneEarly : (1 : Nat) = 1 := rfl

-- The same module now changes its reader state.
attribute [instance high] altPick
macro_rules | `(pk) => `((1 : Nat))

/-- Elaborated here: `picked` resolves to `altPick`. -/
theorem lateTheorem : picked = picked := rfl

end HeadingScopeFixtures

namespace HeadingScopeFixtures.DriverNotation
scoped notation "driverNumber" => (1 : Nat)
end HeadingScopeFixtures.DriverNotation

namespace HeadingScopeFixtures
theorem withoutDriverOpen : (1 : Nat) = 1 := rfl

open scoped DriverNotation
theorem withLibraryOpen : driverNumber = 1 := rfl
end HeadingScopeFixtures
