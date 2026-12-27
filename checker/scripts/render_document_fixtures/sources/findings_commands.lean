import ArtaReader

namespace FindingsCommands

arta_book

register_junk_convention "demo" for "op" at "x = 0"
  demo_eq : 0 = 0 := rfl

Theorem first
  Note that 0 = 0
    := by
      exact rfl
  Then 0 = 0
Proof
  Then 0 = 0, as desired
    := rfl

Theorem second
  Then 1 = 1
Proof
  Then 1 = 1, as desired
    := rfl

realize_cases List.map

end FindingsCommands
