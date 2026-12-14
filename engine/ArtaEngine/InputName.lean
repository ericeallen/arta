module
public import Lean.Data.NameMap

/-!
# Bounded Input Names

Smart-constructor accumulator for `Lean.Name` values parsed from untrusted wire inputs. Callers
start from `empty` and extend through `append?`, capping cumulative bytes plus component separators
at 2048. -/

public section
namespace ArtaEngine

/-- A name read from export rows or a closer header. Its cumulative size counts
each component plus its UTF-8 bytes or decimal digits. -/
structure InputName where
  private mk ::
  name : Lean.Name
  private size : Nat

/-- The empty anonymous name with zero accumulated size. -/
def InputName.empty : InputName := ⟨.anonymous, 0⟩

/-- Appends one string (`.inl`) or numeric (`.inr`) component, returning `none` if the new
cumulative size (counting 1 per component plus its UTF-8 or decimal byte length) exceeds 2048. -/
def InputName.append? (n : InputName) (component : String ⊕ Nat) : Option InputName := do
  let (bytes, name) := match component with
    | .inl s => (s.utf8ByteSize, n.name.str s)
    | .inr i => ((toString i).utf8ByteSize, n.name.num i)
  let size := n.size + 1 + bytes
  if size > 2048 then none else some ⟨name, size⟩

end ArtaEngine
