import Lean

/-!
# The declared background

What a reader is expected to see at a glance depends on what the text has established:
once Axler's 1.34 shows that subspaces are closed under addition and scalar
multiplication, "v₁ − u₁ ∈ V₁" needs no argument. A text declares such results with
`@[evident]`, and `inspection` uses them, beside `grind`'s own lemmas, wherever the
semantics says "by inspection": drafts, "Clearly", and a `Since` reason.

Declare a result where the text establishes it, and scope it as the text does:
`attribute [local evident] …` for one file, `attribute [scoped evident] …` for a
namespace, so that a later chapter sees what earlier ones established. The attribute
takes `grind`'s modifiers (`@[evident →]`, `@[evident =]`, …) for how the result is used.
-/

namespace Arta.Background

/-- A result the text treats as known, which `inspection` may use. -/
register_grind_attr evident

/-- An equation a reader reads through wherever it applies, inside sums as anywhere else, but
that `grind` should not saturate a problem with: the equations of an encoding the text's
notation hides, as splitting a sum over the list u₁, …, uₘ, w₁, …, wₙ (`Fin.append`) into the
sums over its parts. `inspection` rewrites with them in its last attempt only. -/
register_simp_attr evident_simp

end Arta.Background
