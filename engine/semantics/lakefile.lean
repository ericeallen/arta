import Lake
open Lake DSL

-- The formal semantics of correspondence and the checker proved sound against it.
-- The proof uses Lean core. It is independent of Mathlib
-- and of the Arta elaborator.
package artaSemantics where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib CompassSemantics

lean_lib CompassSemanticsTest
