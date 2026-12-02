import Lake
open Lake DSL

-- The reader's correspondence relation and its soundness proof use only Lean core.
package artaSemantics where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib ArtaSemantics
