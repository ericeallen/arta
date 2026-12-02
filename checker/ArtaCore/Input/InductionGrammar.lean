import ArtaCore.Input.Grammar

/-! A theorem's custom Proof parser can inherit the heading's saved position.
Anchor the existing induction production to its own sentence so that the
trailing `such that` condition is bounded on the induction's line. The child
is the original imported grammar; no sentence words or formulas are changed. -/
namespace ArtaCore.Input.Parser
open Lean

@[run_parser_attribute_hooks] def contextualInductionModes : Lean.Parser.Parser :=
  Lean.Parser.withPosition Arta.inductionModes

syntax (name := contextualInductionProduction) (priority := high + 2)
  contextualInductionModes : arta_sentence

end ArtaCore.Input.Parser
