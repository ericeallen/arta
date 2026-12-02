import ArtaReader.PremiseNames
import ArtaReader.Rules

/-! Premise names for Lean-core introduction rules. Order and set-library declarations
live in their Almanac chunks, beside their Mathlib imports. -/
attribute [premise_name "uniqueness" as uniqueness] Arta.Rule.takeUnique
attribute [premise_name "uniqueness" as uniqueness] Arta.Rule.takeUniqueBounded
attribute [premise_name "the other direction" as other_direction] Iff.intro
attribute [premise_name "the implication in the other direction" as other_direction] Iff.intro
attribute [premise_name "the implication in the opposite direction" as other_direction] Iff.intro
attribute [premise_name "the opposite direction" as other_direction] Iff.intro

attribute [premise_name "existence" 0] Arta.Rule.uniqueParts
attribute [premise_name "uniqueness" 1 as uniqueness] Arta.Rule.uniqueParts
attribute [premise_name "the forward direction" 0] Iff.intro
attribute [premise_name "the converse" 1] Iff.intro
attribute [premise_name "well defined" 0] Arta.Rule.wellDefinedParts
