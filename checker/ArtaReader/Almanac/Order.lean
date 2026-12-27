import ArtaReader.Almanac.Functions
import Mathlib.Order.Monotone.Basic

attribute [premise_name "the other direction" 0 as other_direction] le_antisymm
attribute [premise_name "the other direction" 1 as other_direction] le_antisymm
attribute [premise_name "the opposite direction" 0 as other_direction] le_antisymm
attribute [premise_name "the opposite direction" 1 as other_direction] le_antisymm
attribute [premise_name "the inequality in the other direction" 0 as other_direction] le_antisymm
attribute [premise_name "the inequality in the other direction" 1 as other_direction] le_antisymm
attribute [premise_name "the inequality in the opposite direction" 0 as other_direction] le_antisymm
attribute [premise_name "the inequality in the opposite direction" 1 as other_direction] le_antisymm

namespace Arta.Almanac.Order

arta_chunk

-- Negated relations use the same interpretation and instances as their positive forms.
notation:50 a:51 " ≰ " b:51 => ¬ (a ≤ b)
binder_predicate x " ≰ " y:term => `($x ≰ $y)
notation:50 a:51 " ≱ " b:51 => ¬ (a ≥ b)
binder_predicate x " ≱ " y:term => `($x ≱ $y)
notation:50 a:51 " ≮ " b:51 => ¬ (a < b)
binder_predicate x " ≮ " y:term => `($x ≮ $y)
notation:50 a:51 " ≯ " b:51 => ¬ (a > b)
binder_predicate x " ≯ " y:term => `($x ≯ $y)
-- These too are read before their variable is bound: the latest macro is tried first.
attribute [macro Lean.«termSatisfies_binder_pred%__»] Bounds.readPredicateBefore

attribute [local phrase "α is preordered"] Preorder

attribute [scoped phrase "α is linearly ordered"] LinearOrder
attribute [scoped phrase "f is monotone"] Monotone
attribute [scoped phrase "f is strictly increasing"] StrictMono

variable {X : Type*}
Throughout, suppose X is preordered

Theorem le_transitive
  Let a, b, c ∈ X
  Suppose a ≤ b
  Suppose b ≤ c
  Then a ≤ c
Proof
  Because a ≤ b, a ≤ c, since b ≤ c
    := le_trans (‹a ≤ b›) (‹b ≤ c›)

end Arta.Almanac.Order
