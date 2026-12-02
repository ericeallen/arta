import Aesop

/-!
# The general rules a book states

A book's text treats some facts as rules a reader applies without comment, wherever their
shape fits: a combination of vectors of a subspace is in it; the span of a list is in every
subspace containing its vectors; a statement about each vector of a list written in parts
is one about each part. Stated once in general form, they are applied by `inspection`'s last
attempt, `aesop` with this rule set alone and its own normal forms, instead of being restated
as a lemma for each step that needs them.

A book adds a rule where the result it rests on is proved, so that no proof uses a rule
before its place in the book:
`attribute [aesop safe apply (rule_sets := [Arta.General])] span_subset_of_forall_mem`, and
`aesop norm simp` for the normal forms. The rule set is not one of `aesop`'s defaults.
-/

declare_aesop_rule_sets [Arta.General] (default := false)
