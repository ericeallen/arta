import ArtaReader

namespace GroupRow

arta_chunk

Definition RowGroup (row group)
  A row group is a set G together with
    a multiplication, written a * b ∈ G, for a, b ∈ G,
    an inversion, written a⁻¹ ∈ G, for a ∈ G, and
    an identity, written 1 ∈ G,
  -- between the operations and the axioms
  such that
    (associativity) for all a, b, c ∈ G, (a ⋅ b) ⋅ c = a ⋅ (b ⋅ c);
    (identity) for all a ∈ G, 1 ⋅ a = a;
    (inverse) for all a ∈ G, a⁻¹ ⋅ a = 1

end GroupRow
