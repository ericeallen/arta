module
public import ArtaReader.Scoped

/-!
# Partial Precedence Order and Associativity

Defines the fixed operator precedence bands (`Band`), book-declared precedence groups (`Group`),
associativity (`Association`), and the partial order `Precedence` used by the parser to decide
when parentheses may be omitted.

**Design choices:**
- **Partial order, not numeric levels.** Rather than assigning integer priorities (which silently
  relate unrelated operators), `Precedence` stores explicit `tighter` edges. Two book groups with
  no direct edge between them require parentheses. `Precedence.fixed` seeds the 13 built-in bands
  as a total order from `application` (tightest) down to `equivalence` (loosest).
- **Polymorphic validation rules.** `conflicts`, `undeclared`, and `cycle?` (Kahn's peeling +
  reverse-edge cycle trace) are polymorphic over group and site types so both `Precedence.extend`
  and `Admission.lean` share the exact same specification.
-/

public section
namespace ArtaReader
open Lean

/-- Built-in precedence bands ordered from tightest (`application`) to loosest (`equivalence`). -/
inductive Band where
  | application | power | negative | scalarAction | product | generator | addition
  | relation | negation | conjunction | disjunction | arrow | equivalence
  deriving BEq, Repr

/-- Precedence group identifier: either a built-in `Band` or a book-defined group owned by
`owner`. -/
inductive Group where | fixed (band : Band) | book (owner : Name)
  deriving BEq, Repr

/-- Associativity of a precedence group (also used to identify the left or right operand side). -/
inductive Association where | left | right | neither
  deriving BEq, Repr

/-- Each band's association. Prefix minus and negation associate right, as admission's fixed groups do: a
book infix declared in the negation band reads under a prefix negation, `¬ P ⊣ Q` as `¬ (P ⊣ Q)`, and nests
to the right. -/
def Band.association : Band → Association
  | .application | .product | .addition => .left
  | .power | .negative | .scalarAction | .negation | .conjunction | .disjunction | .arrow => .right
  | .generator | .relation | .equivalence => .neither

private def bands := [Band.application, .power, .negative, .scalarAction, .product, .generator,
  .addition, .relation, .negation, .conjunction, .disjunction, .arrow, .equivalence]

/-! ## The three rules

Each rule on precedence declarations is defined once, here, over any group type with `BEq` and any
site, and read by the reader's `extend` over `Group` and by admission over `GroupId` (G1, G2 and A6).
They read declarations in the order the caller lists them, and are lists and structural or fuelled
recursion, so that the kernel evaluates them (`Translation.book_agrees`). -/

namespace Precedence

variable {γ σ : Type} [BEq γ]

/-- One association per group: each declaration that gives its group an association other than the
group's first declaration did, as its group, its site and the first declaration's site. -/
def conflicts (decls : List (γ × Association × σ)) : List (γ × σ × σ) :=
  go [] decls
where
  go (first : List (γ × Association × σ)) : List (γ × Association × σ) → List (γ × σ × σ)
    | [] => []
    | (g, a, s) :: rest =>
      match first.find? (·.1 == g) with
      | some (_, b, earlier) => if a == b then go first rest else (g, s, earlier) :: go first rest
      | none => go ((g, a, s) :: first) rest

/-- Every group that a row or an edge names is declared: the sites of the uses, each the groups one
row or edge names, that name a group no declaration does. -/
def undeclared (declared : List γ) (uses : List (List γ × σ)) : List σ :=
  uses.filterMap fun (gs, s) => if gs.all declared.contains then none else some s

/-- A cycle among the edges, from the first-listed edge on it and then in path order, or `none` when
the edges are acyclic. An edge `(high, low, site)` runs from `high` to `low`. Removing, one at a time,
a group that no edge from a remaining group enters leaves the groups on a cycle or after one; walking
back from the first edge between two of them, by the first-listed edge into each, reaches a group
twice. With `E` edges among `G` groups it takes at most `9 * E * G + 3 * G ^ 2 + 3 * (E + G)` steps,
each a comparison of two groups or one step along a list. -/
def cycle? (edges : List (γ × γ × σ)) : Option ((γ × γ × σ) × List (γ × γ × σ)) :=
  let groups := (edges.flatMap fun (h, l, _) => [h, l]).eraseDups
  let rest := strip groups.length (groups.map fun n => (n, (edges.filter (·.2.1 == n)).length))
  let numbered := edges.zipIdx
  match numbered.find? fun ((h, l, _), _) => rest.contains h && rest.contains l with
  | none => none
  | some (e, _) =>
    let cycle := walk numbered rest (groups.length + 1) e.2.1 [e.2.1] []
    let first := cycle.foldl (fun m (_, i) => min m i) edges.length
    let k := (cycle.findIdx? (·.2 == first)).getD 0
    match (cycle.drop k ++ cycle.take k).map (·.1) with
    | f :: path => some (f, path)
    -- Not reached: every remaining group has an edge into it from a remaining group, so the walk
    -- finds a cycle. Refusing at the first edge between two remaining groups keeps the rule sound.
    | [] => some (e, [])
where
  /-- The groups left when no remaining group lacks an edge into it from a remaining group. Each
  group comes with the number of edges from remaining groups that enter it. -/
  strip : Nat → List (γ × Nat) → List γ
    | 0, degrees => degrees.map (·.1)
    | fuel + 1, degrees =>
      match degrees.find? (·.2 == 0) with
      | none => degrees.map (·.1)
      | some (u, _) =>
        let left := degrees.filter fun (n, _) => !(n == u)
        strip fuel <| edges.foldl (init := left) fun ds (h, l, _) =>
          if h == u then ds.map fun (n, d) => if n == l then (n, d - 1) else (n, d) else ds
  /-- From `v`, the first-listed edge into it from a remaining group, until a group repeats: the
  cycle's edges in path order, each with its place in the list. -/
  walk (numbered : List ((γ × γ × σ) × Nat)) (rest : List γ) :
      Nat → γ → List γ → List ((γ × γ × σ) × Nat) → List ((γ × γ × σ) × Nat)
    | 0, _, _, _ => []
    | fuel + 1, v, visited, walked =>
      match numbered.find? fun ((h, l, _), _) => l == v && rest.contains h with
      | none => []
      | some e =>
        let u := e.1.1
        match visited.findIdx? (· == u) with
        | some i => (e :: walked).take (i + 1)
        | none => walk numbered rest fuel u (u :: visited) (e :: walked)

end Precedence

/-- Sealed precedence table holding declared group associativities and acyclic `tighter` edges. -/
structure Precedence where
  private mk ::
  private groups : List (Group × Association)
  private edges : List (Group × Group)

namespace Precedence

/-- Initial precedence table containing all 13 built-in bands ordered transitively from
`application` down to `equivalence`. -/
def fixed : Precedence :=
  let rec edges : List Band → List (Group × Group)
    | [] => []
    | b :: rest => rest.map (fun c => (.fixed b, .fixed c)) ++ edges rest
  ⟨bands.map (fun b => (.fixed b, b.association)), edges bands⟩

/-- Returns `true` if `p` records a direct edge making `child` tighter than `parent`. -/
def tighter (p : Precedence) (child parent : Group) := p.edges.contains (child, parent)

/-- Each use consults one direct edge, or the associativity of its own group. The three rules
check the declarations, with the messages the reader has always given. -/
def extend (p : Precedence) (fresh : List (Group × Association)) (edges : List (Group × Group)) :
    Read Precedence := do
  if let some (g, _, _) := (conflicts ((p.groups.reverse ++ fresh).map fun (g, a) => (g, a, ()))).head? then
    throw s!"incompatible associativity in group {repr g}"
  let groups := fresh.foldl (init := p.groups) fun gs (g, a) => if (gs.lookup g).isSome then gs else (g, a) :: gs
  unless (undeclared (groups.map (·.1)) (edges.map fun (h, l) => ([h, l], ()))).isEmpty do
    throw "precedence refers to an undeclared group"
  let allEdges := (p.edges ++ edges).eraseDups
  if (cycle? (allEdges.map fun (h, l) => (h, l, ()))).isSome then throw "cycle in precedence declarations"
  return ⟨groups, allEdges⟩

/-- Returns `true` when `child` may appear unparenthesized on `side` of `parent`: either `child` is
directly tighter than `parent`, or both share a group whose associativity matches `side`. -/
def permits (p : Precedence) (child parent : Group) (side : Association) : Bool :=
  p.tighter child parent || (child == parent && side != .neither && p.groups.lookup parent == some side)

end Precedence
end ArtaReader
