module
public import ArtaEngine.Rules.Frames

/-!
# Split Rule Helpers

Implements the `Split` proof step for propositional single-constructor goals (such as conjunction
`P ∧ Q` or bi-implication `P ↔ Q`). `splitAt` validates the constructor via `tupleAt` and enforces
that the goal and all its fields are propositions; `proveParts` then proves each field in
declaration order, introducing each proved part with `note` so the constructor can be applied to
its label and later parts may depend on earlier labels.
-/

public section
set_option genSizeOf false
namespace ArtaEngine.Rules
open Core
variable {I : Frozen} {u : Nat} {s : Scope}

/-- Split reads the constructor that `tupleAt` checked. It adds its own premises: the constructed
type and every declared field are propositions, and the written labels are fresh. -/
def splitAt (p : Profile I u) (ctx : Ctx I u s) (goal : Goal I u s) (labels : Array Binder) :
    Work (TupleView I u s) := do
  let tuple ← tupleAt p ctx goal
  unless tuple.resultClass matches .proposition do refuse "Split requires a proposition"
  unless tuple.fieldClasses.all (· matches .proposition) do refuse "Split requires propositional parts"
  checkWrittenGroup p ctx labels
  return tuple

/-- The callback sees one prefix. The recursive return abstracts each proof
at that prefix and applies the constructor to labels, in declaration order. -/
def proveParts {α : Type} (p : Profile I u)
    (prove : (i : Nat) → {w : Scope} → Ctx I u w → Goal I u w → Work (Tm I u w × α))
    {w : Scope} (ctx : Ctx I u w) (goal ctor : Tm I u w) (type : Goal I u w) (labels : List Binder) (i : Nat) :
    Work (Tm I u w × List α) := do
  match labels with
  | [] =>
    -- Every field is now applied to `ctor`; certify that the completed application proves `goal`.
    p.reader.checkType ctx ctor goal
    return (ctor, [])
  | b :: rest =>
    let some ⟨_, domain, tail⟩ ← type.product? | refuse "missing split field"
    let (proof, child) ← prove i ctx domain
    -- Enter the labeled assumption before recursing so dependent field domains can cite it.
    let inner ← assumeFact p ctx b domain.claim
    let label ← Tm.build (.var (.here (x := b.id) (s := w)))
    let nextCtor ← Tm.build (.app (← ctor.weaken b.id) label)
    let (body, children) ← proveParts p prove inner (← goal.weaken b.id) nextCtor (← tail.openAs b.id) rest (i+1)
    return (← note b domain.claim goal proof body, child :: children)

end ArtaEngine.Rules
