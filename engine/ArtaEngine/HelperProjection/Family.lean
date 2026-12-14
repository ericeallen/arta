module
public import ArtaEngine.Core.Adapter
public import ArtaEngine.HelperNames

public section
/-! # Inductive family projection for closer workers

Plan and project a safe (`isUnsafe == false`), non-nested (`numNested == 0`) mutual inductive family
rooted at `all[0]` into the worker's opaque namespace as one atomic unit (`familyPlan`,
`FamilyPlan.record`). Mutual types take `origin.symbol inst` and `<first>.family.<i>`, recursors
take `<symbol>.rec`, and constructors take `<symbol>.ctor.<j>`. -/
namespace ArtaEngine.HelperProjection
open Core
open Lean (Name)

/-- Read the entire unit in export order. A constructor or recursor never enters alone. -/
structure FamilyPlan (I : Frozen) where
  private mk ::
  types : Array Name
  members : Array (Global I × Name)
  names : Lean.NameMap Name

/-- Validate a safe, non-nested book inductive rooted at `root` and assign deterministic worker
symbols to every mutual type, recursor, and constructor in the family. -/
def familyPlan (k : Kernel) (root : Global k.interface) (inst : Nat) :
    Work (FamilyPlan k.interface) := do
  let .book b c d := root.header.origin | refuse "expected a book inductive"
  let origin : HelperInterface.Origin := ⟨b,c,d⟩
  let first := origin.symbol inst
  let .inductive _ _ 0 all _ _ _ false := (← k.baseRecord root.header.name).kind
    | refuse "expected a safe, non-nested inductive"
  unless all[0]? == some root.header.name do refuse "select the head of the inductive unit"
  let mut members := #[]
  for h : i in [:all.size] do
    let name := all[i]
    let symbol := if i == 0 then first else (first.str "family").num i
    let .inductive _ _ 0 _ ctors _ _ false := (← k.baseRecord name).kind
      | refuse s!"unsupported inductive member {name}"
    members := members.push (← k.interface.resolve name, symbol)
    members := members.push (← k.interface.resolve (name.str "rec"), symbol.str "rec")
    for h : j in [:ctors.size] do
      members := members.push (← k.interface.resolve ctors[j], (symbol.str "ctor").num j)
  let names ← Work.forArray members ({} : Lean.NameMap Name) fun (g, target) names => do
    Work.spend
    return .yield (names.insert g.header.name target)
  return ⟨all, members, names⟩

private def FamilyPlan.name {I : Frozen} (p : FamilyPlan I) (source : Name) : Work Name := do
  let some name := p.names.find? source | refuse s!"missing family member {source}"
  return name

/-- Project the actual constructor types and computation rules, at the recursor's own
universe parameters. The adapter compares each with the kernel-generated member. -/
def FamilyPlan.record {J : Frozen} (k : Kernel) (p : FamilyPlan k.interface)
    (present : ∀ {u}, Tm k.interface u [] → Work (Tm J u [])) :
    Work (Array (InductiveType J) × Array (Recursor J)) := do
  let mut types := #[]
  let mut recs := #[]
  for name in p.types do
    let d ← k.baseRecord name
    let .inductive params indices 0 _ cs recursive reflexive false := d.kind
      | refuse s!"unsupported inductive member {name}"
    let ctors ← cs.mapM fun n => do
      let c ← k.baseRecord n
      let .constructor _ _ _ fields false := c.kind | refuse s!"expected a safe constructor at {n}"
      return ⟨← constant c, fields⟩
    types := types.push ⟨← constant d, params, indices, ctors, recursive, reflexive, 0⟩
    let r ← k.baseRecord (name.str "rec")
    let .recursor _ rp ri motives minors isK false clauses := r.kind | refuse s!"expected a safe recursor for {name}"
    let rc ← constant r
    let g ← k.interface.resolve r.name
    let rules ← clauses.mapIdxM fun j (ctor, fields) => do
      if h : g.header.arity = rc.u then
        let levels : Vector (Level rc.u) rc.u := .ofFn .param
        let some rhs ← k.reduction.rule g (levels.cast h.symm) j
          | refuse s!"missing computation rule for {ctor}"
        return ⟨← p.name ctor, fields, ← present rhs⟩
      else refuse s!"recursor universe mismatch for {r.name}"
    recs := recs.push ⟨rc, rp, ri, motives, minors, isK, rules⟩
  return (types, recs)
where
  constant (d : RecordView) : Work (Constant J) := do
    let ⟨u, type⟩ ← k.declaration d.name .type
    if h : d.levelParams.size = u then
      return ⟨← p.name d.name, u, ⟨d.levelParams,h⟩, ← present type⟩
    else refuse s!"universe arity changed at {d.name}"

end ArtaEngine.HelperProjection
