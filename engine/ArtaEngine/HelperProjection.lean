module
public import ArtaEngine.Closer.View
public import ArtaEngine.Closer.Verify.Auxiliaries
public import ArtaEngine.HelperProjection.Family
public import ArtaEngine.HelperProjection.Names
public import ArtaEngine.HelperProjection.SelectionOrder
public import ArtaEngine.Closer.Call
public import ArtaEngine.HelperReadback

public section
/-! # Chapter-to-worker helper projection

Build the bodyless worker signature shared across a chapter's closer requests (`Projection`), slice
it down to the dependency-closed subset needed for one request (`Projection.viewFor`), and
double-check returned proofs in both the worker view and the real chapter kernel.

**Opaque book definitions with explicit equations.** Rather than exposing book definition bodies to
closer workers, `Projection.install` first adds one checked defining equation `E(d)` per book
definition in `real` (`Projection.definition`), then projects every theorem as a postulate, every
definition as an opaque postulate plus its equation postulate (`Projection.symbol`), and every
inductive as an atomic family (`FamilyPlan`). Any type whose restored kernel form differs from
`type` after `worker.form` receives a checked `EquationReadback.bridge` realizer so readback
remains kernel-sound.

**Two-kernel witness check (`checkProof`).** A proof returned by a closer worker is first compiled
and checked inside the worker `ViewPrefix`, optionally recovered through `target.recover?`,
translated back to `real` via `p.names.inverse` (with `bridge.backward` if equation repair changed
the presented goal), and finally checked by `p.real.checkWitness` against the real `claim`.

**Parts.** `Selection` and `Projection` hold chapter-wide projection state; `Projection.definition`,
`symbol`, `includeUnit`, and `install` populate the shared prefix; `view`, `viewFor`, and
`withRecords` serve individual closer requests and install returned auxiliaries.
-/
namespace ArtaEngine.HelperProjection
open Core
open Lean (Name NameMap NameSet)
open HelperInterface (Origin)

/-- The shaper fixes the declaration, its module arguments at the formal
universes, and the sort of the type remaining after those arguments. -/
structure Selection (I : Frozen) where
  source : Name
  position : HelperInterface.Origin
  levels : Array Name
  arguments : Array (Class levels.size × Tm I levels.size [])
  sort : Level levels.size
  instanceIndex : Nat := 0

/-- A chapter shares its checked real equations, bodyless worker prefix, and
the inverses of its selected symbols across all its closer requests. -/
structure Projection (I : Frozen) where
  private mk ::
  real : Kernel
  inclusion : Inclusion I real.interface
  private worker : ViewPrefix
  private names : Names real.interface
  private rules : List (Name × Name)
  private order : SelectionOrder

/-- Install E(d) once per definition, before projecting any of its instances.
The adapter obtains the value from the same real kernel as the owner. -/
private def Projection.definition (base : Kernel) (selections : Array (Selection base.interface)) :
    Work {real : Kernel // Inclusion base.interface real.interface} := do
  let mut owners : NameMap Nat := {}
  let mut steps : Array (GeneratedDeclaration base.interface .projection) := #[]
  for s in selections do
    let g ← base.interface.resolve s.source
    let o := s.position
    unless g.header.origin == .book o.book o.chapter o.declaration do
      Work.engineFault s!"book position differs at {s.source}"
    unless s.levels == (← base.levelParameters s.source) do Work.engineFault s!"universe parameters differ at {s.source}"
    match g.header.kind with
    | .definition =>
      if let some count := owners.find? s.source then
        unless count == s.arguments.size do Work.engineFault s!"different module envelopes at {s.source}"
      else
        owners := owners.insert s.source s.arguments.size
        let site := MemberSite.equation o 0
        steps := steps.push ⟨site, s.levels, fun J _ => do
          let owner ← J.resolve s.source
          if h : owner.header.origin == .book o.book o.chapter o.declaration then
            Work.spend s.arguments.size
            return .equation owner h (s.arguments.map Prod.fst) s.sort
          else Work.engineFault s!"lost book position at {s.source}"⟩
    | .theorem | .inductive => pure ()
    | _ => Work.engineFault s!"unsupported book declaration {s.source}"
  Work.spend steps.size
  base.extend steps.toList

private def typeAt (k : Kernel) (name : Name) (u : Nat) : Work (Tm k.interface u []) := do
  let ⟨v, t⟩ ← k.declaration name .type
  if h : v = u then return h ▸ t
  else Work.engineFault s!"wrong arity at {name}"

/-- Resolve `(symbol, equation)` pairs into `Global` handles in `p.interface`. -/
private def resolveRules (p : ViewPrefix) (rules : List (Name × Name)) :
    Work (Array (Global p.interface × Global p.interface)) :=
  Work.forWorklist rules #[] fun (symbol, equation) rest found => do
    return (rest, found.push (← p.interface.resolve symbol, ← p.interface.resolve equation))

/-- Register `b` in `names` after verifying `b.source` does not collide with the host signature and
`b.symbol` does not already exist in the real chapter signature. -/
private def Projection.bind {I : Frozen} (p : Projection I) (names : Names p.real.interface)
    (b : Binding p.real.interface) := do
  if (← p.worker.interface.find? b.source).isSome then
    Work.engineFault s!"book identity overlaps the host: {b.source}"
  if (← p.real.interface.find? b.symbol).isSome then
    Work.engineFault s!"generated identity already belongs to the real signature: {b.symbol}"
  names.bind b

/-- Project one declaration or equation `source` (specialized with `s.arguments` dictionaries) as a
postulate `symbol` in `p.worker`, recording any `EquationReadback.bridge` realizer and returning
its worker-side dependency names. -/
private def Projection.symbol {I : Frozen} (p : Projection I) (s : Selection I)
    (source symbol : Name) (sort : Level s.levels.size) (treeLimit : Nat) : Work (Projection I × Array Name) := do
  let mut type ← typeAt p.real source s.levels.size
  let mut dictionaries := #[]
  for (cls, raw) in s.arguments do
    let dict ← p.inclusion.term raw
    let .bind .pi id _ domain rest ← type.view | Work.engineFault s!"module arguments exceed the type of {source}"
    let ctx ← Ctx.empty
    discard <| ctx.define (p.real.formation ctx) id .anonymous false domain dict cls
    type ← rest.instantiate dict
    dictionaries := dictionaries.push dict
  let raw ← p.names.present (J := p.worker.interface) type
  let presented ← p.worker.form (← resolveRules p.worker p.rules) symbol raw
  let restored ← p.names.restore presented
  let conversion ← EquationReadback.bridge (p.real.checkCandidate .engine) sort type restored
  let realizer ← conversion.mapM fun bridge => do
    Work.spend s.levels.size
    let head ← Tm.global source (Array.ofFn fun i : Fin s.levels.size => .param i)
    bridge.forward (← dictionaries.foldlM (init := head) fun f a => Tm.build (.app f a))
  let names ← p.bind p.names ⟨source, symbol, s.levels.size, dictionaries, realizer⟩
  let o := s.position
  let next ← p.worker.add (.postulate ⟨symbol, _, s.levels.toVector, presented⟩) o.book o.chapter o.declaration treeLimit
  let deps ← if p.names.hasSpecializations || !s.arguments.isEmpty then pure (← raw.references).globals
    else if source == s.source then p.names.directRoots (← p.real.unitReferences source)
    else pure #[]
  return ({p with names, worker := next}, deps)

/-- Project one selected book theorem, definition (+ defining equation), or inductive family into
`p.worker` and register its unit in `p.order`. -/
private def Projection.includeUnit {I : Frozen} (p : Projection I) (s : Selection I) (treeLimit : Nat) :
    Work (Projection I) := do
  let d ← p.real.interface.resolve s.source
  let o := s.position
  let symbol := o.symbol s.instanceIndex
  match d.header.kind with
  | .theorem => do
    let (p, refs) ← p.symbol s s.source symbol .zero treeLimit
    return {p with order := ← p.order.add o s.instanceIndex #[symbol] refs}
  | .definition =>
    let (p, deps) ← p.symbol s s.source symbol s.sort treeLimit
    let equation := o.equation
    let eqSymbol := o.equationSymbol s.instanceIndex
    let (p, rhs) ← p.symbol s equation eqSymbol .zero treeLimit
    let order ← p.order.add o s.instanceIndex #[symbol, eqSymbol] (deps ++ rhs)
    return {p with rules := (symbol, eqSymbol) :: p.rules, order}
  | .inductive =>
    unless s.arguments.isEmpty do Work.engineFault s!"expected an unapplied inductive unit at {s.source}"
    let plan ← familyPlan p.real d s.instanceIndex
    let names ← Work.forArray plan.members p.names fun (g, target) names => do
      return .yield (← p.bind names ⟨g.header.name, target, g.header.arity, #[], none⟩)
    let worker ← p.worker.addFamily plan.members (fun _ => plan.record p.real names.present)
      o.book o.chapter o.declaration treeLimit
    let mut deps := #[]
    for (g, _) in plan.members do
      if g.header.kind != .recursor then
        let member ← if names.hasSpecializations then do
          let ⟨_, type⟩ ← p.real.declaration g.header.name .type
          pure (← (← names.present (J := worker.interface) type).references).globals
        else names.directRoots (← p.real.unitReferences g.header.name)
        deps := deps ++ member
    return {p with worker, names, order := ← p.order.add o s.instanceIndex (plan.members.map Prod.snd) deps}
  | _ => Work.engineFault s!"unsupported book declaration {s.source}"

/-- Build once on the chapter allowance. Every later request sees the already
installed equations and the shared encoding of each worker unit. -/
def Projection.install (base host : Kernel) (selections : Array (Selection base.interface)) (treeLimit : Nat) :
    Work (Projection base.interface) := Work.ofEngine do
  let ⟨real, inclusion⟩ ← definition base selections
  let start : Projection base.interface := ⟨real, inclusion, .start host, .empty real.interface, [], .empty⟩
  Work.forArray selections start fun s p => do
    Work.spend
    return .yield (← p.includeUnit s treeLimit)

/-- Fix the worker entries for one request. A checked value returns to the
chapter only after both the worker and the real kernel have accepted it. -/
def Projection.view {I : Frozen} (p : Projection I) (seeds : Array Name)
    (forward fieldFactories : NameSet := {}) : Work (Closer.View p.real.interface) :=
  Work.ofEngine do
    let worker ← p.worker.select seeds
    let rules ← Work.forWorklist p.rules #[] fun (symbol, equation) rest found => do
      let some g ← worker.interface.find? symbol | return (rest, found)
      return (rest, found.push (g, ← worker.interface.resolve equation))
    let (accessors, factories) ← if forward.isEmpty then pure (#[], ({} : NameSet)) else
      Work.forArray rules (#[], ({} : NameSet)) fun (g, eq) (out, fields) => do
        Work.spend
        let some name := p.names.source? g.header.name | Work.engineFault "missing source of a book equation"
        if !forward.contains name then return .yield (out, fields)
        return .yield (out.push (g, eq), if fieldFactories.contains name then fields.insert g.header.name else fields)
    let present {u : Nat} (t : Tm p.real.interface u []) :=
      do worker.form rules `goal (← p.names.present t)
    return {
      V := worker.interface, entries := worker.entries, present
      forwardClaim := worker.forwardClaim accessors factories
      forwardOperand := worker.forwardOperand accessors factories
      checkAuxiliary := fun name type value => worker.checkWitness .submitted type value name
      reduction := fun J {_} => worker.reduction J
      multiple := p.names.multiple
      credit := p.names.credit
      checkProof := fun name claim target proof => do
        let projected ← proof.compile target.type (fun {W} => Rebase.inclusion W worker.interface) WitnessTerm.ofTerm
        worker.checkWitness .submitted target.type projected name
        let original ← match target.recover? with
          | none => pure proof
          | some recover => do
            let checked ← recover projected.term
            worker.checkCandidate .submitted target.original checked name
            pure (.assembled checked)
        let header ← p.names.restore target.original
        let restored ← original.compile header p.names.inverse fun term => do WitnessTerm.ofTerm (← p.names.restore term)
        let conversion ← EquationReadback.bridge (p.real.checkCandidate .engine) .zero claim header
        let value ← match conversion with
          | none => pure restored
          | some bridge => do WitnessTerm.ofTerm (← bridge.backward restored.term)
        p.real.checkWitness .submitted claim value name
        return (value, projected.term) }

/-- The reader supplies the formed telescope, goal and written premises. Roots refer to
dictionary-specialized symbols before equation repair. Only the selected units reach the wire. -/
def Projection.viewFor {I : Frozen} {u : Nat} {s : Scope} (p : Projection I)
    (q : Closer.ScopedRequest p.real.interface u s) : Work (Closer.View p.real.interface) := Work.ofEngine do
  let roots := p.names.roots (u := u) p.worker.interface
  let mut names ← roots (← q.ctx.close .type q.goal)
  if let .brackets _ premises := q.call then
    for operand in premises.terms do
      -- The closed goal already contributed every binder domain and local definition.
      let used ← if p.names.hasSpecializations then roots (← q.ctx.close .value operand)
        else p.names.directRoots (← operand.references).globals
      names := names ++ used
  -- Elected dictionaries are presented in the signature already fixed by the written call.
  p.view (← p.order.select names) q.forward q.fieldFactories

/-- Install the private theorem records in the real chapter, restoring each book
global at its applied universes. A caller receives only the resulting checked prefix. -/
def Projection.withRecords {I : Frozen} {α : Type} {slot : BinderId} {ps : Array Name} {s : Scope}
    (p : Projection I) (site : Closer.RecordSite) (source : CandidateSource)
    (w : Closer.Wire.DecodedWitness slot ps s) (claim : Tm p.real.interface ps.size [])
    (use : (next : Kernel) → Inclusion p.real.interface next.interface → WitnessTerm next.interface ps.size [] → Work α) :
    Work α := Closer.Verify.withCheckedAuxiliaries p.real site source w claim use p.names.inverse

end ArtaEngine.HelperProjection
