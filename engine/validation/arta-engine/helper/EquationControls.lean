module
import Lean.Environment
import all ArtaEngine.Core.Adapter
import ArtaEngine.HelperEquation
import ArtaEngine.HelperNames
import FixtureView

open Lean (Name)
open ArtaEngine.Core ArtaEngine.HelperProjection

#check_failure (fun owner => (MemberSite.equation owner 0 : MemberSite .reading))
#check_failure (fun owner => (MemberSite.equation owner 0 : MemberSite .candidate))
#check_failure (fun {I u} (owner : ArtaEngine.HelperInterface.Origin) (t v : Tm I u []) =>
  (GeneratedTerms.theoremBody t v : GeneratedTerms I u (.equation owner)))

private def readAt (a : Arena .declarations) (I : Frozen) (u : Nat) (n : Name) (part : DeclPart) :
    Work (Tm I u []) := do
  let ⟨arity, term⟩ ← a.declaration I n part
  if h : arity = u then return h ▸ term
  else Work.engineFault s!"wrong fixture arity for {n}"

/-- The module envelope and the sort of the remaining type are inputs supplied
by the shaper. The independent reference enters only at the final comparison. -/
private structure Example where
  owner : Name
  reference : Name
  arity : Nat
  holes : Array (Class arity)
  sort : Level arity

private def compareRecord {I : Frozen} (a : Arena .declarations) (e : Example) (levels : Array Name)
    (statement proof : Tm I levels.size []) : Work Unit := do
  let record := Record.theorem ⟨e.reference, _, levels.toVector, statement⟩ proof
  let generated ← Codec.viewEntryArena record 1000000
  unless ← generated.sameRecord a e.reference .exact do
    Work.engineFault s!"the checked equation for {e.owner} differs from {e.reference}"

private def compareEquation (a : Arena .declarations) (k : Kernel) (e : Example) : Work Unit := do
  let owner ← k.interface.resolve e.owner
  let ps := (← a.recordView e.owner).levelParams
  if h : e.arity = owner.header.arity then
    let type ← readAt a k.interface owner.header.arity e.owner .type
    let value ← readAt a k.interface owner.header.arity e.owner .transparentValue
    let eqn ← definingEquation owner k.formation type value (h ▸ e.holes) (h ▸ e.sort)
    k.checkCandidate .engine eqn.statement eqn.proof
    if arity : ps.size = owner.header.arity then
      compareRecord a e ps (arity.symm ▸ eqn.statement) (arity.symm ▸ eqn.proof)
    else Work.engineFault s!"wrong parameter names for {e.owner}"
  else Work.engineFault s!"wrong parameter count for {e.owner}"

private def equationBatch (k : Kernel) (owner : Name) (position : ArtaEngine.HelperInterface.Origin)
    (levels : Array Name) (holes : Array (Class levels.size)) (sort : Level levels.size) :
    ExtensionBatch k :=
  .ofDeclarations (p := .projection) [⟨.equation position 0, levels, fun J _ => do
    let d ← J.resolve owner
    if atOwner : d.header.origin == .book position.book position.chapter position.declaration then
      return .equation d atOwner holes sort
    else Work.engineFault s!"fixture has the wrong book position for {owner}"⟩]

private def checkInstalled (a : Arena .declarations) (k : Kernel) (e : Example) (i : Nat) : Work Kernel := do
  let ps := (← a.recordView e.owner).levelParams
  let position : ArtaEngine.HelperInterface.Origin := ⟨0, 0, i⟩
  if h : e.arity = ps.size then
    let next ← k.extend (equationBatch k e.owner position ps (h ▸ e.holes) (h ▸ e.sort))
    let name := ((((`Arta.Equation).num 0).num 0).num i).num 0
    let eqn ← next.val.interface.resolve name
    unless eqn.header.kind == .theorem && eqn.header.origin == .equation 0 0 i 0 &&
        !eqn.header.transparent && eqn.header.arity == ps.size do
      Work.engineFault s!"wrong installed equation header for {e.owner}"
    let some (.thmInfo actual) := next.val.env.toKernelEnv.find? name
      | Work.engineFault s!"the kernel lacks the proved equation of {e.owner}"
    unless actual.levelParams == ps.toList do Work.engineFault s!"wrong native universes at {name}"
    let type ← Adapter.scopedTerm next.val.interface ps.toVector name actual.type
    let proof ← Adapter.scopedTerm next.val.interface ps.toVector name actual.value
    compareRecord a e ps type proof
    let expected ← readAt a k.interface ps.size e.reference .type
    let transported ← next.property.term expected
    let ⟨arity, stored⟩ ← next.val.declaration name .type
    if ar : arity = ps.size then
      unless ← transported.sameKernel (ar ▸ stored) do Work.engineFault s!"wrong transported statement for {name}"
    else Work.engineFault s!"wrong stored arity for {name}"
    let call : Tm next.val.interface ps.size [] ← Tm.global name (Array.ofFn fun j : Fin ps.size => .param j)
    next.val.checkCandidate .engine transported call
    return next.val
  else Work.engineFault s!"wrong fixture universe count at {e.owner}"

private def expectFault {α : Type} (reason : String) (act : Work α) : IO Unit := do
  match act.run 1000000 with
  | .unavailable (.engine why) => unless why == reason do throw (IO.userError why)
  | _ => throw (IO.userError s!"expected engine fault: {reason}")

private def need {α : Type} (act : Work α) : IO α := do
  match act.run 100000000 with
  | .ok (a, _) => return a
  | .refused why => throw (IO.userError why.message)
  | .unavailable why => throw (IO.userError (reprStr why))

private def examples : Array Example :=
  let one : Level 0 := .succ .zero
  let u : Level 1 := .param 0
  let dependent := #[Class.data u.succ, .data u]
  #[⟨`HelperFixture.D, `EquationReference.eqD, 0, #[], one⟩,
    ⟨`HelperFixture.A, `EquationReference.eqA, 0, #[], one.succ⟩,
    ⟨`HelperFixture.x, `EquationReference.eqX, 0, #[], one⟩,
    ⟨`HelperFixture.pick, `EquationReference.eqPick, 1, #[], .imax u.succ u⟩,
    ⟨`HelperFixture.specialized, `EquationReference.eqSpecialized, 0, #[.data one], one⟩,
    ⟨`EquationReference.aliasPick, `EquationReference.eqAliasPick, 1, dependent, u⟩,
    ⟨`EquationReference.keep, `EquationReference.eqKeep, 1, dependent, u⟩]

public def main (args : List String) : IO Unit := do
  let [exporter] := args | throw (IO.userError "expected the pinned leanexport executable")
  let dump ← IO.Process.output {
    cmd := exporter
    args := #["EquationReference", "--"] ++ examples.map (·.reference.toString) }
  unless dump.exitCode == 0 do throw (IO.userError s!"leanexport failed ({dump.exitCode}): {dump.stderr}")
  let a ← need (Arena.read .declarations 1000000 dump.stdout)
  let owners := examples.map (·.owner)
  let origin (n : Name) : Origin := match owners.idxOf? n with
    | some i => .book 0 0 i
    | none => .host
  let k ← need (← FixtureKernel.install need dump.stdout 1000000 origin owners.contains)
  for e in examples do
    need (compareEquation a k e)
    IO.println s!"{e.owner}: exact theorem statement, universe parameters and proof"
  let base ← need (← FixtureKernel.install need dump.stdout 1000000 origin (fun _ => false))
  let mut chapter := base
  for h : i in [:examples.size] do
    chapter ← need (checkInstalled a chapter examples[i] i)
    IO.println s!"{examples[i].owner}: checked theorem in the extended kernel and interface"
  let pos : ArtaEngine.HelperInterface.Origin := ⟨0, 0, 0⟩
  let name := pos.equation
  unless !base.env.contains name && ((base.interface.resolve name).run 100 matches .refused _) do
    throw (IO.userError "extension changed the preceding kernel")
  expectFault s!"reserved equation name already declared: {name}"
    (chapter.extend (equationBatch chapter `HelperFixture.D pos #[] #[] (.succ .zero)))
  expectFault s!"kernel rejected defining equation {name}"
    (base.extend (equationBatch base `HelperFixture.D pos #[] #[] .zero))
  expectFault "equation universe parameters differ from HelperFixture.pick"
    (base.extend (equationBatch base `HelperFixture.pick ⟨0, 0, 3⟩ #[`different] #[] (.param 0)))
