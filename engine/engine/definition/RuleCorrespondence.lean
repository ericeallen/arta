import Lean
import Arta.Rules
import ArtaEngine.Rules.Derivation

/-! # Rule correspondence check between engine clauses and metatheory

Verify during Definition generation (`checkedClauses`) that the engine's 3 `ReadId` and 21 `RuleId`
clauses match the released metatheory constructors in `Arta.Reading` and `Arta.Derivation`.
`checkRows` checks one-to-one constructor coverage, direct forwarding through public `read*`/`check*`
wrappers (`forwards`), WHNF premise-name order against the metatheory constructor (`operations`),
and matching `RuleId` indices on `ArtaEngine.Rules.Derivation` constructors (`results`). -/
namespace DefinitionPrint
open Lean Meta ArtaEngine.Rules

/-- One verified correspondence row pairing an engine `ReadId`/`RuleId`, its public wrapper, its
released metatheory constructor, its ordered executable operations, and its result constructor. -/
structure CheckedClause where
  row : Name
  wrapper : Name
  released : Name
  operations : List Name
  result : Name

private def operations (family row : Name) : Nat → Expr → MetaM (List Name)
  | 0, _ => throwError "{family}.{row}: clause does not end in assemble"
  | fuel + 1, program => do
    let app ← whnf program
    let some ctor := app.getAppFn.constName? | throwError "clause did not expose a constructor: {app}"
    unless ctor.getPrefix == family || ctor.getPrefix == family ++ row do throwError "unexpected clause operation {ctor}"
    let op := Name.mkSimple ctor.getString!
    if op == `assemble then return []
    let some next := app.getAppArgs.back? | throwError "{ctor} has no continuation"
    return op :: (← operations family row fuel next)

private def premises (ctor : Name) : MetaM (List Name) := do
  let c ← getConstInfoCtor ctor
  forallTelescope c.type fun xs _ => do
    let fields ← (xs.extract c.numParams xs.size).filterMapM fun x => do
      let d ← x.fvarId!.getDecl
      return if d.binderInfo.isExplicit || (← isProp d.type) then some d.userName else none
    return fields.toList

/-- Inspect the exported equation itself. The public arguments after the
six ambient binders must fill the matching operand constructor in order. -/
private def forwards (family row source : Name) : MetaM Name := do
  let isRead := family == ``ReadId
  let suffix := source.getString!.replace "_" ""
  let name := family.getPrefix ++ Name.mkSimple (if isRead then "read" ++ suffix.capitalize else "check" ++ suffix)
  let info ← getConstInfo name
  let some value := info.value? | throwError "{name} has no exposed equation"
  lambdaTelescope value fun xs body => do
    let eval := if isRead then ``evalRead else ``evalRule
    let operands := if isRead then ``ReadOperands else ``RuleOperands
    let args := body.getAppArgs
    let some tag := args[args.size - 2]? | throwError "{name} has no rule ID"
    let some input := args.back? | throwError "{name} has no operands"
    let fields := input.getAppArgs
    unless body.getAppFn.constName? == some eval && tag.getAppFn.constName? == some (family ++ row) &&
        input.getAppFn.constName? == some (operands ++ row) && fields.size == xs.size &&
        xs.all fields.contains && fields.extract 6 fields.size == xs.extract 6 xs.size do
      throwError "{name} did not forward its actual operands to the published rule: {body}"
  return name

/-- The private constructor has the same row name, and returns a derivation
indexed by that row. This also checks the indexed J-App and J-Tuple results. -/
private def results (ids : List Name) : MetaM (NameMap Name) := do
  let family ← getConstInfoInduct ``ArtaEngine.Rules.Derivation
  let mut found : NameMap Name := {}
  for ctor in family.ctors do
    let c ← getConstInfoCtor ctor
    let tag ← forallTelescope c.type fun _ t => do
      let some id := t.getAppArgs.back?.bind Expr.constName? | throwError "{ctor}: missing result index"
      return id
    unless ids.contains tag && tag.getString! == (privateToUserName ctor).getString! &&
        !found.contains tag do throwError "{ctor}: unexpected or repeated result index {tag}"
    found := found.insert tag ctor
  for id in ids do
    unless found.contains id do throwError "{id}: no derivation constructor"
  return found

private def checkRows (family table program : Name) (rows : List (Name × Name)) : MetaM (List CheckedClause) := do
  let info ← getConstInfoInduct family
  unless info.ctors == rows.map (fun (row, _) => family ++ row) do throwError "missing or extra {family} row"
  let sources := rows.map Prod.snd
  let some source := sources.head? | throwError "empty rule family {family}"
  let released ← getConstInfoInduct source.getPrefix
  unless sources.length == released.ctors.length && released.ctors.all sources.contains do
    throwError "incomplete correspondence with {source.getPrefix}"
  let core ← if family == ``RuleId then results info.ctors else pure {}
  let bound := (← getConstInfoInduct program).ctors.length + 1
  let checked ← rows.mapM fun (row, source) => do
    let wrapper ← forwards family row source
    let actual ← operations program row bound (← mkAppM table #[mkConst (family ++ row)])
    let fields ← premises source
    -- These input selections and typing witnesses belong to the released
    -- reading premise. They are additional executable steps in R-1.
    let expected := match source with
      | `Arta.Reading.written => fields ++ [`typed]
      | `Arta.Reading.suppliedAt => `expected :: fields
      | `Arta.Reading.suppliedInfer => `infer :: fields
      | _ => fields
    unless actual == expected do throwError "{source}: executable {actual} differs from {expected}"
    return ⟨family ++ row, wrapper, source, actual, (core.find? (family ++ row)).getD ``Sealed⟩
  -- The release orders the figures. The engine table orders the executable clauses.
  released.ctors.mapM fun c => do
    let some r := checked.find? (fun (r : CheckedClause) => r.released == c)
      | throwError "missing clause for {c}"
    return r

/-- Verify all 3 `ReadId` reading clauses and 21 `RuleId` proof clauses against `Arta.Reading` and
`Arta.Derivation`, returning them in released constructor order. -/
def checkedClauses : MetaM (List CheckedClause) := do
  let readings ← checkRows ``ReadId ``readClause ``ReadProgram
    [(`written, ``Arta.Reading.written), (`suppliedAt, ``Arta.Reading.suppliedAt),
     (`suppliedInfer, ``Arta.Reading.suppliedInfer)]
  let rules ← checkRows ``RuleId ``ruleClause ``RuleProgram
    [(`oJust, ``Arta.Derivation.O_Just), (`jTerm, ``Arta.Derivation.J_Term),
     (`aTerm, ``Arta.Derivation.A_Term), (`aComponentTerm, ``Arta.Derivation.A_ComponentTerm),
     (`showStep, ``Arta.Derivation.Show), (`letVar, ``Arta.Derivation.Let),
     (`oBlock, ``Arta.Derivation.O_Block), (`aHole, ``Arta.Derivation.A_Hole),
     (`aCloser, ``Arta.Derivation.A_Closer), (`aComponentJust, ``Arta.Derivation.A_Just),
     (`haveStep, ``Arta.Derivation.Have), (`sufficesStep, ``Arta.Derivation.Suffices),
     (`supposeStep, ``Arta.Derivation.Suppose), (`takeStep, ``Arta.Derivation.Take),
     (`chooseStep, ``Arta.Derivation.Choose), (`letDef, ``Arta.Derivation.LetDef),
     (`jApp, ``Arta.Derivation.J_App), (`jTuple, ``Arta.Derivation.J_Tuple),
     (`jCloser, ``Arta.Derivation.J_Closer), (`splitStep, ``Arta.Derivation.Split),
     (`casesStep, ``Arta.Derivation.Cases)]
  return readings ++ rules

end DefinitionPrint
