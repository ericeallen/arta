import ArtaCore.Input.SectionOrigins
import ArtaCore.Input.StatementWorker
import ArtaReader.Standing

/-! Read a standing sentence at its original command boundary and compare its
parameters with the native section-variable declarations introduced there. -/
namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

/-- Read the telescope introduced by one standing declaration in its original scope.
The closed proposition at the end uses no signature constants. It puts every written
supposition in precisely the position it occupies in a theorem heading. -/
def readStandingDeclaration (i : Interface) (declarations : HeadingLayouts)
    (outer : Telescope) (stx : Syntax) :
    TermElabM (Array Arta.Preamble.Parameter × Expr) := do
  unless stx.isOfKind ``Arta.Standing.throughout do
    throwErrorAt stx "no standing declaration at this position"
  declarations.check stx
  let i := withProseReading i
  let lets := Arta.Standing.nodesOf ``Arta.Standing.standingLet stx
  let suppositions := Arta.Standing.nodesOf ``Arta.Standing.standingSuppose stx
  for clause in lets do
    let groups := Arta.Binders.groupsOf clause[1]
    unless groups.size == 1 && groups.all (fun g => g.names.size == 1 && (g.domain matches .noun ..)) &&
        (Arta.Binders.suchThat? clause[1]).isNone do
      throwErrorAt clause (outsidePrototype "standing binders" "this Throughout binding")
  for clause in suppositions do
    unless clause[2][0].getSepArgs.size == 1 do
      throwErrorAt clause (outsidePrototype "standing binders" "several Throughout suppositions")
  (do for clause in lets ++ suppositions do visitClause clause (screenFormulaKinds i)).run' {}
  let stx ← (NativeReading.restrictIdentifiers i i.signature stx).run' {}
  let parameters ← Arta.Standing.standingParameters (← Arta.Standing.itemsOf stx)
  if parameters.isEmpty then throwErrorAt stx "the Throughout sentence introduces no standing declaration"
  let binders ← parameters.mapM fun p => liftMacroM p.binder
  let conclusion ← withRef Syntax.missing `(∀ p : Prop, p → p)
  let formula ← `(∀ $binders*, $conclusion)
  let check : CheckM Expr := do
    let value ← readStatedSyntax i i.signature outer formula (some (.sort .zero))
      (headingParameters := parameters.size) (hypotheses := (parameters.filter (!·.isVariable)).map (·.type.raw))
    let mut earlier := outer
    let mut names := telescopeNames outer
    let mut remaining := value
    for p in parameters do
      let .forallE _ domain body info := remaining.consumeMData | throwError "missing standing binder {p.name}"
      names ← checkParameterName i earlier names p
      let id ← mkFreshFVarId
      earlier := earlier.mkLocalDecl id p.name.getId domain info
      remaining := body.instantiate1 (.fvar id)
    return value
  return (parameters, ← check.run' {generalizeOpenLevels := true})

end ArtaCore.Input.Parser

namespace ArtaCore.Input.ModuleReplay
open Lean Elab Term Meta

private def binderDomains : Nat → Expr → Option Expr
  | 0, _ => some (.sort .zero)
  | n+1, .forallE name type body info => (.forallE name type · info) <$> binderDomains n body
  | _, _ => none

/-- The UIDs introduced by this original sentence, in native binder order.
A later Throughout can replace earlier variables. Only the surviving earlier
variables are visible to the new declaration. -/
def Replay.readStandingAt (replay : Replay) (index : Nat) (interface : Interface)
    (declarations : HeadingLayouts) : HeadingReaderM (Array Name) := do
  let some frame := replay.commands[index]? | throwThe IO.Error <| .userError "missing standing declaration"
  let prior := frame.before.scopes.head!.varUIds
  let scope := frame.after.scopes.head!
  let earlier := scope.varUIds.takeWhile prior.contains
  let added := scope.varUIds.extract earlier.size scope.varUIds.size
  if added.isEmpty || added.any prior.contains then
    throwThe IO.Error <| .userError "the Throughout sentence did not introduce a consecutive group of binders"
  atCommand replay frame do
    let i := ArtaCore.Input.Parser.headingInterfaceAt interface (← getEnv)
    let (native, addedNames) ← Term.withAutoBoundImplicit <| Term.elabBinders scope.varDecls fun xs => do
      synthesizeSyntheticMVarsNoPostponing
      unless xs.size == scope.varUIds.size do throwError "section variables: missing native binder"
      let names ← (xs.extract earlier.size xs.size).mapM fun x => do
        return (← x.fvarId!.getDecl).userName
      let type ← Term.levelMVarToParam (← instantiateMVars ((← getLCtx).mkForall xs (.sort .zero) false))
      return (type, names)
    forallBoundedTelescope native earlier.size fun previous expected => do
      let outer ← getLCtx
      let sectionFVars := (earlier.zip previous).foldl (init := {}) fun vars (uid, x) => vars.insert uid x
      withTheReader Term.Context (fun c => {c with sectionFVars}) do
        let (parameters, read) ← ArtaCore.Input.Parser.readStandingDeclaration i declarations outer frame.command
        unless parameters.size == added.size do
          throwErrorAt frame.command "Throughout states {parameters.size} binders but introduces {added.size}"
        let some domains := binderDomains added.size read
          | throwErrorAt frame.command "Throughout did not read all its binder domains"
        unless ArtaCore.Input.Parser.sameHeadingType outer domains expected do
          throwErrorAt frame.command "the Throughout reading differs from the standing binders: {domains} versus {expected}"
        for (p, nativeName) in parameters.zip addedNames do
          let name := p.name.getId
          unless name.hasMacroScopes || name == nativeName do
            throwErrorAt p.name "the Throughout reading names {name}, but the section binder is {nativeName}"
        return added

/-- Screen the original standing sentences that remain in force, including an
active variable the theorem never mentions. Then identify the subset that Lean
put in the theorem's telescope. A binder-free identification changes only
reader state, through ArtaReader's registered adoption command in the replay. -/
def Replay.readStandingLayouts (replay : Replay) (target : Name) (interface : Interface)
    (declarations : HeadingLayouts) : HeadingReaderM (Array StandingBinder) := do
  let declaration ← replay.theoremCommand target
  let some frame := replay.commands[declaration.index]? | throwThe IO.Error <| .userError s!"no command for {target}"
  let active := frame.before.scopes.head!.varUIds
  let mut screened : NameSet := {}
  for (earlier, index) in (replay.commands.extract 0 declaration.index).zipIdx do
    unless earlier.command.isOfKind ``Arta.Standing.throughout do continue
    let previous := earlier.before.scopes.head!.varUIds
    let remaining := earlier.after.scopes.head!.varUIds.filter (fun uid => active.contains uid && !previous.contains uid)
    if !remaining.isEmpty then
      let introduced ← try replay.readStandingAt index interface declarations catch error : IO.Error =>
        let binders := ", ".intercalate (remaining.toList.map (·.eraseMacroScopes.toString))
        throwThe IO.Error <| .userError s!"standing binders {binders}: {error}"
      screened := introduced.foldl (·.insert ·) screened
  let used ← replay.standingBinders target
  for binder in used do
    unless active.contains binder.uid && screened.contains binder.uid do
      throwThe IO.Error <| .userError s!"section variable {binder.name} has no read Throughout sentence"
  return used

end ArtaCore.Input.ModuleReplay

namespace ArtaCore.Input
open Lean

def prepareStanding (input : ModuleReadingInput) : IO HeadingReadings :=
  prepareStatements input ModuleReplay.Replay.readStandingLayouts (fun env uid =>
    (Arta.Standing.standingPhrases.getState env |>.find? uid).map (·.words))

end ArtaCore.Input
