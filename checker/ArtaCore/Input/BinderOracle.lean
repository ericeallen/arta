import ArtaCore.RecordFuzzer

/-! Differential checks at an authored binder. The source parser supplies the
byte slices and their paths. The checked derivation supplies the objects to
compare. No observation made inside the checker's reader supplies an input. -/

namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

structure PointwiseBinder where
  index : Name
  fact : Name
  membership : Bool

structure SourceBinder where
  path : Array Nat
  name : Name
  collection : String
  pointwise : Option PointwiseBinder := none
  /-- A Choose writes a property, a Let writes only the collection. -/
  property : Option String

private def nativeMatches (i : Interface) (parent : CheckedJudgment) (ctx : Telescope)
    (source : String) (expected : Option Expr) (actual : Expr) : TermElabM Bool := do
  let tree ← Lean.ofExcept (Lean.Parser.runParserCategory i.ambient `term source)
  -- The independent elaborator must pass the book's kind screen too.
  (NativeReading.checkKinds i tree).run' {}
  let marked := FVarIdSet.ofArray (parent.equationMarks.map Prod.fst)
  let observed ← withOptions (·.setBool `artaCore.compareNative true) <|
    NativeOracle.observe i.ambient parent.signature ctx ctx marked source expected
  let some (.ok native) := observed | return false
  RecordFuzzer.matchesNativeReading native.term (actual.abstract ctx.getFVars) #[] native.universeEquations

private def judgmentAt (judgments : Array CheckedJudgment) (path : Array Nat) :
    TermElabM CheckedJudgment := do
  let some j := judgments.find? fun j => j.path == path &&
      !j.rule.startsWith "O-" && !j.rule.startsWith "J-"
    | throwError "source binder: missing proof at {path}"
  return j

/-- Check the original range in the preceding telescope extended by the index.
The property sees the chosen function too. Its argument, the membership's element
and the domain supplied by the cited universal fact are checked independently. -/
private def verifyPointwise (i : Interface) (parent : CheckedJudgment) (fn : LocalDecl)
    (point : PointwiseBinder) (range property : String) (claim : Expr) : TermElabM Unit := do
  let outer := parent.telescope
  let some fact := outer.findFromUserName? point.fact | throwError "source binder: missing universal fact"
  let .forallE _ indexType _ _ ← withLCtx outer #[] <| whnf fact.type
    | throwError "source binder: the cited fact is not universal"
  let .forallE _ domain body _ := fn.type.consumeMData | throwError "source binder: expected a function"
  let .forallE _ propDomain prop _ := claim.consumeMData | throwError "source binder: expected a universal property"
  unless sameTerm domain indexType && sameTerm propDomain indexType do
    throwError "source binder: index type differs from the cited fact"
  let (indexed, k) ← (addVariable outer point.index indexType).run' {}
  let inner := (outer.addDecl fn).mkLocalDecl k.fvarId! point.index indexType
  let condition := prop.instantiate1 k
  if ← nativeMatches i parent indexed range none (body.instantiate1 k) then
    unless ← nativeMatches i parent inner property (some (.sort .zero)) condition do
      throwError "source binder: pointwise property differs"
  else
    unless point.membership && condition.isAppOfArity ``And 2 do throwError "source binder: pointwise range differs"
    let member := condition.appFn!.appArg!
    let args := member.getAppArgs
    unless member.isAppOfArity ``Membership.mem 5 && args[4]! == mkApp fn.toExpr k &&
        (← nativeMatches i parent indexed range none args[3]!) &&
        (← nativeMatches i parent inner property (some (.sort .zero)) condition.appArg!) do
      throwError "source binder: pointwise membership or property differs"

/-- S1 and S39 read the collection before binding the element and the property
afterwards. Reconstruct both inputs from the enclosing proof judgment and the
authored strings, independently of where the reader logged a successful call. -/
def verifySourceBinders (i : Interface) (binders : Array SourceBinder)
    (judgments : Array CheckedJudgment) : TermElabM Unit := do
  for b in binders do
    let parent ← judgmentAt judgments b.path
    let choose := b.property.isSome
    unless parent.rule == (if choose then "Choose" else "Let") do
      throwError "source binder: {b.name} belongs to a different rule"
    let child ← judgmentAt judgments (b.path.push (if choose then 1 else 0))
    let xs := parent.telescope.getFVarIds
    let ys := child.telescope.getFVarIds
    unless ys.extract 0 xs.size == xs && ys.size == xs.size + (if choose then 2 else 1) do
      throwError "source binder: unexpected continuation telescope for {b.name}"
    let element := child.telescope.get! ys[xs.size]!
    unless b.name == element.userName do throwError "source binder: expected {b.name}, got {element.userName}"
    let inner := parent.telescope.addDecl element
    let actualProperty := if choose then some (child.telescope.get! ys.back!).type else none
    if let some point := b.pointwise then
      let some property := b.property | throwError "source binder: missing pointwise property"
      verifyPointwise i parent element point b.collection property actualProperty.get!
      continue
    -- A type domain is the binder's type. Let also admits the carrier of a
    -- collection, read at a sort if the goal has no membership premise.
    let asDomain ← nativeMatches i parent parent.telescope b.collection none element.type
    if asDomain then
      if let some property := b.property then
        unless ← nativeMatches i parent inner property (some (.sort .zero)) actualProperty.get! do
          throwError "source binder: stated property of {b.name} differs"
      continue
    let membership ← match b.property, actualProperty with
      | some property, some claim => do
        unless claim.isAppOfArity ``And 2 && (← nativeMatches i parent inner property
            (some (.sort .zero)) claim.appArg!) do
          throwError "source binder: stated property of {b.name} differs"
        pure claim.appFn!.appArg!
      | _, _ => do
        if ← nativeMatches i parent parent.telescope b.collection (some (.sort (← mkFreshLevelMVar))) element.type then
          continue
        unless child.rule == "Suppose" do throwError "source binder: missing membership for {b.name}"
        let body ← judgmentAt judgments (b.path.push 0 |>.push 0)
        let some hypothesis := body.telescope.lastDecl | throwError "source binder: missing membership premise"
        pure hypothesis.type
    let args := membership.getAppArgs
    unless membership.isAppOfArity ``Membership.mem 5 && args[4]! == element.toExpr &&
        (← nativeMatches i parent parent.telescope b.collection none args[3]!) do
      throwError "source binder: collection `{b.collection}` differs at {b.name}"

end ArtaCore.Input.Parser
