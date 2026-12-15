import ArtaCore.Host

/-! An independent native elaboration for differential tests. It takes the text,
scope and expected type at the entrance to a read, before any later string or
certificate can supply information. It does not invoke the Arta reader. -/
namespace ArtaCore.NativeOracle
open Lean Meta Elab Term

register_option artaCore.compareNative : Bool := {
  defValue := false, descr := "Collect isolated native readings for the record fuzzer" }

private def locals (ctx : Telescope) : Array Expr :=
  ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr

mutual
private partial def readOne (ambient : Environment) (allowed : Signature)
    (ctx reference : Telescope) (marked : FVarIdSet) (text : String)
    (expected : Option Expr) : TermElabM Expr := do
  let tree ← ofExcept <| Parser.runParserCategory ambient `term text
  let declarations := (ctx.foldl (init := []) fun ds d => d :: ds).reverse
  withLCtx ctx #[] <| withLocalInstances declarations do
    let tree ← resolve ambient allowed reference marked tree
    -- Lean's `elabTermEnsuringType` order: the expected type is unified before
    -- end-of-read synthesis applies any default instance. Only this string's
    -- problems are pending, and a stuck one leaves the string without a reading.
    let outerPending := (← get).pendingMVars
    modify fun state => {state with pendingMVars := []}
    try
      let value ← if expected.any Expr.isSort then elabType tree else elabTerm tree expected
      let term ← ensureHasType expected value
      synthesizeSyntheticMVars (postpone := .partial)
      unless (← get).pendingMVars.isEmpty do
        throwError "native elaboration of `{text}` is stuck"
      let term ← instantiateMVars term
      if term.hasExprMVar then throwError "native elaboration left a hole in `{text}`"
      return term
    finally
      modify fun state => {state with pendingMVars := outerPending}

private partial def resolve (ambient : Environment) (allowed : Signature)
    (reference : Telescope) (marked : FVarIdSet) (s : Syntax) : TermElabM Syntax := do
  if s.getKind == `«term‹_›» then
    let some text := s[1].reprint | throwError "missing quoted source"
    let some fact ← withoutModifyingState do
      setPostponed {}
      let formula ← readOne ambient allowed reference reference marked text (some (.sort .zero))
      quotedFact? (← instantiateReadingTelescope reference) formula
      | throwError "native quotation names no fact"
    return (← exprToSyntax fact.toExpr).raw
  if s.isIdent then
    let n := s.getId
    if n.getRoot == `this then
      let last ← withLCtx reference #[] <| reference.foldlM (init := none) fun found d => do
        if !d.isLet && !marked.contains d.fvarId && (← isProp d.type) then return some d
        return found
      let some fact := last | throwError "native `this` names no fact"
      return (n.components.drop 1).foldl (init := (← exprToSyntax fact.toExpr).raw) fun base field =>
        mkNode ``Lean.Parser.Term.proj #[base, mkAtom ".", mkIdent field]
    let candidates := ResolveName.resolveGlobalName ambient (← getOptions)
      (← getCurrNamespace) (← getOpenDecls) n
    if let .ident info raw _ _ := s then
      return .ident info raw n <| (candidates.filter fun p => allowed.contains p.1).map
        fun (name, fields) => .decl name fields
  if s.isOfKind ``Lean.Parser.Term.namedArgument then
    return s.setArg 3 (← resolve ambient allowed reference marked s[3])
  if let .node info kind args := s then
    return .node info kind (← args.mapM (resolve ambient allowed reference marked))
  return s
end

/-- The earlier universal fact determines the index type of a pointwise choice. -/
structure PointwiseSource where
  index : Name
  fact : Name
  property : String

def PointwiseSource.formula (source : PointwiseSource) : String :=
  s!"∀ {source.index}, {source.property}"

/-- Restore the elaborator even on failure. Capture the input and output
under the same native universe assignment, abstracted over the same locals. -/
def observe (ambient : Environment) (allowed : Signature) (ctx reference : Telescope)
    (marked : FVarIdSet) (text : String) (expected : Option Expr)
    (pointwise : Option PointwiseSource := none) :
    TermElabM (Option (Except String NativeObservation)) := do
  unless artaCore.compareNative.get (← getOptions) do return none
  let saved ← Term.saveState
  try
    setPostponed {}
    let term ← withEnv ambient <| Term.withoutErrToSorry do
      if let some source := pointwise then
        let outer := ctx.pop
        let some premise := outer.findFromUserName? source.fact | throwError "pointwise source is missing"
        let .forallE _ domain _ _ ← withLCtx outer #[] <| whnf premise.type
          | throwError "pointwise source is not universal"
        withLCtx ctx #[] <| withLocalDeclD source.index domain fun index => do
          let inner ← getLCtx
          let body ← readOne ambient allowed inner inner marked source.property (some (.sort .zero))
          mkForallFVars #[index] body
      else readOne ambient allowed ctx reference marked text expected
    unless ← processPostponed (mayPostpone := true) (exceptionOnFailure := true) do
      throwError "inconsistent native universe constraints"
    let equations ← (← getPostponed).toArray.mapM fun constraint => do
      return (← instantiateLevelMVars constraint.lhs, ← instantiateLevelMVars constraint.rhs)
    let telescope ← instantiateReadingTelescope ctx
    let xs := locals telescope
    -- An expected-type metavariable can resolve to a local during this read.
    -- Abstract that local only after applying the native assignment.
    let expectedType ← instantiateMVars (expected.getD (.sort .zero))
    let input := telescope.mkForall xs expectedType false
    return some (.ok {input, term := (← instantiateMVars term).abstract xs, universeEquations := equations})
  catch error =>
    Arta.ResourceLimit.rethrow error
    return some (.error (← error.toMessageData.toString))
  finally saved.restore (restoreInfo := true)

end ArtaCore.NativeOracle
