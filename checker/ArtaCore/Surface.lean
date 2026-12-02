import ArtaCore.Raw
import ArtaCore.ChainRelation

/-! The four translations from surface syntax to core terms. Reference and chain
readings are computed. Contradiction partners and projection paths are witnesses
inside a justification; their shape and resulting term are checked here. -/
namespace ArtaCore
open Lean Meta Elab Term

/-- The preliminary context walk uses open native expressions. The artifact
checker always reads each occurrence again with its universe record. -/
inductive FormulaReading where
  | provisional
  | checked
  deriving DecidableEq

def withReadingContext {α : Type} (i : Interface) (ctx : Telescope)
    (action : CheckM α) : CheckM α :=
  withEnv i.ambient <| withLCtx ctx #[] <|
    withNewLocalInstances (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 action

def FormulaReading.stated (reading : FormulaReading) (i : Interface) (sig : Signature)
    (ctx : Telescope) (text : String) (expected : Option Expr := none)
    (reference : Option Telescope := none) (formulaRoot : Option Bool := none) : CheckM Expr :=
  match reading with
  | .provisional => previewStated i sig ctx text expected reference formulaRoot
  | .checked => readStated i sig ctx text expected reference (formulaRoot := formulaRoot)

def FormulaReading.statedSyntax (reading : FormulaReading) (i : Interface) (sig : Signature)
    (ctx : Telescope) (tree : Syntax) (expected : Option Expr) (source : String)
    (pointwise : Option NativeOracle.PointwiseSource := none) : CheckM Expr :=
  match reading with
  | .provisional => previewStatedSyntax i sig ctx tree expected source (pointwise := pointwise)
  | .checked => readStatedSyntax i sig ctx tree expected (some source) (pointwise := pointwise)

def FormulaReading.infer (reading : FormulaReading) (i : Interface) (sig : Signature)
    (ctx : Telescope) (term : Expr) : CheckM Expr :=
  match reading with
  | .provisional => withReadingContext i ctx do instantiateMVars (← inferType term)
  | .checked => ArtaCore.infer i.ambient sig ctx term

def FormulaReading.isProp (reading : FormulaReading) (i : Interface) (sig : Signature)
    (ctx : Telescope) (term : Expr) : CheckM Bool :=
  match reading with
  | .provisional => withReadingContext i ctx (Meta.isProp term)
  | .checked => proposition i.ambient sig ctx term

namespace Surface

private def checkedProp (reading : FormulaReading) (i : Interface) (sig : Signature)
    (ctx : Telescope) (formula : Expr) : CheckM Expr := do
  match reading with
  | .checked => typed i.ambient sig ctx formula (.sort .zero)
  | .provisional =>
    unless ← reading.isProp i sig ctx formula do throwError "surface: expected a proposition"
  return formula

/-- Two identical tokens on different displayed lines must still have different
source ranges when the stated reader matches original occurrences. -/
private def atOffset (offset : Nat) (stx : Syntax) : Syntax :=
  stx.rewriteBottomUp fun node => match node.getInfo? with
    | some (.original lead start trail stop) =>
      node.setInfo (.original lead ⟨offset + start.byteIdx⟩ trail ⟨offset + stop.byteIdx⟩)
    | some (.synthetic start stop canonical) =>
      node.setInfo (.synthetic ⟨offset + start.byteIdx⟩ ⟨offset + stop.byteIdx⟩ canonical)
    | _ => node

private def displayedSyntax (i : Interface) (sig : Signature) (ctx : Telescope) :
    DisplayedFormula → Nat → CheckM Syntax
  | .line text, offset => do
    return atOffset offset (← parseRaw i sig ctx text (stated := true))
  | .relate left symbol right, offset => do
    unless Arta.isRelationIn i.ambient symbol do throwError "surface: invalid displayed relation {symbol}"
    let a ← displayedSyntax i sig ctx left (offset + 1)
    let b ← displayedSyntax i sig ctx right (offset + left.spelling.utf8ByteSize + symbol.utf8ByteSize + 5)
    -- The record stores the syntax tree's reprint. Delimit the operands in
    -- that spelling as well, so it can be read with the same grouping.
    let group (s : TSyntax `term) : CheckM Syntax := do return (← `(($s))).raw
    withEnv i.ambient <| Arta.relationSyntax symbol (← group ⟨a⟩) (← group ⟨b⟩) (mkAtom symbol)

/-- Read each original line with its own extent before assembling the native
notation. The stored spelling identifies the resulting reading in the record. -/
def readDisplayed (i : Interface) (sig : Signature) (ctx : Telescope) (source : DisplayedFormula)
    (reading : FormulaReading := .checked) : CheckM Expr := withStatedSource source.spelling do
  reading.statedSyntax i sig ctx (← displayedSyntax i sig ctx source 0) (some (.sort .zero)) source.spelling

/-- Parentheses and an explicit Prop ascription preserve the infix and its two operands. -/
private partial def relationTree (tree : Syntax) : Syntax :=
  if tree.isOfKind ``Lean.Parser.Term.paren || tree.isOfKind ``Lean.Parser.Term.typeAscription then
    relationTree tree[1]
  else tree

private def readLink (reading : FormulaReading) (i : Interface) (sig : Signature) (ctx : Telescope) (tree : Syntax)
    (source : String) : CheckM (Expr × ChainRelation.Link) := withStatedSource source do
  let infixTree := relationTree tree
  if infixTree.getNumArgs == 3 && infixTree[1].isAtom then
    let symbol := infixTree[1].getAtomVal.trimAscii.toString
    unless symbol == "↔" || Arta.hasRelationPrecedence i.ambient symbol do
      throwError "surface: {symbol} is outside the chain relation precedence band"
    let (formula, a, b) ← match reading with
      | .checked => readStatedOperands i sig ctx tree source infixTree[0] infixTree[2]
      | .provisional => liftM <| previewStatedOperands i sig ctx tree source infixTree[0] infixTree[2]
    return (formula, ← withReadingContext i ctx <| ChainRelation.atOperands symbol formula a b)
  -- The lower-level API also takes a native relation in prefix form. The
  -- sentence parser independently requires the written infix for a continued chain.
  let formula ← reading.statedSyntax i sig ctx tree (some (.sort .zero)) source
  let some (op, a, b) ← getCalcRelation? formula.consumeMData | throwError "surface: incomplete relation"
  return (formula, {left := a, right := b, relation := op})

private def firstLink (reading : FormulaReading) (i : Interface) (sig : Signature) (ctx : Telescope) (text : String)
    (displayed : Option DisplayedFormula) : CheckM (Expr × ChainRelation.Link) := do
  if let some source := displayed then
    return ← readLink reading i sig ctx (← displayedSyntax i sig ctx source 0) source.spelling
  readLink reading i sig ctx (← parseRaw i sig ctx text (stated := true)) text

private def freshOperandName (ctx : Telescope) (suffix : String) : Name := Id.run do
  let mut index := 0
  while true do
    let name := Name.mkSimple s!"artaChainOperand{index}"
    if (ctx.findFromUserName? name).isNone && (suffix.splitOn name.toString).length == 1 then
      return name
    index := index + 1
  return .anonymous

/-- Introduce a binder whose spelling cannot occur in the written operand. -/
def additionFunction (operand : String) : String :=
  let x := freshOperandName {} operand
  s!"fun {x} ↦ {x} + ({operand})"

/-- Read a later link with a fresh variable at the preceding RHS's type, then
substitute the preceding RHS. This performs the reads in the surface rule. -/
private def nextLink (reading : FormulaReading) (i : Interface) (sig : Signature) (ctx : Telescope)
    (previousRight : Expr) (suffix : String) : CheckM (Expr × ChainRelation.Link) := do
  let ty ← withReadingContext i ctx do instantiateMVars (← inferType previousRight)
  let id ← mkFreshFVarId
  let name := freshOperandName ctx suffix
  let extended := ctx.mkLocalDecl id name ty
  let text := s!"{name} {suffix}"
  let (formula, rel) ← readLink reading i sig extended (← parseRaw i sig extended text (stated := true)) text
  let x := mkFVar id
  unless sameTerm rel.left x do throwError "surface: chain link must begin at the previous right operand"
  return (formula.replaceFVar x previousRight,
    {left := previousRight, right := rel.right.replaceFVar x previousRight,
     relation := rel.relation.replaceFVar x previousRight})

/-- Each completed link supplies the operand type for the next written link. -/
def readChainEntry (i : Interface) (sig : Signature) (ctx : Telescope)
    (_equations : FVarIdSet) (links : Array String) (index : Nat)
    (displayed : Option DisplayedFormula := none) (reading : FormulaReading := .checked) : CheckM Expr := do
  unless index < links.size do throwError "surface: chain index outside source"
  let mut (formula, rel) ← firstLink reading i sig ctx links[0]! displayed
  for n in [1:index + 1] do
    let (next, right) ← nextLink reading i sig ctx rel.right links[n]!
    formula := next
    rel := right
  checkedProp reading i sig ctx formula

/-- The published checker records endpoint constants in their forward order:
`a ≥ b` is recorded as `b ≤ a`, and similarly for strict order. -/
private def endpoint (link : ChainRelation.Link) : MetaM Expr := do
  let formula := link.relation.beta #[link.left, link.right]
  if formula.getAppFn.isConstOf ``GE.ge then return ← mkAppM ``LE.le #[link.right, link.left]
  if formula.getAppFn.isConstOf ``GT.gt then return ← mkAppM ``LT.lt #[link.right, link.left]
  return formula

/-- C2 composes precisely the relations read from the separate links. During
production the same instances construct the transitivity proof. -/
def readChainResult (i : Interface) (sig : Signature) (ctx : Telescope)
    (links : Array String) (recordHead : Option (Name → List Level → CheckM Expr))
    (displayed : Option DisplayedFormula) (proofs : Option (Array Expr) := none)
    (reading : FormulaReading := .checked) :
    CheckM (Expr × Option Expr) := do
  if links.isEmpty then throwError "surface: empty chain"
  if proofs.any (·.size != links.size) then throwError "surface: wrong number of chain proofs"
  let (_, start) ← firstLink reading i sig ctx links[0]! displayed
  let mut composite := start
  let mut proof := proofs.bind (·[0]?)
  for n in [1:links.size] do
    let (_, next) ← nextLink reading i sig ctx composite.right links[n]!
    let step := proof.bind fun h => proofs.bind fun ps => ps[n]?.map (h, ·)
    let (joined, value) ← withReadingContext i ctx <| ChainRelation.compose composite next step
    composite := joined
    proof := value
  let native ← match reading with
    | .checked => do
      let closed ← readExpressionPhase <| withEnv i.ambient <| withLCtx ctx #[] <|
        withNewLocalInstances (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 (endpoint composite)
      pure closed.term
    | .provisional => withReadingContext i ctx do instantiateMVars (← endpoint composite)
  let formula ← match native.getAppFn with
    | .const name levels => do
      let levels := levels.map Level.normalize
      let head ← match recordHead with
        | some record => record name levels
        | none => pure (Lean.mkConst name levels)
      pure (mkAppN head native.getAppArgs)
    | _ => pure native
  return (← checkedProp reading i sig ctx formula, proof)

def readChainFormula (i : Interface) (sig : Signature) (ctx : Telescope)
    (_equations : FVarIdSet) (links : Array String)
    (recordHead : Option (Name → List Level → CheckM Expr) := none)
    (displayed : Option DisplayedFormula := none) (reading : FormulaReading := .checked) : CheckM Expr := do
  return (← readChainResult i sig ctx links recordHead displayed (reading := reading)).1

/-- A named predecessor is sufficient for an equality chain's next link. -/
def readChain (i : Interface) (sig : Signature) (ctx : Telescope)
    (_equations : FVarIdSet) (previous : Name) (suffix : String) (reading : FormulaReading := .checked) : CheckM Expr := do
  let some d := ctx.findFromUserName? previous | throwError "surface: missing chain predecessor"
  unless ← reading.isProp i sig ctx d.type do throwError "surface: chain predecessor is data"
  let equality := d.type.consumeMData
  unless equality.isAppOfArity ``Eq 3 do throwError "surface: use the source chain entry after an order link"
  let (formula, _) ← nextLink reading i sig ctx equality.appArg! suffix
  checkedProp reading i sig ctx formula

/-- A written reference selects one fact. Without one, select the latest displayed equation. -/
private def equationOperation (reading : FormulaReading) (i : Interface) (sig : Signature) (ctx : Telescope)
    (equations : FVarIdSet) (functionText : String) (operand : Option FVarId) : CheckM (Expr × LocalDecl × Expr) := do
  let mut equation : Option (LocalDecl × Expr) := none
  for d in ctx do
    if operand.any (· != d.fvarId) then continue
    if d.isLet || equations.contains d.fvarId || !(← reading.isProp i sig ctx d.type) then continue
    let env ← kernelEnv i.ambient sig
    -- Unfold equation aliases in the restricted signature. A relation with
    -- its own notation, or a class operation, retains its written meaning.
    let displayed ← withReadingContext i ctx <| withConfig (fun o => {o with proj := .no}) <|
      withCanUnfoldPred (fun _ decl => pure <| (env.toKernelEnv.find? decl.name).any (·.isDefinition) &&
        !i.ambient.isProjectionFn decl.name && !isInstanceCore i.ambient decl.name &&
        (PrettyPrinter.Delaborator.appUnexpanderAttribute.getValues i.ambient decl.name).isEmpty)
        (whnf d.type)
    unless displayed.isAppOfArity ``Eq 3 do continue
    let reduced ← match reading with
      | .provisional => withReadingContext i ctx (Meta.whnf d.type)
      | .checked => do
        modify fun st => { st with kernelCalls := st.kernelCalls + 1 }
        match Kernel.whnf env ctx d.type with
        | .ok e => pure e
        | .error ex => throwError "{ex.toMessageData {}}"
    if reduced.isAppOfArity ``Eq 3 then equation := some (d, reduced)
  let some (d, equality) := equation | do
    if operand.isSome then throwError "surface: the cited fact is not an equation"
    throwError "surface: no equation above"
  let expected ← withReadingContext i ctx do
    mkArrow equality.getAppArgs[0]! (← mkFreshTypeMVar)
  let function ← reading.stated i sig ctx functionText (some expected) (formulaRoot := some false)
  return (function, d, equality)

/-- The intermediate equation is determined by the operation and its operand.
The author's stated conclusion can then follow from it by a justification. -/
def operationResult (i : Interface) (sig : Signature) (ctx : Telescope)
    (equations : FVarIdSet) (functionText : String) (reading : FormulaReading := .checked)
    (operand : Option FVarId := none) : CheckM Expr := do
  let (function, _, equality) ← equationOperation reading i sig ctx equations functionText operand
  let sides := equality.getAppArgs
  let formula ← withReadingContext i ctx <| mkEq (function.beta #[sides[1]!]) (function.beta #[sides[2]!])
  checkedProp reading i sig ctx formula

def operation (i : Interface) (sig : Signature) (ctx : Telescope)
    (equations : FVarIdSet) (functionText : String) (goal : Expr)
    (apply : Option (Name → Array Expr → CheckM Expr) := none) (operand : Option FVarId := none) : CheckM Expr := do
  let (function, d, _) ← equationOperation .checked i sig ctx equations functionText operand
  let term ← match apply with
    | some apply => apply ``congrArg #[function, d.toExpr]
    | none => withReadingContext i ctx <| mkAppM ``congrArg #[function, d.toExpr]
  typed i.ambient sig ctx term goal
  return term

private def project (i : Interface) (ctx : Telescope) (term : Expr)
    (path : Array Bool) (apply : Option (Name → Array (Option Expr) → CheckM Expr)) : CheckM Expr :=
  path.foldlM (fun value right => do
    let name := if right then ``And.right else ``And.left
    match apply with
    | some apply => apply name #[none, none, some value]
    | none => withReadingContext i ctx <| mkAppM name #[value]) term

/-- C9 and S41 recognize the same negation, including its arrow spelling. -/
def negates (negative positive : Expr) : MetaM Bool := withReducible do
  isDefEq negative (mkNot positive) <||> isDefEq negative (← mkArrow positive (mkConst ``False))

/-- Use the recorded negator and either one positive or the right-associated conjunction
of the remaining facts in written order. The producer uses formulas here, the checker proofs. -/
def contradictionSides {α : Type} {m : Type → Type} [Monad m] (facts : Array α)
    (negator : Nat) (positive : Option Nat) (conjoin : α → α → m α) : m (Option (α × α)) := do
  let some negative := facts[negator]? | return none
  if let some index := positive then
    if index == negator then return none
    return facts[index]?.map (·, negative)
  let others := facts.eraseIdx! negator
  let some last := others.back? | return none
  return some (← others.pop.foldrM conjoin last, negative)

/-- Elaborate a surface ending after its cited facts have been read at the
recorded levels. The first is the latest fact. C9 may also inspect earlier
facts. A concrete core justification carries the resulting choice. -/
partial def selectContradiction (ctx : Telescope) (cited : Array FVarId) : MetaM ContradictionSelection :=
    withLCtx ctx #[] <| withReducible do
  let some latest := cited[0]?.bind ctx.find? | throwError "missing latest contradiction fact"
  let partners ← (cited.extract 1 cited.size).mapM fun id =>
    match ctx.find? id with
    | some fact => pure fact
    | none => throwError "missing cited contradiction fact"
  if partners.size > 1 then
    let types := #[latest.type] ++ partners.map (·.type)
    for positive in #[none] ++ (Array.range types.size).map some do
      for negator in [:types.size] do
        let some (yes, no) ← contradictionSides types negator positive (fun a b => pure (mkAnd a b))
          | continue
        if ← negates no yes then return .list negator positive
    throwError "pilot parser: no cited fact negates the others"
  let candidates := if partners.isEmpty then
      (ctx.foldl (init := #[]) fun ds d => ds.push d).reverse
    else partners
  for (a, ap) in ← conjuncts latest.type #[] do
    for d in candidates do
      if d.isLet || !(← isProp d.type) then continue
      for (b, bp) in ← conjuncts d.type #[] do
        if ← negates a b then return .pair d.index true ap bp
        if ← negates b a then return .pair d.index false ap bp
  if let some fact := partners[0]? then throwError "pilot parser: the claim does not contradict {fact.userName}"
  return .inspection
where
  conjuncts (type : Expr) (path : Array Bool) : MetaM (Array (Expr × Array Bool)) := do
    let mut found := #[(type, path)]
    let head ← Meta.whnf type
    if head.isAppOfArity ``And 2 then
      found := found ++ (← conjuncts head.appFn!.appArg! (path.push false)) ++
        (← conjuncts head.appArg! (path.push true))
    return found

/-- Preserve the author's partner references. C9 names its selected fact or,
when that name is shadowed, addresses it by its telescope index. -/
def contradictionWitness (ctx : Telescope) (reason : Reason) (selection : ContradictionSelection) :
    Except String Justification := do
  let .only refs := reason.facts | throw "missing contradiction citations"
  if refs.isEmpty then throw "missing latest contradiction fact"
  let partners := refs.extract 1 refs.size
  match selection with
  | .pair index order latestPath partnerPath =>
    let some fact := ctx.getAt? index | throw "missing contradiction witness"
    let shadowed := (ctx.findFromUserName? fact.userName).any (·.fvarId != fact.fvarId)
    let reference := partners[0]?.getD (if shadowed then .telescopeFact index else .label fact.userName)
    return .contradiction reference order latestPath partnerPath
  | .list negator positive => return .contradictionList partners negator positive
  | .inspection => return .contradictionByInspection

/-- Project the binary C9 witness, or join the positives of an S41 list, and check the one
application of absurd. Checking follows the recorded indices and never searches for a partner. -/
def contradictionFromFacts (i : Interface) (sig : Signature) (ctx : Telescope)
    (facts : Array Expr) (negator : Nat) (positive : Option Nat)
    (paths : Array (Array Bool))
    (goal : Expr) (apply : Option (Name → Array (Option Expr) → CheckM Expr) := none) : CheckM Expr := do
  let mut premises := #[]
  for (fact, index) in facts.zipIdx do
    unless fact.isFVar do throwError "surface: contradiction needs telescope facts"
    let ty ← infer i.ambient sig ctx fact
    unless ← proposition i.ambient sig ctx ty do throwError "surface: contradiction partner is data"
    premises := premises.push (← project i ctx fact (paths[index]?.getD #[]) apply)
  let assemble := apply.getD (fun name args => withReadingContext i ctx <| mkAppOptM name args)
  let some (yes, no) ← contradictionSides premises negator positive
      (fun a b => assemble ``And.intro #[none, none, some a, some b])
    | throwError "surface: invalid recorded contradiction indices"
  let term ← assemble ``absurd #[none, some goal, some yes, some no]
  unless ← withReadingContext i ctx (do negates (← inferType no) (← inferType yes)) do
    throwError "surface: the recorded negator does not negate its positive premise"
  typed i.ambient sig ctx term goal
  return term

/-- C9 records the orientation and both projections of its pair. -/
def contradiction (i : Interface) (sig : Signature) (ctx : Telescope)
    (latest partner : Expr) (order : Bool) (latestPath partnerPath : Array Bool)
    (goal : Expr) (apply : Option (Name → Array (Option Expr) → CheckM Expr) := none) : CheckM Expr :=
  contradictionFromFacts i sig ctx #[latest, partner] (if order then 0 else 1) none
    #[latestPath, partnerPath] goal apply
end Surface
end ArtaCore
