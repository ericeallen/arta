import ArtaCore.Syntax

/-! Pure presentation of the source AST in CORE §§2–3 notation.
No term is parsed, elaborated, normalized or checked here. The derivation
skeleton records source rule choices, not inferred judgments or leaf evidence.
Exports route every rendered expression and universe level through the shared
fallible validators below rather than raw rendering. -/
namespace ArtaCore.Input
open Lean

/-- Record-local numbering of free variables by order of first occurrence. -/
structure FVarNumbering where
  assigned : Std.HashMap FVarId Nat := {}
  deriving Inhabited

/-- Canonical identifier for the `index`-th distinct free variable in a text record. -/
def numberedFVar (index : Nat) : FVarId :=
  ⟨Name.mkNum `fvar index⟩

/-- Shared refusal prefix when export encounters an unresolved expression,
universe level, or free variable outside its display telescope. -/
def unresolvedExportPrefix : String :=
  "cannot export an unresolved"

/-- Validate a universe level for export, refusing any level metavariable.
Every `Level` constructor is handled explicitly with no wildcard fallback. -/
def exportLevel : Level → Except String Level
  | .zero => pure .zero
  | .succ u => return .succ (← exportLevel u)
  | .max u v => return .max (← exportLevel u) (← exportLevel v)
  | .imax u v => return .imax (← exportLevel u) (← exportLevel v)
  | .param name => pure (.param name)
  | .mvar _ => throw s!"{unresolvedExportPrefix} universe level"

/-- Validate a universe vector for export through `exportLevel`. -/
def exportLevels (levels : List Level) : Except String (List Level) :=
  levels.mapM exportLevel

/-- Validate an expression through the shared fallible export path, refusing any
expression or universe-level metavariable. Uses Lean's O(1) `hasMVar` header flag
to avoid expanding DAG-shared subterms that contain no metavariables. -/
def validateExportExpr (expression : Expr) : Except String Unit := do
  if expression.hasMVar then
    walk expression
    throw s!"{unresolvedExportPrefix} expression"
where
  walk (e : Expr) : Except String Unit := do
    if !e.hasMVar then
      return ()
    match e with
    | .bvar _ => pure ()
    | .fvar _ => pure ()
    | .mvar _ => throw s!"{unresolvedExportPrefix} expression"
    | .sort u => do let _ ← exportLevel u; pure ()
    | .const _ levels => do let _ ← exportLevels levels; pure ()
    | .app f a => do walk f; walk a
    | .lam _ t b _ => do walk t; walk b
    | .forallE _ t b _ => do walk t; walk b
    | .letE _ t v b _ => do walk t; walk v; walk b
    | .lit _ => pure ()
    | .mdata _ e => walk e
    | .proj _ _ e => walk e

/-- Validate an expression through the shared fallible export path and replace
each free variable by its first-occurrence number in `FVarNumbering`, visiting
subexpressions in the left-to-right order that `repr` prints. When
`eraseBoundScopes` is true, bound names also have compiler macro scopes erased.
Every `Expr` constructor is handled explicitly with no wildcard fallback. -/
def numberExportExpr (eraseBoundScopes : Bool := true) (expression : Expr) :
    StateT FVarNumbering (Except String) Expr := do
  liftM (validateExportExpr expression)
  go expression
where
  go : Expr → StateT FVarNumbering (Except String) Expr
    | .bvar idx => pure (.bvar idx)
    | .fvar id => do
      let state ← get
      if let some index := state.assigned[id]? then
        return .fvar (numberedFVar index)
      let index := state.assigned.size
      set { state with assigned := state.assigned.insert id index }
      return .fvar (numberedFVar index)
    | .mvar _ => throw s!"{unresolvedExportPrefix} expression"
    | .sort u => return .sort (← liftM (exportLevel u))
    | .const name levels => return .const name (← liftM (exportLevels levels))
    | .app f a => return .app (← go f) (← go a)
    | .lam n t b i =>
      let name := if eraseBoundScopes then n.eraseMacroScopes else n
      return .lam name (← go t) (← go b) i
    | .forallE n t b i =>
      let name := if eraseBoundScopes then n.eraseMacroScopes else n
      return .forallE name (← go t) (← go b) i
    | .letE n t v b d =>
      let name := if eraseBoundScopes then n.eraseMacroScopes else n
      return .letE name (← go t) (← go v) (← go b) d
    | .lit l => pure (.lit l)
    | .mdata data e => return .mdata data (← go e)
    | .proj n i e => return .proj n i (← go e)

private def joined (separator : String) (parts : Array String) : String :=
  String.intercalate separator parts.toList

private def padding (depth : Nat) : String :=
  String.ofList (List.replicate (2 * depth) ' ')

private def renderReference : Reference → String
  | .telescopeFact index => s!"[fact {index}]"
  | .label name => name.toString
  | .this => "this"
  | .formula text => "‹" ++ text ++ "›"

private def renderScope {α : Type} (render : α → String) : Scope α → String
  | .all => "⋆"
  | .only names => "[" ++ joined ", " (names.map render) ++ "]"

/-- The three components of R, including empty lists rather than omitted scopes. -/
def renderReason (reason : Reason) : String :=
  "(" ++ (if reason.hence then "hence" else "plain") ++ "; " ++
    renderScope renderReference reason.facts ++ "; " ++
    renderScope Name.toString reason.results ++ ")"

private def writtenTextWithM {m : Type → Type} [Monad m] (renderExpr : Expr → m Expr) :
    Written → m String
  | .factType fact => pure s!"[type of {fact}]"
  | .pointwiseRange _ range => pure range
  | .pointwiseProperty _ index _ property => pure s!"∀ {index}, {property}"
  | .authoredClaim value | .bareEnding _ value => writtenTextWithM renderExpr value
  | .typedDefinition type value => pure s!"({value} : {type})"
  | .statedCases (.excludedMiddle first second) | .statedCases (.justified first second) =>
    pure s!"[the cases {first} and {second}]"
  | .refusedSubject subject _ => pure subject
  | .text source => pure source
  | .supplied term => do
    let term ← renderExpr term
    pure s!"[supplied {repr term}]"
  | .binderMembership binder collection => pure s!"{binder} ∈ {collection}"
  | .carrier source => pure ("[computed carrier of " ++ source ++ "]")
  | .operationResult text operand => pure s!"[{operand.elim "equation above" renderReference} under {text}]"
  | .inductionSubject source => pure s!"[induction on {source}]"
  | .inductionEquation => pure "[induction equation]"
  | .contradictionGoal => pure "[goal at the contradiction]"
  | .goalBinderDomain => pure "[domain of the goal binder]"
  | .doubleNegatedGoal => pure "[double negation of the goal]"
  | .currentGoal => pure "[current goal]"
  | .namedWitness binder value => pure s!"{binder} = {value}"
  | .chain previous suffix => pure s!"[chain after {previous}: {suffix}]"
  | .chainFormula links => pure ("[chain " ++ joined " ; " links ++ "]")
  | .chainEntry links index => pure (s!"[chain entry {index}: " ++ joined " ; " links ++ "]")
  | .displayedFormula first => pure first.spelling
  | .displayedChain first later entry =>
    let label := entry.elim "chain" fun i => s!"chain entry {i}"
    pure (s!"[{label}: " ++ joined " ; " (#[first.spelling] ++ later) ++ "]")

private partial def bridgeTextWithM {m : Type → Type} [Monad m] (renderExpr : Expr → m Expr) :
    BridgeWitness → m String
  | .fact reference path => pure (renderReference reference ++ s!" projections {path}")
  | .exists data rest => do
    let data ← renderExpr data
    pure (s!"exists {repr data}; " ++ (← bridgeTextWithM renderExpr rest))
  | .conjunction left right => do
    let left ← bridgeTextWithM renderExpr left
    let right ← bridgeTextWithM renderExpr right
    pure ("⟨" ++ left ++ ", " ++ right ++ "⟩")

private def renderCloser (name : Name) (premises : Array String) : String :=
  if name == `ring && premises.isEmpty then "ring"
  else name.toString ++ " [" ++ joined ", " premises ++ "]"

mutual
private partial def proofTextWithM {m : Type → Type} [Monad m] (renderExpr : Expr → m Expr)
    (depth : Nat) : Proof → m String
  | .have remark reason name formula justification rest => do
    let formula ← writtenTextWithM renderExpr formula
    let justification ← justificationTextWithM renderExpr depth justification
    let rest ← proofTextWithM renderExpr depth rest
    pure (padding depth ++ (if remark then "have^remark " else "have^arg ") ++
      renderReason reason ++ " " ++ name.toString ++ ":" ++ formula ++ " by " ++
      justification ++ " .\n" ++ rest)
  | .show reason formula justification => do
    let formula ← writtenTextWithM renderExpr formula
    let justification ← justificationTextWithM renderExpr depth justification
    pure (padding depth ++ "show " ++ renderReason reason ++ " " ++ formula ++ " by " ++
      justification)
  | .suffices reason formula justification rest => do
    let formula ← writtenTextWithM renderExpr formula
    let justification ← justificationTextWithM renderExpr depth justification
    let rest ← proofTextWithM renderExpr depth rest
    pure (padding depth ++ "suffices " ++ renderReason reason ++ " " ++ formula ++ " by " ++
      justification ++ " .\n" ++ rest)
  | .let name type rest => do
    let type ← writtenTextWithM renderExpr type
    let rest ← proofTextWithM renderExpr depth rest
    pure (padding depth ++ "let " ++ name.toString ++ ":" ++ type ++ " .\n" ++ rest)
  | .suppose name formula rest => do
    let formula ← writtenTextWithM renderExpr formula
    let rest ← proofTextWithM renderExpr depth rest
    pure (padding depth ++ "suppose " ++ name.toString ++ ":" ++ formula ++ " .\n" ++ rest)
  | .choose reason name type label formula justification rest => do
    let type ← writtenTextWithM renderExpr type
    let formula ← writtenTextWithM renderExpr formula
    let justification ← justificationTextWithM renderExpr depth justification
    let rest ← proofTextWithM renderExpr depth rest
    pure (padding depth ++ "choose " ++ renderReason reason ++ " " ++ name.toString ++ ":" ++
      type ++ ", " ++ label.toString ++ ":" ++ formula ++ " by " ++
      justification ++ " .\n" ++ rest)
  | .take term rest => do
    let term ← writtenTextWithM renderExpr term
    let rest ← proofTextWithM renderExpr depth rest
    pure (padding depth ++ "take " ++ term ++ " .\n" ++ rest)
  | .letDef name term rest => do
    let term ← writtenTextWithM renderExpr term
    let rest ← proofTextWithM renderExpr depth rest
    pure (padding depth ++ "let " ++ name.toString ++ " = " ++ term ++ " .\n" ++ rest)
  | .split parts => do
    if parts.isEmpty then
      pure (padding depth ++ "split {}")
    else
      let rendered ← parts.mapM fun (name, proof) => do
        pure (padding (depth + 1) ++ name.toString ++ " :\n" ++ (← proofTextWithM renderExpr (depth + 2) proof))
      pure (padding depth ++ "split {\n" ++ joined "\n" rendered ++ "\n" ++ padding depth ++ "}")
  | .cases targets eliminator parameters side arms => do
    let targetText := if targets.isEmpty then "" else joined " " (targets.map Name.toString) ++ " "
    let parameterParts ← parameters.mapM fun text => do
      pure (" (" ++ (← writtenTextWithM renderExpr text) ++ ")")
    let parameterText := joined "" parameterParts
    let sideText ← match side with
      | none => pure ""
      | some (reason, justification) => do
        pure (" " ++ renderReason reason ++ " by " ++ (← justificationTextWithM renderExpr depth justification))
    if arms.isEmpty then
      pure (padding depth ++ "cases " ++ targetText ++ "via " ++ eliminator.toString ++
        parameterText ++ sideText ++ " {}")
    else
      let armParts ← arms.mapM fun (name, binders, proof) => do
        pure (padding (depth + 1) ++ name.toString ++
          (if binders.isEmpty then "" else " " ++ joined " " (binders.map Name.toString)) ++
          " .\n" ++ (← proofTextWithM renderExpr (depth + 2) proof))
      pure (padding depth ++ "cases " ++ targetText ++ "via " ++ eliminator.toString ++
        parameterText ++ sideText ++ " {\n" ++ joined "\n" armParts ++ "\n" ++ padding depth ++ "}")
  | .casesFor targets generalized eliminator parameters side arms => do
    let body ← proofTextWithM renderExpr depth (.cases targets eliminator parameters side arms)
    pure (padding depth ++ "for [" ++ joined ", " (generalized.map Name.toString) ++ "]\n" ++ body)

private partial def justificationTextWithM {m : Type → Type} [Monad m]
    (renderExpr : Expr → m Expr) (depth : Nat) : Justification → m String
  | .inductionBridge => pure "[apply the induction statement at the written subject using reflexivity]"
  | .supplied term => do
    let term ← renderExpr term
    pure s!"[supplied {repr term}]"
  | .operation functionText operand => pure ("[computed equation operation " ++ functionText ++
      operand.elim "" (fun ref => " on " ++ renderReference ref) ++ "]")
  | .contradiction partner order latestPath partnerPath =>
    pure s!"[contradiction latest with {renderReference partner}; order {order}; projections {latestPath}/{partnerPath}]"
  | .bridge witness => do
    pure ("[bridge " ++ (← bridgeTextWithM renderExpr witness) ++ "]")
  | .contradictionByInspection => pure "evident[this, …]"
  | .contradictionList partners negator positive =>
    pure s!"[contradiction among this, {joined ", " (partners.map renderReference)}; negator {negator}; positive {positive}]"
  | .closerSupplied name premises => do
    let premises ← premises.mapM renderExpr
    pure s!"{name}[supplied {repr premises}]"
  | .term text => pure text
  | .app head arguments => do
    let args ← arguments.mapM fun argument => do
      pure (" " ++ (← argumentTextWithM renderExpr depth argument))
    pure (renderReference head ++ joined "" args)
  | .tuple components => do
    let items ← components.mapM (argumentTextWithM renderExpr depth)
    pure ("⟨" ++ joined ", " items ++ "⟩")
  | .closer name premises => pure (renderCloser name premises)
  | .block body => do
    pure ("{\n" ++ (← proofTextWithM renderExpr (depth + 1) body) ++ "\n" ++ padding depth ++ "}")

private partial def argumentTextWithM {m : Type → Type} [Monad m]
    (renderExpr : Expr → m Expr) (depth : Nat) : Argument → m String
  | .supplied term => do
    let term ← renderExpr term
    pure s!"[supplied {repr term}]"
  | .closerSupplied name premises => do
    let premises ← premises.mapM renderExpr
    pure s!"{name}[supplied {repr premises}]"
  | .term text => pure ("(" ++ text ++ ")")
  | .hole => pure "_"
  | .closer name premises => pure (renderCloser name premises)
  | .justification value => justificationTextWithM renderExpr depth value
end

/-- Concrete core syntax of the supplied AST, sending every supplied `Expr`
through `renderExpr`. Exports pass the shared fallible export function. -/
def renderProofWithM {m : Type → Type} [Monad m] (renderExpr : Expr → m Expr)
    (proof : Proof) : m String :=
  proofTextWithM renderExpr 0 proof

/-- Pure diagnostic core syntax of the supplied AST for non-export error messages.
Exports must use `renderProofWithM` with the fallible export path. -/
def renderProof (proof : Proof) : String :=
  renderProofWithM (m := Id) pure proof

private def row (path rule detail : String) : Array String :=
  #[path ++ "  " ++ rule ++ (if detail.isEmpty then "" else "  " ++ detail)]

private def indexEdge (path edge : String) (index : Nat) : String :=
  path ++ "." ++ edge ++ "[" ++ toString index ++ "]"

mutual
private partial def proofRowsWithM {m : Type → Type} [Monad m] (renderExpr : Expr → m Expr)
    (path : String) : Proof → m (Array String)
  | .have remark reason name formula justification rest => do
    let head := row path "Have" ((if remark then "remark " else "arg ") ++ name.toString ++ " : " ++ (← writtenTextWithM renderExpr formula))
    let ob ← obligationRowsWithM renderExpr (path ++ ".obligation") reason justification
    let tail ← proofRowsWithM renderExpr (path ++ ".rest") rest
    pure (head ++ ob ++ tail)
  | .show reason formula justification => do
    let head := row path "Show" (← writtenTextWithM renderExpr formula)
    let ob ← obligationRowsWithM renderExpr (path ++ ".obligation") reason justification
    pure (head ++ ob)
  | .suffices reason formula justification rest => do
    let head := row path "Suffices" (← writtenTextWithM renderExpr formula)
    let ob ← obligationRowsWithM renderExpr (path ++ ".obligation") reason justification
    let tail ← proofRowsWithM renderExpr (path ++ ".rest") rest
    pure (head ++ ob ++ tail)
  | .let name type rest => do
    let head := row path "Let" (name.toString ++ " : " ++ (← writtenTextWithM renderExpr type))
    let tail ← proofRowsWithM renderExpr (path ++ ".rest") rest
    pure (head ++ tail)
  | .suppose name formula rest => do
    let head := row path "Suppose" (name.toString ++ " : " ++ (← writtenTextWithM renderExpr formula))
    let tail ← proofRowsWithM renderExpr (path ++ ".rest") rest
    pure (head ++ tail)
  | .choose reason name type label formula justification rest => do
    let type ← writtenTextWithM renderExpr type
    let formula ← writtenTextWithM renderExpr formula
    let head := row path "Choose" (name.toString ++ " : " ++ type ++ ", " ++ label.toString ++ " : " ++ formula)
    let ob ← obligationRowsWithM renderExpr (path ++ ".obligation") reason justification
    let tail ← proofRowsWithM renderExpr (path ++ ".rest") rest
    pure (head ++ ob ++ tail)
  | .take term rest => do
    let witness := row (path ++ ".witness") "A-Term" (← writtenTextWithM renderExpr term)
    let tail ← proofRowsWithM renderExpr (path ++ ".rest") rest
    pure (row path "Take" "" ++ witness ++ tail)
  | .letDef name term rest => do
    let head := row path "LetDef" (name.toString ++ " = " ++ (← writtenTextWithM renderExpr term))
    let tail ← proofRowsWithM renderExpr (path ++ ".rest") rest
    pure (head ++ tail)
  | .split parts => do
    let mut rows := row path "Split" ""
    for ((name, proof), index) in parts.zipIdx do
      rows := rows ++ row (indexEdge path "part" index) "part" name.toString
      rows := rows ++ (← proofRowsWithM renderExpr (indexEdge path "part" index) proof)
    pure rows
  | .cases targets eliminator parameters side arms => do
    let mut rows := row path "Cases" (joined " " (targets.map Name.toString) ++ " via " ++ eliminator.toString)
    for (text, index) in parameters.zipIdx do
      rows := rows ++ row (indexEdge path "parameter" index) "A-Term" (← writtenTextWithM renderExpr text)
    if let some (reason, justification) := side then
      rows := rows ++ (← obligationRowsWithM renderExpr (path ++ ".side") reason justification)
    for ((name, binders, proof), index) in arms.zipIdx do
      rows := rows ++ row (indexEdge path "arm" index) "arm"
        (name.toString ++ " " ++ joined " " (binders.map Name.toString))
      rows := rows ++ (← proofRowsWithM renderExpr (indexEdge path "arm" index) proof)
    pure rows
  | .casesFor targets generalized eliminator parameters side arms => do
    let head := row path "generalize" (joined ", " (generalized.map Name.toString))
    let body ← proofRowsWithM renderExpr path (.cases targets eliminator parameters side arms)
    pure (head ++ body)

private partial def obligationRowsWithM {m : Type → Type} [Monad m]
    (renderExpr : Expr → m Expr) (path : String) (reason : Reason) :
    Justification → m (Array String)
  | .block body => do
    let rows ← proofRowsWithM renderExpr (path ++ ".block") body
    pure (row path "O-Block" (renderReason reason) ++ rows)
  | value => do
    let rows ← justificationRowsWithM renderExpr (path ++ ".justification") value
    pure (row path "O-Just" (renderReason reason) ++ rows)

private partial def justificationRowsWithM {m : Type → Type} [Monad m]
    (renderExpr : Expr → m Expr) (path : String) :
    Justification → m (Array String)
  | .inductionBridge => pure (row path "J-Term computed induction bridge" "apply the statement at the written subject using reflexivity")
  | .supplied term => do
    let term ← renderExpr term
    pure (row path "J-Term supplied" s!"{repr term}")
  | .operation functionText operand => pure (row path "J-Term computed operation"
      (functionText ++ operand.elim "" (fun ref => " on " ++ renderReference ref)))
  | .contradiction partner order latestPath partnerPath => pure (row path "J-Term contradiction witness"
      s!"latest with {renderReference partner}; order {order}; paths {latestPath}/{partnerPath}")
  | .bridge witness => do
    pure (row path "J-Tuple bridge witness" (← bridgeTextWithM renderExpr witness))
  | .contradictionByInspection => pure (row path "J-Closer" "evident[this, …]")
  | j@(.contradictionList ..) => do
    pure (row path "J-Term contradiction witness" (← justificationTextWithM renderExpr 0 j))
  | .closerSupplied name premises => do
    let premises ← premises.mapM renderExpr
    pure (row path "J-Closer supplied" s!"{name} {repr premises}")
  | .term text => pure (row path "J-Term" text)
  | .app head arguments => do
    let mut rows := row path "J-App" (renderReference head)
    for (argument, index) in arguments.zipIdx do
      rows := rows ++ (← argumentRowsWithM renderExpr (indexEdge path "argument" index) argument)
    pure rows
  | .tuple components => do
    let mut rows := row path "J-Tuple" ""
    for (component, index) in components.zipIdx do
      rows := rows ++ (← argumentRowsWithM renderExpr (indexEdge path "component" index) component)
    pure rows
  | .closer name premises => pure (row path "J-Closer" (renderCloser name premises))
  | .block body => do
    let rows ← proofRowsWithM renderExpr (path ++ ".block") body
    pure (row path "No rule" "block outside an obligation" ++ rows)

private partial def argumentRowsWithM {m : Type → Type} [Monad m]
    (renderExpr : Expr → m Expr) (path : String) : Argument → m (Array String)
  | .supplied term => do
    let term ← renderExpr term
    pure (row path "A-Term supplied" s!"{repr term}")
  | .closerSupplied name premises => do
    let premises ← premises.mapM renderExpr
    pure (row path "A-Closer supplied" s!"{name} {repr premises}")
  | .term text => pure (row path "A-Term" text)
  | .hole => pure (row path "A-Hole" "_")
  | .closer name premises => pure (row path "A-Closer" "" ++ row path "J-Closer" (renderCloser name premises))
  | .justification value => do
    let rows ← justificationRowsWithM renderExpr (path ++ ".justification") value
    pure (row path "A-Just" "" ++ rows)
end

/-- A source rule skeleton with AST paths, sending every supplied `Expr` through
`renderExpr`. Exports pass the shared fallible export function. -/
def renderDerivationWithM {m : Type → Type} [Monad m] (renderExpr : Expr → m Expr)
    (proof : Proof) : m String := do
  let rows ← proofRowsWithM renderExpr "root" proof
  pure ("Source rule skeleton (AST paths; written arguments only).\n" ++
    "Inferred arguments, leaf terms and typed telescopes belong to the checked record.\n" ++
    joined "\n" rows)

/-- Pure diagnostic source rule skeleton with AST paths for non-export error messages.
Exports must use `renderDerivationWithM` with the fallible export path. -/
def renderDerivation (proof : Proof) : String :=
  renderDerivationWithM (m := Id) pure proof

end ArtaCore.Input
