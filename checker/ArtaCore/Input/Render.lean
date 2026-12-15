import ArtaCore.Syntax

/-! Pure presentation of the source AST in CORE §§2–3 notation.
No term is parsed, elaborated, normalized or checked here. The derivation
skeleton records source rule choices, not inferred judgments or leaf evidence.
-/
namespace ArtaCore.Input
open Lean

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

private def writtenText : Written → String
  | .factType fact => s!"[type of {fact}]"
  | .pointwiseRange _ range => range
  | .pointwiseProperty _ index _ property => s!"∀ {index}, {property}"
  | .authoredClaim value | .bareEnding _ value => writtenText value
  | .typedDefinition type value => s!"({value} : {type})"
  | .caseSubject _ arm => arm
  | .text source => source
  | .supplied term => s!"[supplied {repr term}]"
  | .binderMembership binder collection => s!"{binder} ∈ {collection}"
  | .carrier source => "[computed carrier of " ++ source ++ "]"
  | .operationResult text operand => s!"[{operand.elim "equation above" renderReference} under {text}]"
  | .inductionSubject source => s!"[induction on {source}]"
  | .inductionEquation => "[induction equation]"
  | .contradictionGoal => "[goal at the contradiction]"
  | .goalBinderDomain => "[domain of the goal binder]"
  | .doubleNegatedGoal => "[double negation of the goal]"
  | .currentGoal => "[current goal]"
  | .namedWitness binder value => s!"{binder} = {value}"
  | .chain previous suffix => s!"[chain after {previous}: {suffix}]"
  | .chainFormula links => "[chain " ++ joined " ; " links ++ "]"
  | .chainEntry links index => s!"[chain entry {index}: " ++ joined " ; " links ++ "]"
  | .displayedFormula first => first.spelling
  | .displayedChain first later entry =>
    let label := entry.elim "chain" fun i => s!"chain entry {i}"
    s!"[{label}: " ++ joined " ; " (#[first.spelling] ++ later) ++ "]"

private partial def bridgeText : BridgeWitness → String
  | .fact reference path => renderReference reference ++ s!" projections {path}"
  | .exists data rest => s!"exists {repr data}; " ++ bridgeText rest
  | .conjunction left right => "⟨" ++ bridgeText left ++ ", " ++ bridgeText right ++ "⟩"

private def renderCloser (name : Name) (premises : Array String) : String :=
  if name == `ring && premises.isEmpty then "ring"
  else name.toString ++ " [" ++ joined ", " premises ++ "]"

mutual
private partial def proofText (depth : Nat) : Proof → String
  | .have remark reason name formula justification rest =>
    padding depth ++ (if remark then "have^remark " else "have^arg ") ++
      renderReason reason ++ " " ++ name.toString ++ ":" ++ writtenText formula ++ " by " ++
      justificationText depth justification ++ " .\n" ++ proofText depth rest
  | .show reason formula justification =>
    padding depth ++ "show " ++ renderReason reason ++ " " ++ writtenText formula ++ " by " ++
      justificationText depth justification
  | .suffices reason formula justification rest =>
    padding depth ++ "suffices " ++ renderReason reason ++ " " ++ writtenText formula ++ " by " ++
      justificationText depth justification ++ " .\n" ++ proofText depth rest
  | .let name type rest =>
    padding depth ++ "let " ++ name.toString ++ ":" ++ writtenText type ++ " .\n" ++ proofText depth rest
  | .suppose name formula rest =>
    padding depth ++ "suppose " ++ name.toString ++ ":" ++ writtenText formula ++ " .\n" ++ proofText depth rest
  | .choose reason name type label formula justification rest =>
    padding depth ++ "choose " ++ renderReason reason ++ " " ++ name.toString ++ ":" ++
      writtenText type ++ ", " ++ label.toString ++ ":" ++ writtenText formula ++ " by " ++
      justificationText depth justification ++ " .\n" ++ proofText depth rest
  | .take term rest =>
    padding depth ++ "take " ++ writtenText term ++ " .\n" ++ proofText depth rest
  | .letDef name term rest =>
    padding depth ++ "let " ++ name.toString ++ " = " ++ writtenText term ++ " .\n" ++ proofText depth rest
  | .split parts =>
    padding depth ++ "split {" ++
      (if parts.isEmpty then "}" else "\n" ++
        joined "\n" (parts.map fun (name, proof) =>
          padding (depth + 1) ++ name.toString ++ " :\n" ++ proofText (depth + 2) proof) ++
        "\n" ++ padding depth ++ "}")
  | .cases targets eliminator parameters side arms =>
    let targetText := if targets.isEmpty then "" else joined " " (targets.map Name.toString) ++ " "
    let parameterText := joined "" (parameters.map fun text => " (" ++ writtenText text ++ ")")
    let sideText := match side with
      | none => ""
      | some (reason, justification) => " " ++ renderReason reason ++ " by " ++ justificationText depth justification
    padding depth ++ "cases " ++ targetText ++ "via " ++ eliminator.toString ++
      parameterText ++ sideText ++ " {" ++
      (if arms.isEmpty then "}" else "\n" ++
        joined "\n" (arms.map fun (name, binders, proof) =>
          padding (depth + 1) ++ name.toString ++
            (if binders.isEmpty then "" else " " ++ joined " " (binders.map Name.toString)) ++
            " .\n" ++ proofText (depth + 2) proof) ++ "\n" ++ padding depth ++ "}")
  | .casesFor targets generalized eliminator parameters side arms =>
    padding depth ++ "for [" ++ joined ", " (generalized.map Name.toString) ++ "]\n" ++
      proofText depth (.cases targets eliminator parameters side arms)

private partial def justificationText (depth : Nat) : Justification → String
  | .inductionBridge => "[apply the induction statement at the written subject using reflexivity]"
  | .supplied term => s!"[supplied {repr term}]"
  | .operation functionText operand => "[computed equation operation " ++ functionText ++
      operand.elim "" (fun ref => " on " ++ renderReference ref) ++ "]"
  | .contradiction partner order latestPath partnerPath =>
    s!"[contradiction latest with {renderReference partner}; order {order}; projections {latestPath}/{partnerPath}]"
  | .bridge witness => "[bridge " ++ bridgeText witness ++ "]"
  | .contradictionByInspection => "evident[this, …]"
  | .contradictionList partners negator positive =>
    s!"[contradiction among this, {joined ", " (partners.map renderReference)}; negator {negator}; positive {positive}]"
  | .closerSupplied name premises => s!"{name}[supplied {repr premises}]"
  | .term text => text
  | .app head arguments =>
    renderReference head ++ joined "" (arguments.map fun argument => " " ++ argumentText depth argument)
  | .tuple components => "⟨" ++ joined ", " (components.map (argumentText depth)) ++ "⟩"
  | .closer name premises => renderCloser name premises
  | .block body => "{\n" ++ proofText (depth + 1) body ++ "\n" ++ padding depth ++ "}"

private partial def argumentText (depth : Nat) : Argument → String
  | .supplied term => s!"[supplied {repr term}]"
  | .closerSupplied name premises => s!"{name}[supplied {repr premises}]"
  | .term text => "(" ++ text ++ ")"
  | .hole => "_"
  | .closer name premises => renderCloser name premises
  | .justification value => justificationText depth value
end

/-- Concrete core syntax of the supplied AST. Raw strings remain source strings. -/
def renderProof (proof : Proof) : String := proofText 0 proof

private def row (path rule detail : String) : Array String :=
  #[path ++ "  " ++ rule ++ (if detail.isEmpty then "" else "  " ++ detail)]

private def indexEdge (path edge : String) (index : Nat) : String :=
  path ++ "." ++ edge ++ "[" ++ toString index ++ "]"

mutual
private partial def proofRows (path : String) : Proof → Array String
  | .have remark reason name formula justification rest =>
    row path "Have" ((if remark then "remark " else "arg ") ++ name.toString ++ " : " ++ writtenText formula) ++
      obligationRows (path ++ ".obligation") reason justification ++ proofRows (path ++ ".rest") rest
  | .show reason formula justification =>
    row path "Show" (writtenText formula) ++ obligationRows (path ++ ".obligation") reason justification
  | .suffices reason formula justification rest =>
    row path "Suffices" (writtenText formula) ++ obligationRows (path ++ ".obligation") reason justification ++
      proofRows (path ++ ".rest") rest
  | .let name type rest =>
    row path "Let" (name.toString ++ " : " ++ writtenText type) ++ proofRows (path ++ ".rest") rest
  | .suppose name formula rest =>
    row path "Suppose" (name.toString ++ " : " ++ writtenText formula) ++ proofRows (path ++ ".rest") rest
  | .choose reason name type label formula justification rest =>
    row path "Choose" (name.toString ++ " : " ++ writtenText type ++ ", " ++ label.toString ++ " : " ++ writtenText formula) ++
      obligationRows (path ++ ".obligation") reason justification ++ proofRows (path ++ ".rest") rest
  | .take term rest =>
    row path "Take" "" ++ row (path ++ ".witness") "A-Term" (writtenText term) ++ proofRows (path ++ ".rest") rest
  | .letDef name term rest =>
    row path "LetDef" (name.toString ++ " = " ++ writtenText term) ++ proofRows (path ++ ".rest") rest
  | .split parts =>
    row path "Split" "" ++ (parts.zipIdx.foldl (fun rows ((name, proof), index) =>
      rows ++ row (indexEdge path "part" index) "part" name.toString ++
        proofRows (indexEdge path "part" index) proof) #[])
  | .cases targets eliminator parameters side arms =>
    let parametersRows := parameters.zipIdx.foldl (fun rows (text, index) =>
      rows ++ row (indexEdge path "parameter" index) "A-Term" (writtenText text)) #[]
    let sideRows := match side with
      | none => #[]
      | some (reason, justification) => obligationRows (path ++ ".side") reason justification
    let armRows := arms.zipIdx.foldl (fun rows ((name, binders, proof), index) =>
      rows ++ row (indexEdge path "arm" index) "arm"
        (name.toString ++ " " ++ joined " " (binders.map Name.toString)) ++
        proofRows (indexEdge path "arm" index) proof) #[]
    row path "Cases" (joined " " (targets.map Name.toString) ++ " via " ++ eliminator.toString) ++
      parametersRows ++ sideRows ++ armRows
  | .casesFor targets generalized eliminator parameters side arms =>
    row path "generalize" (joined ", " (generalized.map Name.toString)) ++
      proofRows path (.cases targets eliminator parameters side arms)

private partial def obligationRows (path : String) (reason : Reason) : Justification → Array String
  | .block body => row path "O-Block" (renderReason reason) ++ proofRows (path ++ ".block") body
  | value => row path "O-Just" (renderReason reason) ++ justificationRows (path ++ ".justification") value

private partial def justificationRows (path : String) : Justification → Array String
  | .inductionBridge => row path "J-Term computed induction bridge" "apply the statement at the written subject using reflexivity"
  | .supplied term => row path "J-Term supplied" s!"{repr term}"
  | .operation functionText operand => row path "J-Term computed operation"
      (functionText ++ operand.elim "" (fun ref => " on " ++ renderReference ref))
  | .contradiction partner order latestPath partnerPath => row path "J-Term contradiction witness"
      s!"latest with {renderReference partner}; order {order}; paths {latestPath}/{partnerPath}"
  | .bridge witness => row path "J-Tuple bridge witness" (bridgeText witness)
  | .contradictionByInspection => row path "J-Closer" "evident[this, …]"
  | j@(.contradictionList ..) => row path "J-Term contradiction witness" (justificationText 0 j)
  | .closerSupplied name premises => row path "J-Closer supplied" s!"{name} {repr premises}"
  | .term text => row path "J-Term" text
  | .app head arguments =>
    row path "J-App" (renderReference head) ++ arguments.zipIdx.foldl (fun rows (argument, index) =>
      rows ++ argumentRows (indexEdge path "argument" index) argument) #[]
  | .tuple components =>
    row path "J-Tuple" "" ++ components.zipIdx.foldl (fun rows (component, index) =>
      rows ++ argumentRows (indexEdge path "component" index) component) #[]
  | .closer name premises => row path "J-Closer" (renderCloser name premises)
  | .block body =>
    row path "No rule" "block outside an obligation" ++ proofRows (path ++ ".block") body

private partial def argumentRows (path : String) : Argument → Array String
  | .supplied term => row path "A-Term supplied" s!"{repr term}"
  | .closerSupplied name premises => row path "A-Closer supplied" s!"{name} {repr premises}"
  | .term text => row path "A-Term" text
  | .hole => row path "A-Hole" "_"
  | .closer name premises => row path "A-Closer" "" ++ row path "J-Closer" (renderCloser name premises)
  | .justification value => row path "A-Just" "" ++ justificationRows (path ++ ".justification") value
end

/-- A source rule skeleton with AST paths. App argument indices count written
arguments, not implicit binder positions; inferred arguments and host judgments
must come from the checked record, rather than this pure source presentation. -/
def renderDerivation (proof : Proof) : String :=
  "Source rule skeleton (AST paths; written arguments only).\n" ++
    "Inferred arguments, leaf terms and typed telescopes belong to the checked record.\n" ++
    joined "\n" (proofRows "root" proof)

end ArtaCore.Input
