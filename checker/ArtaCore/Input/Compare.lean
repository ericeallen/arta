import ArtaCore.Syntax

/-!
Literal structural evidence for the parser pilot. Strings retain their original
bytes: whitespace, generated binder names, references, and justification spelling
all remain observable differences. This is not an equivalence checker.
-/

namespace ArtaCore.Input
open Lean

private def node (tag : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("constructor", Json.str tag) :: fields)

private def nameJson : Name → Json
  | .anonymous => node "anonymous"
  | .str parent value => node "str" [("prefix", nameJson parent), ("value", .str value)]
  | .num parent value => node "num" [("prefix", nameJson parent), ("value", toJson value)]

private def scopeJson {α : Type} (encode : α → Json) : Scope α → Json
  | .all => node "all"
  | .only names => node "only" [("names", .arr (names.map encode))]

private def referenceJson : Reference → Json
  | .telescopeFact index => node "telescopeFact" [("index", toJson index)]
  | .label name => node "label" [("name", nameJson name)]
  | .this => node "this"
  | .formula text => node "formula" [("text", .str text)]

private def reasonJson (reason : Reason) : Json :=
  Json.mkObj [("hence", .bool reason.hence),
    ("facts", scopeJson referenceJson reason.facts),
    ("results", scopeJson nameJson reason.results)]

private def exprJson (term : Expr) : Json := .str (reprStr term)

private def statedCasesJson : StatedCases → Json
  | .excludedMiddle first second =>
    node "excludedMiddle" [("first", .str first), ("second", .str second)]
  | .justified first second => node "justified" [("first", .str first), ("second", .str second)]

private def writtenJson : Written → Json
  | .factType fact => node "factType" [("fact", nameJson fact)]
  | .pointwiseRange collection range => node "pointwiseRange" [("collection", toJson collection), ("range", .str range)]
  | .pointwiseProperty _ index fact property => node "pointwiseProperty" [("index", nameJson index), ("fact", nameJson fact), ("source", .str property)]
  | .authoredClaim value | .bareEnding _ value => writtenJson value
  | .typedDefinition type value => node "typedDefinition" [("type", .str type), ("value", .str value)]
  | .statedCases cases => node "statedCases" [("cases", statedCasesJson cases)]
  | .refusedSubject subject message =>
    node "refusedSubject" [("subject", .str subject), ("message", .str message)]
  | .text source => node "text" [("source", .str source)]
  | .supplied term => node "supplied" [("term", exprJson term)]
  | .binderMembership binder collection => node "binderMembership" [("binder", nameJson binder), ("collection", .str collection)]
  | .carrier source => node "carrier" [("source", .str source)]
  | .operationResult text operand => node "operationResult"
      ([("function", .str text)] ++ operand.toList.map (fun ref => ("operand", referenceJson ref)))
  | .inductionSubject source => node "inductionSubject" [("source", .str source)]
  | .inductionEquation => node "inductionEquation" []
  | .contradictionGoal => node "contradictionGoal" []
  | .goalBinderDomain => node "goalBinderDomain" []
  | .doubleNegatedGoal => node "doubleNegatedGoal" []
  | .currentGoal => node "currentGoal" []
  | .namedWitness binder value => node "namedWitness" [("binder", nameJson binder), ("value", .str value)]
  | .chain previous suffix => node "chain" [("previous", nameJson previous),
      ("suffix", .str suffix)]
  | .chainFormula links => node "chainFormula" [("links", toJson links)]
  | .chainEntry links index => node "chainEntry" [("links", toJson links),
      ("index", toJson index)]
  | .displayedFormula first => node "displayedFormula" [("first", toJson first)]
  | .displayedChain first later entry =>
    node "displayedChain" [("first", toJson first), ("later", toJson later), ("entry", toJson entry)]

private def bridgeJson : BridgeWitness → Json
  | .fact reference path => node "fact" [("reference", referenceJson reference),
      ("path", toJson path)]
  | .exists data rest => node "exists" [("data", exprJson data), ("rest", bridgeJson rest)]
  | .conjunction left right => node "conjunction" [("left", bridgeJson left),
      ("right", bridgeJson right)]

mutual
private partial def justificationJson : Justification → Json
  | .term text => node "term" [("text", .str text)]
  | .supplied term => node "supplied" [("term", exprJson term)]
  | .operation functionText operand => node "operation"
      ([("functionText", .str functionText)] ++ operand.toList.map (fun ref => ("operand", referenceJson ref)))
  | .bridge witness => node "bridge" [("witness", bridgeJson witness)]
  | .contradiction partner order latestPath partnerPath => node "contradiction"
      [("partner", referenceJson partner), ("order", .bool order),
       ("latestPath", toJson latestPath), ("partnerPath", toJson partnerPath)]
  | .contradictionByInspection => node "contradictionByInspection" []
  | .contradictionList partners negator positive => node "contradictionList"
      [("partners", .arr (partners.map referenceJson)), ("negator", toJson negator),
       ("positive", toJson positive)]
  | .closerSupplied name premises => node "closerSupplied"
      [("name", nameJson name), ("premises", .arr (premises.map exprJson))]
  | .app head arguments => node "app" [("head", referenceJson head),
      ("arguments", .arr (arguments.map argumentJson))]
  | .tuple components => node "tuple" [("components", .arr (components.map argumentJson))]
  | .closer name premises => node "closer" [("name", nameJson name),
      ("premises", toJson premises)]
  | .inductionBridge => node "inductionBridge" []
  | .block body => node "block" [("body", proofJson body)]

private partial def argumentJson : Argument → Json
  | .term text => node "term" [("text", .str text)]
  | .supplied term => node "supplied" [("term", exprJson term)]
  | .hole => node "hole"
  | .closer name premises => node "closer" [("name", nameJson name),
      ("premises", toJson premises)]
  | .closerSupplied name premises => node "closerSupplied"
      [("name", nameJson name), ("premises", .arr (premises.map exprJson))]
  | .justification value => node "justification" [("value", justificationJson value)]

/-- An exhaustive literal representation of the proof tree, including leaf spelling. -/
partial def proofJson : Proof → Json
  | .have remark reason label formula justification rest => node "have"
      [("remark", .bool remark), ("reason", reasonJson reason), ("label", nameJson label),
       ("formula", writtenJson formula), ("justification", justificationJson justification),
       ("rest", proofJson rest)]
  | .show reason formula justification => node "show"
      [("reason", reasonJson reason), ("formula", writtenJson formula),
       ("justification", justificationJson justification)]
  | .suffices reason formula justification rest => node "suffices"
      [("reason", reasonJson reason), ("formula", writtenJson formula),
       ("justification", justificationJson justification), ("rest", proofJson rest)]
  | .let name type rest => node "let" [("name", nameJson name),
      ("type", writtenJson type), ("rest", proofJson rest)]
  | .suppose name formula rest => node "suppose" [("name", nameJson name),
      ("formula", writtenJson formula), ("rest", proofJson rest)]
  | .choose reason name type label formula justification rest => node "choose"
      [("reason", reasonJson reason), ("name", nameJson name), ("type", writtenJson type),
       ("label", nameJson label), ("formula", writtenJson formula),
       ("justification", justificationJson justification), ("rest", proofJson rest)]
  | .take term rest => node "take" [("term", writtenJson term), ("rest", proofJson rest)]
  | .letDef name term rest => node "letDef" [("name", nameJson name),
      ("term", writtenJson term), ("rest", proofJson rest)]
  | .split parts => node "split" [("parts", .arr (parts.map fun (name, body) =>
      Json.mkObj [("name", nameJson name), ("body", proofJson body)]))]
  | .cases targets eliminator parameters side arms => node "cases"
      [("targets", .arr (targets.map nameJson)), ("eliminator", nameJson eliminator),
       ("parameters", .arr (parameters.map writtenJson)),
       ("side", match side with
         | none => Json.null
         | some (reason, justification) => Json.mkObj [("reason", reasonJson reason),
             ("justification", justificationJson justification)]),
       ("arms", .arr (arms.map fun (name, binders, body) => Json.mkObj
         [("name", nameJson name), ("binders", .arr (binders.map nameJson)),
          ("body", proofJson body)]))]
  | .casesFor targets generalized eliminator parameters side arms => node "casesFor"
      [("targets", .arr (targets.map nameJson)),
       ("generalized", .arr (generalized.map nameJson)), ("eliminator", nameJson eliminator),
       ("parameters", .arr (parameters.map writtenJson)),
       ("side", match side with
         | none => Json.null
         | some (reason, justification) => Json.mkObj [("reason", reasonJson reason),
             ("justification", justificationJson justification)]),
       ("arms", .arr (arms.map fun (name, binders, body) => Json.mkObj
         [("name", nameJson name), ("binders", .arr (binders.map nameJson)),
          ("body", proofJson body)]))]
end

private def difference (path : String) (parsed handBuilt : Option Json) : String :=
  let render := fun value => match value with
    | none => "<missing>"
    | some json => json.compress
  s!"{path}: parsed={render parsed}; handBuilt={render handBuilt}"

private partial def jsonDifferences (path : String) (parsed handBuilt : Json) : Array String := Id.run do
  if parsed == handBuilt then return #[]
  match parsed, handBuilt with
  | .obj left, .obj right =>
    let mut differences := #[]
    for (key, value) in left.toList do
      let fieldPath := path ++ "[" ++ (Json.str key).compress ++ "]"
      match right.get? key with
      | none => differences := differences.push (difference fieldPath (some value) none)
      | some other => differences := differences ++ jsonDifferences fieldPath value other
    for (key, value) in right.toList do
      if (left.get? key).isNone then
        let fieldPath := path ++ "[" ++ (Json.str key).compress ++ "]"
        differences := differences.push (difference fieldPath none (some value))
    return differences
  | .arr left, .arr right =>
    let mut differences := #[]
    if left.size != right.size then
      differences := differences.push (difference (path ++ ".length")
        (some (toJson left.size)) (some (toJson right.size)))
    for index in [:max left.size right.size] do
      let fieldPath := path ++ "[" ++ toString index ++ "]"
      match left[index]?, right[index]? with
      | some value, some other =>
        differences := differences ++ jsonDifferences fieldPath value other
      | value, other => differences := differences.push (difference fieldPath value other)
    return differences
  | _, _ => return #[difference path (some parsed) (some handBuilt)]

/-- Every literal difference; zero differences asserts structural identity, with
no quotient by binder renaming, whitespace, or equivalent proof terms. -/
def structuralDifferences (parsed handBuilt : Proof) : Array String :=
  jsonDifferences "$" (proofJson parsed) (proofJson handBuilt)

end ArtaCore.Input
