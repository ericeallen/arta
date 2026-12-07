module
public import ArtaReader.Input
public import ArtaReader.Grouped

public section
namespace ArtaReader
open Lean

/-- Written notation checks report an author error. All other input decoding retains
the machine errors and the remaining allowance of the request's wire decoder. -/
private def authored {m : Type → Type} [MonadLiftT m Search] (r : m α) : InputRead α := do
  let action : Search α := liftM r
  match ← liftM (m := SearchWork) action.run with
  | .ok value => return value
  | .error why => throw ⟨why⟩

private def requireKeys (j : Json) (keys : List String) : Read Unit := do
  unless (← j.getObj?).toList.map Prod.fst == keys.mergeSort do throw "unexpected notation declaration fields"

private def category : String → InputRead Category
  | "term" => return .term
  | "proposition" => return .proposition
  | "type" => return .type
  | _ => throw ⟨"unknown expression field category"⟩

/-- Phase 1 decodes every row before phase 2 judges any, so a defect of the engine's input in any row
gets no verdict, and only phase 2 locates a refusal. -/
inductive GroupWire where
  | book (name : Name)
  | fixed (name : String)

private def groupWire : Json → Read GroupWire
  | .arr parts => return .book (← nameFrom (.arr parts))
  | .str name => return .fixed name
  | _ => throw "invalid precedence group"

private def GroupWire.judge : GroupWire → InputRead Group
  | .book name => do
    if name.isAnonymous || privateHostName name || (`Arta).isPrefixOf name then throw ⟨"reserved precedence group"⟩
    authored (Lexicon.owner name)
    return .book name
  | .fixed name => do
    let bands := [("∑", Band.generator), ("∏", .generator), ("+", .addition),
      ("application", .application), ("power", .power), ("negative", .negative),
      ("scalarAction", .scalarAction), ("product", .product), ("generator", .generator), ("addition", .addition),
      ("relation", .relation), ("negation", .negation), ("conjunction", .conjunction), ("disjunction", .disjunction),
      ("arrow", .arrow), ("equivalence", .equivalence)]
    let some b := bands.lookup name | throw ⟨s!"unknown fixed precedence group '{name}'"⟩
    return .fixed b

private def association : String → InputRead Association
  | "left" => return .left
  | "right" => return .right
  | "neither" => return .neither
  | _ => throw ⟨"unknown associativity"⟩

inductive PatternWire where
  | big (symbol domain : String)
  | written (text : String) (symbols : List String) (fields : List (String × String))

private def patternWire (j : Json) : Read PatternWire := do
  if let .ok big := field j "big" then
    requireKeys j ["big", "domain"]
    return .big (← big.getStr?) (← (← field j "domain").getStr?)
  requireKeys j ["written", "fields", "symbols"]
  let text ← (← field j "written").getStr?
  let symbols ← (← (← field j "symbols").getArr?).toList.mapM Json.getStr?
  let fields ← (← (← field j "fields").getArr?).toList.mapM fun raw => do
    let #[.str name, cat] ← raw.getArr? | throw "invalid written field"
    return (name, ← cat.getStr?)
  return .written text symbols fields

/-- A v1 row carries its written pattern but no book-file offset. A refusal is located at that
text, in its own UTF-8 coordinates. -/
private def PatternWire.location (i : Nat) : PatternWire → String
  | .big symbol _ => s!"bookRows[{i}].pattern.big bytes [0,{symbol.utf8ByteSize})"
  | .written text .. => s!"bookRows[{i}].pattern.written bytes [0,{text.utf8ByteSize})"

private def PatternWire.judge : PatternWire → InputRead Pattern
  | .big symbol domain => do
    let kind ← match domain with
      | "collection" => pure DomainForm.collection
      | "interval" => pure DomainForm.interval
      | _ => throw ⟨"R5: unknown generator domain"⟩
    return .big symbol kind
  | .written text symbols fields => do
    if let some bad := symbols.find? (!operatorSpelling ·) then throw ⟨s!"illegal notation symbol '{bad}'"⟩
    let fields ← fields.mapM fun (name, cat) => do
      discard <| authored (Lexicon.check .binder name)
      return (name, ← category cat)
    let [tokens] ← authored (Tokens.readPattern text symbols (fields.map Prod.fst)) | throw ⟨"ambiguous notation declaration"⟩
    let mut seen := []
    let mut ps := []
    for t in tokens do
      if let some k := fields.lookup t.text then
        seen := t.text :: seen
        ps := Piece.field k :: ps
      else
        ps := .literal t.text t.role :: ps
    unless seen.reverse == fields.map Prod.fst && seen.eraseDups == seen do
      throw ⟨"each written field must appear once in source order"⟩
    return .pieces ps.reverse

inductive ParamWire where
  | infer
  | instanceArg
  | field (ordinal : Nat)

private def paramWire : Json → Read ParamWire
  | .str "infer" => return .infer
  | .str "instance" => return .instanceArg
  | j => return .field (← j.getNat?)

private def ParamWire.judge (n : Nat) : ParamWire → InputRead (ParamSource n)
  | .infer => return .infer
  | .instanceArg => return .instanceArg
  | .field i => do
    if h : i < n then return .field ⟨i, h⟩
    throw ⟨"field ordinal outside notation declaration"⟩

/-- A template's declaration, its nodes, and the roots of its type and body. -/
structure TemplateWire where
  signature : Signature
  nodes : DecodedNodes
  type : Fin nodes.size
  body : Fin nodes.size

/-- A head's declaration, its nodes, and the root of its type. -/
structure HeadWire where
  signature : Signature
  nodes : DecodedNodes
  type : Fin nodes.size

/-- A row's target after phase 1. A target the author may not name here is the author's defect,
refused in phase 2 at its old place. A target the author may name must be declared: a missing
declaration is a defect of the engine's own input, so phase 1 gives the request no verdict. -/
inductive TargetWire where
  | priorField (position : Nat) (nodes : DecodedNodes) (type : Fin nodes.size)
  | template (declared : TemplateWire)
  | head (name : Name) (declared : HeadWire)
  | unavailable (why : String)

/-- Roots against nodes that are not admitted, because their target is unavailable. The nodes are
checked under the target's declared universes when it has a declaration, so an undeclared universe
in the client's wire is not hidden behind the author's refusal. -/
private def checkRoots (sigs : Signatures) (nodes : Array Json) (fuel : Nat) (universes : Option (List Name))
    (roots : List Json) : Search Unit := do
  let size ← checkNodes sigs nodes fuel universes
  for root in roots do
    discard <| readIndexBelow size root

/-- Why the author may not name a head here, if not. -/
private def headUnavailable (scope : Scope) (name : Name) : Option String :=
  if privateHostName name then some s!"private host name: {name}"
  else if scope.chapterNames.contains name || [`And, `Or].contains name ||
      (name == `Finset.sum && scope.activeScopes.contains `BigOperators) then none
  else some s!"name unavailable at this position: {name}"

private def targetWire (definition : Name → Read Signature) (sigs : Signatures) (scope : Scope) (fuel : Nat)
    (owner : Name) (target : Json) (nodes : Array Json) (type : Json) : Search TargetWire := do
  match target with
  | .num _ => do
    let position ← target.getNat?
    let decoded ← decodeNodes sigs nodes fuel []
    return .priorField position decoded (← decoded.index type)
  | .obj _ => do
    requireKeys target ["body"]
    let name := owner.str "_template"
    let body ← field target "body"
    unless scope.chapterNames.contains name do
      -- `toOption`: a declaration this reader cannot check is no defect of a target the author may not name.
      checkRoots sigs nodes fuel ((definition name).toOption.map (·.levels)) [type, body]
      return .unavailable s!"template definition unavailable at this position: {name}"
    let signature ← definition name
    let decoded ← decodeNodes sigs nodes fuel signature.levels
    return .template ⟨signature, decoded, ← decoded.index type, ← decoded.index body⟩
  | _ => do
    let name ← nameFrom target
    if let some why := headUnavailable scope name then
      checkRoots sigs nodes fuel (sigs[name]?.map (·.levels)) [type]
      return .unavailable why
    let some signature := sigs[name]? | throw s!"template head absent from kernel interface: {name}"
    let decoded ← decodeNodes sigs nodes fuel signature.levels
    return .head name ⟨signature, decoded, ← decoded.index type⟩

structure RowWire where
  private mk ::
  owner : Name
  location : String
  pattern : PatternWire
  group : GroupWire
  groups : List (GroupWire × String)
  tighter : List (GroupWire × GroupWire)
  parameters : List ParamWire
  target : TargetWire

def bookRowOwner (j : Json) : Read Name := do
  nameFrom (← field j "owner")

private def rowWire (definition : Name → Read Signature) (sigs : Signatures) (scope : Scope) (fuel : Nat) (i : Nat)
    (j : Json) :
    Search RowWire := do
  requireKeys j ["owner", "pattern", "group", "groups", "tighter", "target", "nodes", "type", "parameters"]
  let owner ← bookRowOwner j
  let pattern ← patternWire (← field j "pattern")
  let group ← groupWire (← field j "group")
  let groups ← (← (← field j "groups").getArr?).toList.mapM (m := Read) fun pair => do
    let #[g,a] ← pair.getArr? | throw "invalid associativity declaration"
    return (← groupWire g, ← a.getStr?)
  let tighter ← (← (← field j "tighter").getArr?).toList.mapM (m := Read) fun pair => do
    let #[a,b] ← pair.getArr? | throw "invalid precedence edge"
    return (← groupWire a, ← groupWire b)
  let parameters ← (← (← field j "parameters").getArr?).toList.mapM (m := Read) paramWire
  let target ← targetWire definition sigs scope fuel owner (← field j "target") (← (← field j "nodes").getArr?) (← field j "type")
  return ⟨owner, pattern.location i, pattern, group, groups, tighter, parameters, target⟩

/-- Book rows after phase 1, every row before any is judged. -/
structure BookRows where
  private mk ::
  private rows : Array RowWire

def decodeBookRows (definition : Name → Read Signature) (sigs : Signatures) (scope : Scope) (rows : Array Json)
    (fuel : Nat) : Search BookRows := do
  let decoded ← rows.toList.zipIdx.mapM fun (row, i) =>
    Search.within s!"bookRows[{i}]" (rowWire definition sigs scope fuel i row)
  return ⟨decoded.toArray⟩

private def RowWire.judge (c : Context Γ) (table : BookTable) (w : RowWire) : InputRead BookTable := do
  let pattern ← w.pattern.judge
  let group ← w.group.judge
  let groups ← w.groups.mapM fun (g, a) => return (← g.judge, ← association a)
  let edges ← w.tighter.mapM fun (a, b) => return (← a.judge, ← b.judge)
  let sources ← w.parameters.mapM (·.judge pattern.arity)
  let meaning ← match w.target with
    | .priorField pos nodes root => do
      let order ← sources.mapM (m := InputRead) fun | .field i => pure i | _ => throw ⟨"a preceding field takes written arguments"⟩
      unless (order.map Fin.val).mergeSort == List.range pattern.arity do throw ⟨"invalid field permutation"⟩
      let meaning := Meaning.priorField pos order
      let ref ← authored (meaning.resolve Γ)
      let term ← nodes.judge
      let type ← authored (Term.fromWire Γ (term root))
      unless sameInterface type.toWireExpr (c.lookup ref.val.val).type.toWireExpr do throw ⟨"notation type differs from its preceding field"⟩
      let rec arity {Δ : Binders} : Term Δ → Nat
        | .forallE _ _ body _ => 1 + arity body
        | _ => 0
      unless arity type == pattern.arity do throw ⟨"preceding field arity differs from the written notation"⟩
      pure meaning
    | .template t => do
      let term ← t.nodes.judge
      let type ← authored (ClosedExpr.fromWire (term t.type))
      let body ← authored (ClosedExpr.fromWire (term t.body))
      pure (.operation (← authored (Template.ofBody t.signature c.sigs w.owner type body sources)))
    | .head name h => do
      let term ← h.nodes.judge
      let type ← authored (ClosedExpr.fromWire (term h.type))
      pure (Meaning.operation (← authored (Template.ofHead c.sigs name type sources)))
    | .unavailable why => throw ⟨why⟩
  let proposed ← authored (table.declare ⟨w.owner, pattern, group, meaning⟩ groups edges)
  authored (checkGroupedRows c.scope Γ proposed)
  return proposed

/-- Shaped declarations arrive in prefix order. An unsuccessful declaration
leaves the preceding table untouched. Nothing supplied by a book is executed. -/
def BookRows.declare (c : Context Γ) (rows : BookRows) : FormulaRead BookTable :=
  rows.rows.foldlM (init := BookTable.empty) fun table w => do
    match ← ExceptT.adapt Canonical.Error.noVerdict (w.judge c table).run with
    | .ok next => pure next
    | .error why => throw (.refused s!"{w.location}: {why.message}")

/-- Decode every row, then declare them in order. -/
def readBookTable (definition : Name → Read Signature) (c : Context Γ) (rows : Array Json) (fuel : Nat) : FormulaRead BookTable := do
  (← ExceptT.adapt Canonical.Error.noVerdict (decodeBookRows definition c.sigs c.scope rows fuel)).declare c

/-- A request decoded at one boundary: its telescope admitted, its book rows decoded. -/
structure BookRequest where
  request : Request
  rows : BookRows

/-- The compiler's phase order. Phase 1 checks the engine's own input: the whole request and every
book row. Only a request that passes goes to phase 2, which judges the author's content. A defect of
the engine's input therefore gets no verdict wherever it is (§2, class 2), and no verdict depends on
the order of rows. -/
def decodeBookRequest (definition : Name → Read Signature) (sigs : Signatures) (j : Json) (fuel : Nat) :
    Search (Except ArtaEngine.Core.Refusal BookRequest) := do
  let wire ← decodeRequest sigs j fuel
  let rows ← decodeBookRows definition sigs wire.scope wire.bookRows fuel
  return (← wire.judge.run).map fun request => ⟨request, rows⟩

def bookRequest (definition : Name → Read Signature) (sigs : Signatures) (j : Json) (fuel : Nat) : Search BookRequest := do
  liftM (m := Read) ((← decodeBookRequest definition sigs j fuel).mapError (·.message))

/-- Admit the decoded rows in the formula's own telescope, then parse with that table
and the remaining search allowance. -/
def readDecodedFormula (c : Context Γ) (rows : BookRows) (text : String) :
    FormulaRead ((t : BookTable) × ParsedFormula (Library.atScope c.scope) t Γ) := do
  let table ← rows.declare c
  return ⟨table, ← parse c.scope Γ text table⟩

/-- Decode the rows, then read as above. The input length bounds wire-level nesting. -/
def readBookFormula (definition : Name → Read Signature) (c : Context Γ) (rows : Array Json)
    (inputLength : Nat) (text : String) : FormulaRead ((t : BookTable) × ParsedFormula (Library.atScope c.scope) t Γ) := do
  readDecodedFormula c (← ExceptT.adapt Canonical.Error.noVerdict (decodeBookRows definition c.sigs c.scope rows inputLength)) text

end ArtaReader
