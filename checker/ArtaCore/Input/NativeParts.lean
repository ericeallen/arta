import ArtaCore.Input.HeadingProtocol
import ArtaCore.Input.HeadingFormulas
import ArtaReader.ReadText

/-! The statement’s parts are resolved before reading any body. The returned bridge
and formulas are computed from the statement, never from a certificate. -/
namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

private def conjunction (items : Array String) : String :=
  String.intercalate " ∧ " (items.toList.map fun s => s!"({s})")

private def projection (value : String) (count index : Nat) : String :=
  value ++ String.join (List.replicate index ".2") ++ if index + 1 < count then ".1" else ""

private def tuple (items : Array String) : String :=
  if items.size == 1 then items[0]! else "⟨" ++ String.intercalate ", " items.toList ++ "⟩"

private def sourceSlice (source : String) (node : Syntax) : TermElabM String := do
  let some first := node.getPos? | throwError "parts: missing source position"
  let some last := node.getTailPos? | throwError "parts: missing source end"
  return (String.Pos.Raw.extract source first last).trimAscii.toString

private def expressionText (expression : Expr) : TermElabM String :=
  withOptions (fun opts => opts.setBool `pp.fullNames true |>.setBool `pp.universes false
      |>.setBool `pp.structureInstances false) do
    return (← PrettyPrinter.ppExpr expression).pretty

/-- Part names and headings use the same whitespace normalization. -/
def normalizePartDescriptor (text : String) : String :=
  " ".intercalate ((text.replace "\t" " ").splitOn " " |>.filter (!·.isEmpty))

private def statementLabelSpelling (label : Syntax) : String :=
  Arta.Numbering.labelSpelling (Arta.LabelledLists.itemLabelWords label)

/-- Matching substitutes whole parameter subterms. It never abstracts over a
bound variable, unfolds a definition, or solves a higher-order application. -/
private partial def matchFirstOrder (parameters : MVarIdSet) (pattern value : Expr) :
    MetaM Bool := do
  let pattern := (← instantiateMVars pattern).consumeMData
  let value := (← instantiateMVars value).consumeMData
  match pattern, value with
  | .mvar id, _ =>
    unless parameters.contains id && !value.hasLooseBVars && !value.hasExprMVar do return false
    id.assign value
    return true
  | .bvar i, .bvar j => return i == j
  | .fvar i, .fvar j => return i == j
  | .sort u, .sort v => isLevelDefEq u v
  | .const a us, .const b vs =>
    unless a == b && us.length == vs.length do return false
    (us.zip vs).allM fun (u, v) => isLevelDefEq u v
  | .app f a, .app g b =>
    return (← matchFirstOrder parameters f g) && (← matchFirstOrder parameters a b)
  | .lam _ a b bi, .lam _ c d bj | .forallE _ a b bi, .forallE _ c d bj =>
    return bi == bj && (← matchFirstOrder parameters a c) && (← matchFirstOrder parameters b d)
  | .letE _ a v b _, .letE _ c w d _ =>
    return (← matchFirstOrder parameters a c) && (← matchFirstOrder parameters v w) &&
      (← matchFirstOrder parameters b d)
  | .lit a, .lit b => return a == b
  | .proj a i e, .proj b j f => return a == b && i == j && (← matchFirstOrder parameters e f)
  | _, _ => return false

/-- A registered rule has determined parameters followed by named proof
premises. The declaration order, not successful tactic elaboration, selects it. -/
def declaredRuleParts? (rule : Name) (target : Expr)
    (declarations : Array PartRule) :
    MetaM (Option Arta.ProofParts.Obligation) := do
  let entries := declarations.filter (·.rule == rule)
  if entries.isEmpty then return none
  let count := entries.foldl (fun count entry => max count (entry.premise + 1)) 0
  unless (Array.range count).all (fun index => entries.any (·.premise == index)) do return none
  let head ← mkConstWithFreshMVarLevels rule
  let rec read (applied type : Expr) (parameters : MVarIdSet) (arguments premises : Array Expr)
      (fuel : Nat) : MetaM (Option Arta.ProofParts.Obligation) := do
    if premises.size == count then
      unless ← matchFirstOrder parameters type target do return none
      let types ← premises.mapM fun premise => do instantiateMVars (← inferType premise)
      let parametersDetermined ← arguments.allM fun argument => do
        if premises.contains argument then return true
        return !(← instantiateMVars argument).hasMVar
      unless parametersDetermined && types.all (!·.hasMVar) do return none
      let introduce ← withLocalDeclsDND (types.mapIdx fun index type =>
          (.mkSimple s!"part{index}", type)) fun facts => do
        for (premise, fact) in premises.zip facts do premise.mvarId!.assign fact
        mkLambdaFVars facts (← instantiateMVars applied)
      unless !introduce.hasMVar do return none
      return some {
        parts := types.mapIdx fun index proposition => {
          names := (entries.filter (·.premise == index)).map
            (fun entry => " ".intercalate entry.words), proposition }, introduce }
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let .forallE _ domain body info := type.consumeMData | return none
      let isPremise := info.isExplicit && (← isProp domain)
      unless isPremise || premises.isEmpty do return none
      let argument ← mkFreshExprMVar domain
      let parameters := if isPremise then parameters else parameters.insert argument.mvarId!
      let premises := if isPremise then premises.push argument else premises
      read (mkApp applied argument) (body.instantiate1 argument) parameters
        (arguments.push argument) premises fuel
  let saved ← saveState
  let result ← read head (← inferType head) {} #[] #[] ((← inferType head).getForallBinderNames.length + 1)
  if result.isNone then saved.restore
  return result

private def uniqueParts (target : Expr) (declarations : Array PartRule) : MetaM (Option Arta.ProofParts.Obligation) := do
  unless target.isAppOfArity `ExistsUnique 2 do return none
  let domain := target.getAppArgs[0]!
  let predicate := target.getAppArgs[1]!
  let existence ← mkAppM ``Exists #[predicate]
  let uniqueness ← withLocalDeclD `x domain fun x =>
    withLocalDeclD `y domain fun y => do
      mkForallFVars #[x, y] (← mkArrow (mkApp predicate x)
        (← mkArrow (mkApp predicate y) (← mkEq x y)))
  let introduce ← withLocalDeclsDND #[(`existence, existence), (`uniqueness, uniqueness)] fun facts => do
    mkLambdaFVars facts (← mkAppM `existsUnique_of_exists_of_unique facts)
  let entries := declarations.filter (·.rule == ``Arta.Rule.uniqueParts)
  let aliases := fun index => (entries.filter (·.premise == index)).map
    (fun entry => " ".intercalate entry.words)
  unless !(aliases 0).isEmpty && !(aliases 1).isEmpty do return none
  return some { parts := #[⟨aliases 0, existence⟩, ⟨aliases 1, uniqueness⟩], introduce }

/-- The rule, quantified-parts and structure cases. Unique existence is
recognized as stated, before exposing its existential implementation. -/
private partial def introductionParts? (target : Expr) (declarations : Array PartRule) : MetaM (Option Arta.ProofParts.Obligation) := do
  let rules := declarations.map (·.rule) |>.toList.eraseDups
  for rule in rules do
    if rule == ``Arta.Rule.uniqueParts then
      if let some parts ← uniqueParts target declarations then return some parts
    if let some parts ← declaredRuleParts? rule target declarations then return some parts
  if let .forallE name domain body info := target.consumeMData then
    return ← withLocalDecl name info domain fun value => do
      let some inner ← introductionParts? (body.instantiate1 value) declarations | return none
      let parts ← inner.parts.mapM fun part =>
        return { part with proposition := ← mkForallFVars #[value] part.proposition }
      let introduce ← withLocalDeclsDND (parts.mapIdx fun index part =>
          (.mkSimple s!"part{index}", part.proposition)) fun facts => do
        mkLambdaFVars facts (← mkLambdaFVars #[value]
          (mkAppN inner.introduce (facts.map (mkApp · value))))
      return some { parts, introduce }
  let some (conjunction, build) ← Arta.structureAsConjunction? target | return none
  let some name := target.getAppFn.constName? | return none
  let some (.inductInfo info) := (← getEnv).find? name | return none
  let some (.ctorInfo constructor) := (← getEnv).find? info.ctors[0]! | return none
  let fields := getStructureFields (← getEnv) name
  let rec propositions (formula : Expr) (count : Nat) : Array Expr :=
    if count ≤ 1 then #[formula] else
      match formula.and? with
      | some (first, rest) => #[first] ++ propositions rest (count - 1)
      | none => #[formula]
  let parts := (propositions conjunction constructor.numFields).mapIdx fun index proposition =>
    (⟨#[s!"({fields[index]!.toString.replace "_" " "})"], proposition⟩ : Arta.ProofParts.Part)
  let introduce ← withLocalDeclsDND (parts.mapIdx fun index part =>
      (.mkSimple s!"part{index}", part.proposition)) fun facts => do
    let mut value := facts.back!
    for fact in facts.pop.reverse do value ← mkAppM ``And.intro #[fact, value]
    mkLambdaFVars facts (mkApp build value)
  return some { parts, introduce }

/-- The value `stx` elaborates to, fully determined, if it elaborates; nothing it does stays. -/
private def elaborated? (stx : Syntax) (proposition : Bool) : TermElabM (Option Expr) := do
  let saved ← saveState
  let result ← try
    let value ← withoutErrToSorry <| if proposition then elabType stx else elabTerm stx none
    synthesizeSyntheticMVarsNoPostponing
    let value ← instantiateMVars value
    pure (if value.hasMVar then none else some value)
  catch _ => pure none
  saved.restore (restoreInfo := true)
  return result

private def convertible (left right : Expr) : TermElabM Bool := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) left right with
  | .ok result => return result
  | .error error => Arta.throwKernelError error "parts: kernel conversion failed"

/-- How a heading's text that is read as a formula is checked: the semantics
("Written terms") makes every formula a book writes `stated`, so a part a heading names
by its formula is checked as a claim's formula is. The parser supplies the reader's check. -/
structure PartScreen where
  /-- The interface whose kinds a written formula may use (`NativeReading.checkKinds`). -/
  interface : Interface
  /-- The reading of a part heading's formula that elaborates, a proposition or, where
  `proposition` is false, a term: the reader's `stated` reading, which refuses what is not
  stated, where the parser has an interface; Lean's own, the third argument, where it has none. -/
  read : String → Bool → Expr → TermElabM Expr

/-- The term a part heading's text `text` reads as, if it is one. A heading keeps its text as
written, so what Arta refuses in it, a number with a bare point or a spelling, is refused here
(`Arta.ReadText`), as it is where a sentence is read. The message quotes the heading, as those of its
other faults do, since this client prints no position. -/
private def headingTerm? (text : String) : TermElabM (Option Syntax) := do
  match ← Arta.ReadText.term #[{ text }] with
  | .read stx => return some stx
  | .noTerm => return none
  | .refused _ why => throwError "parts: {why} In this heading: {text}"

/-- The term that a part's formula `text` reads as: one the checker prints, or one the statement
holds, which its own reader has read. -/
private def formulaTerm? (text : String) : TermElabM (Option Syntax) :=
  return (Lean.Parser.runParserCategory (← getEnv) `term text).toOption

/-- The formula that `stx`, the reading of `text`, states: none unless it passes the kind
screen, which runs before anything elaborates it, since Lean's elaborator would run whatever
program a node of an undeclared kind, as `by_elab`, carries; then, once Lean reads it, the
reading the parser gives it (`PartScreen.read`), the reader's own where it has an interface. A text that fails the screen is no formula a book may write, so it names no part
by its formula. -/
private def screenedFormula? (screen : PartScreen) (stx : Syntax) (text : String)
    (proposition : Bool) : TermElabM (Option Expr) := do
  try (NativeReading.checkKinds screen.interface stx).run' {} catch _ => return none
  let some elaborated ← elaborated? stx proposition | return none
  return some (← screen.read text proposition elaborated)

/-- The formula a heading's text states (`screenedFormula?`), if it reads as a term. -/
private def headingFormula? (screen : PartScreen) (text : String) (proposition : Bool) :
    TermElabM (Option Expr) := do
  let some stx ← headingTerm? text | return none
  screenedFormula? screen stx text proposition

/-- Why a heading's text is no formula a book may write, where it parses as a term and fails the
kind screen: added to the refusal of a heading that names no part, so that it gives the reason. -/
private def kindRefusal (screen : PartScreen) (text : String) : TermElabM String := do
  let some stx ← headingTerm? text | return ""
  try
    (NativeReading.checkKinds screen.interface stx).run' {}
    return ""
  catch error =>
    Arta.Unanswered.rethrow error
    return s!"; as a formula, it is not one a book may write: {← error.toMessageData.toString}"

private def selectPart? (screen : PartScreen) (parts : Array Arta.ProofParts.Part) (descriptor : String) :
    TermElabM (Option Nat) := do
  let descriptor := normalizePartDescriptor descriptor
  if let some index := parts.findIdx? (·.names.contains descriptor) then return some index
  if descriptor.endsWith " is well defined" then
    if let some function ← headingFormula? screen
        ((descriptor.dropEnd " is well defined".length).toString) false then
      if let some index := parts.findIdx? (fun part => part.names.contains "well defined" &&
          (part.proposition.find? (sameTerm function ·)).isSome) then return some index
  let some proposition ← headingFormula? screen descriptor true | return none
  parts.findIdxM? (fun part => convertible part.proposition proposition)

private def selectParts (screen : PartScreen) (parts : Array Arta.ProofParts.Part) (heading : String) :
    TermElabM (Array Nat) := do
  if let some index ← selectPart? screen parts heading then return #[index]
  (Arta.ProofParts.splitDescriptors heading).mapM fun descriptor => do
    let some index ← selectPart? screen parts descriptor
      | throwError "parts: this heading names no declared part: {descriptor}{← kindRefusal screen descriptor}"
    return index

/-- Printing a derived part can expose its predicate as a lambda. Carry the
names from the derivation across the print only where the terms agree. -/
private def printedBinderNames (screen : PartScreen) (text : String) (source : Expr) : TermElabM (Array Name) := do
  let printed? ← (← formulaTerm? text).bindM fun stx => screenedFormula? screen stx text true
  let some printed := printed? | throwError "parts: cannot read the derived formula {text}"
  if sameTerm printed source then return binderNames source
  let reduced ← Core.betaReduce source
  if sameTerm printed reduced then return binderNames reduced
  return binderNames (anonymousBinders printed)

/-- Every descriptor has already selected its part. A label inherits that
part's binders, while a checked formula states the goal again in its own words. -/
private def partBinderNames (screen : PartScreen) (parts : Array Arta.ProofParts.Part)
    (formulas headings : Array String) (groups : Array (Array Nat)) (sources : Option (Array Expr)) :
    TermElabM (Option (Array Name) × Bool) := NativeReading.inspectingBinders do
  unless parts.any (NativeReading.hasWitnessBinder ·.proposition) do return (none, false)
  let mut restated : Array (Option Expr) := Array.replicate parts.size none
  for heading in headings, group in groups do
    let descriptors := if group.size == 1 then #[heading] else Arta.ProofParts.splitDescriptors heading
    for descriptor in descriptors, index in group do
      let part := parts[index]!
      if NativeReading.hasWitnessBinder part.proposition &&
          !part.names.contains (normalizePartDescriptor descriptor) && !descriptor.endsWith " is well defined" then
        if let some stated ← headingFormula? screen descriptor true then
          let some tree ← headingTerm? descriptor
            | throwError "parts: lost the syntax of a checked part heading"
          let source ← NativeReading.writtenBinderSource screen.interface (← getLCtx) (pure tree) stated
          restated := restated.set! index (some source)
  let restatedWitness := restated.any Option.isSome
  if sources.isNone && !restatedWitness then return (none, false)
  let names ← (Array.range parts.size).mapM fun index => do
    if let some source := restated[index]! <|> (sources.bind (·[index]?)) then
      return ← printedBinderNames screen formulas[index]! source
    -- The other parts of a labelled conjunction still use their original text.
    let some tree ← formulaTerm? formulas[index]! | throwError "parts: lost a labelled formula"
    let source ← NativeReading.writtenBinderSource screen.interface (← getLCtx) (pure tree) parts[index]!.proposition
    return binderNames source
  return (some (groups.flatMap fun group => group.flatMap (names[·]!)), restatedWitness)

private def assemblePlan (screen : PartScreen) (parts : Array Arta.ProofParts.Part) (formulas headings : Array String)
    (groups : Array (Array Nat)) (introduction : String) (sources : Option (Array Expr) := none) : TermElabM PartPlan := do
  let aliases := parts.map (fun part => part.names.map normalizePartDescriptor)
  let names := aliases.map (·[0]!)
  let groupFormulas := groups.map fun group => conjunction (group.map (formulas[·]!))
  let aggregate := conjunction groupFormulas
  let (aggregateBinders, restatedWitness) ← partBinderNames screen parts formulas headings groups sources
  let mut supplied := Array.replicate names.size ""
  for (group, i) in groups.zipIdx do
    for (index, j) in group.zipIdx do
      supplied := supplied.set! index (projection (projection "h" groups.size i) group.size j)
  let assembled := if introduction.isEmpty then tuple supplied
    else s!"({introduction}) {String.intercalate " " (supplied.toList.map fun s => s!"({s})")}"
  let canonical := (groups.size == names.size &&
    (groups.zipIdx).all (fun (group, index) => group == #[index])) || groups == #[Array.range names.size]
  return {
    names, aliases, formulas, groups, groupFormulas, aggregate, aggregateBinders, restatedWitness,
    bridge := if introduction.isEmpty && canonical then "" else s!"fun h => {assembled}" }

private def partition (screen : PartScreen) (parts : Array Arta.ProofParts.Part) (headings : Array String) :
    TermElabM (Array (Array Nat)) := do
  let groups ← headings.mapM (selectParts screen parts)
  let mut seen := #[]
  for group in groups do
    if group.isEmpty then throwError "parts: this heading names no part"
    for index in group do
      if seen.contains index then throwError "parts: part {parts[index]!.names[0]!} is named twice"
      seen := seen.push index
  for (part, index) in parts.zipIdx do
    unless seen.contains index do throwError "parts: part {part.names[0]!} is never named"
  return groups

private def labelEdge? (descriptor : String) : TermElabM (Option (String × String)) := do
  let .ok node := Lean.Parser.runParserCategory (← getEnv) `arta_label_formula descriptor
    | return none
  let some (.implies left right) := Arta.Labels.shape? node | return none
  return some (Arta.Labels.spelling left, Arta.Labels.spelling right)

/-- Reachability is over label identities, including labels with equal formulas.
No logical inference can stand in for a missing path in this source graph. -/
private def reachable (edges : Array (Nat × Nat)) (start finish : Nat) : Bool := Id.run do
  let mut pending := #[start]
  let mut seen := #[start]
  while !pending.isEmpty do
    let node := pending[0]!
    pending := pending.extract 1 pending.size
    if node == finish then return true
    for (sourceIndex, targetIndex) in edges do
      if sourceIndex == node && !seen.contains targetIndex then
        seen := seen.push targetIndex
        pending := pending.push targetIndex
  return false

private def equivalentPlan (screen : PartScreen) (body : Syntax) (headings : Array String) :
    TermElabM PartPlan := do
  let items := Arta.LabelledLists.itemsOf body
  let labels := items.map (fun (label, _) => statementLabelSpelling label)
  unless labels.size ≥ 2 do throwError "parts: equivalent conditions need at least two labels"
  let propositions ← items.mapM fun (_, formula) => do
    let value ← withoutErrToSorry <| elabType formula
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars value
  let canonical ← (Array.range labels.size).mapM fun index => do
    let next := (index + 1) % labels.size
    return (⟨#[s!"{labels[index]!} implies {labels[next]!}"],
      ← mkArrow propositions[index]! propositions[next]!⟩ : Arta.ProofParts.Part)
  let mut edges : Array (Nat × Nat) := #[]
  let mut parts : Array Arta.ProofParts.Part := #[]
  let mut groups := #[]
  for heading in headings do
    let whole := heading
    let descriptors := if (← labelEdge? whole).isSome || (← selectPart? screen canonical whole).isSome then
        #[whole] else Arta.ProofParts.splitDescriptors heading
    let mut group := #[]
    for descriptor in descriptors do
      let (sourceIndex, targetIndex) ← if let some (left, right) ← labelEdge? descriptor then do
          let some sourceIndex := labels.findIdx? (· == left)
            | throwError "parts: implication names no declared source label: {left}"
          let some targetIndex := labels.findIdx? (· == right)
            | throwError "parts: implication names no declared target label: {right}"
          pure (sourceIndex, targetIndex)
        else do
          let some index ← selectPart? screen canonical descriptor
            | throwError "parts: this heading names no declared implication: {descriptor}{← kindRefusal screen descriptor}"
          pure (index, (index + 1) % labels.size)
      if edges.contains (sourceIndex, targetIndex) then
        throwError "parts: implication {labels[sourceIndex]!} implies {labels[targetIndex]!} is named twice"
      group := group.push edges.size
      edges := edges.push (sourceIndex, targetIndex)
      parts := parts.push ⟨#[s!"{labels[sourceIndex]!} implies {labels[targetIndex]!}"],
        ← mkArrow propositions[sourceIndex]! propositions[targetIndex]!⟩
    if group.isEmpty then throwError "parts: this heading names no implication"
    groups := groups.push group
  for sourceIndex in [:labels.size] do
    for targetIndex in [:labels.size] do
      unless reachable edges sourceIndex targetIndex do
        throwError "parts: no source implication path from {labels[sourceIndex]!} to {labels[targetIndex]!}"
  let introduce ← withLocalDeclsDND (parts.mapIdx fun index part =>
      (.mkSimple s!"edge{index}", part.proposition)) fun facts => do
    let graph := edges.zip facts |>.map fun ((sourceIndex, targetIndex), fact) => (sourceIndex, targetIndex, fact)
    let mut chain := Lean.mkConst ``True.intro
    for index in (List.range (labels.size - 1)).reverse do
      let some forward ← Arta.Conditions.pathProof? propositions graph index (index + 1)
        | throwError "parts: checked forward source path disappeared"
      let some backward ← Arta.Conditions.pathProof? propositions graph (index + 1) index
        | throwError "parts: checked backward source path disappeared"
      let link ← mkAppM ``Iff.intro #[forward, backward]
      chain ← mkAppM ``And.intro #[link, chain]
    mkLambdaFVars facts chain
  let formulas ← parts.mapM (fun part => expressionText part.proposition)
  let sources ← if propositions.any NativeReading.hasWitnessBinder then NativeReading.inspectingBinders do
    let ctx ← getLCtx
    let written ← (items.zip propositions).mapM fun ((_, tree), p) =>
      NativeReading.writtenBinderSource screen.interface ctx (pure tree) p
    return some (edges.map fun (a, b) => Lean.mkForall .anonymous .default written[a]! written[b]!)
  else pure none
  assemblePlan screen parts formulas headings groups (← expressionText introduce) sources

/-- Source labels have priority. Otherwise use the imported introduction-part
registry, including its quantified-parts bridge; no proof block is elaborated. The statement is
elaborated only once its kind screen has passed (`ScreenedHeading`). -/
def readPartPlan (source : String) (heading : ScreenedHeading) (headings : Array String)
    (screen : PartScreen) (declarations : Array PartRule) : TermElabM PartPlan := do
  let body := Arta.Preamble.conclusionBody heading.statement[1]
  if body.isOfKind `Arta.LabelledLists.labelledBody && Arta.LabelledLists.siteOf body == .equivalent then
    return ← equivalentPlan screen body headings
  let (parts, formulas, introduction, sources) ← if body.isOfKind `Arta.LabelledLists.labelledBody &&
      Arta.LabelledLists.siteOf body == .conjunction then do
    let items := Arta.LabelledLists.itemsOf body
    let parts ← items.mapM fun (label, formula) => do
      let proposition ← withoutErrToSorry <| elabType formula
      synthesizeSyntheticMVarsNoPostponing
      return (⟨#[statementLabelSpelling label], ← instantiateMVars proposition⟩ : Arta.ProofParts.Part)
    let formulas ← items.mapM fun (_, formula) => sourceSlice source formula
    pure (parts, formulas, "", none)
  else do
    let goal ← withoutErrToSorry <| elabType body
    synthesizeSyntheticMVarsNoPostponing
    let goal ← instantiateMVars goal
    let some obligation ← introductionParts? goal declarations
      | throwError "parts: no first-order declared introduction parts for the written goal"
    let formulas ← obligation.parts.mapM (fun part => expressionText part.proposition)
    let sources ← if obligation.parts.any (NativeReading.hasWitnessBinder ·.proposition) then NativeReading.inspectingBinders do
      let written ← NativeReading.writtenBinderSource screen.interface (← getLCtx) (pure body) goal
      -- Only binders copied from the heading carry this private prefix.
      -- An introduction rule's own binders have ordinary library names.
      let key ← mkFreshUserName `artaPartBinder
      let tagged := mapBinderNames (fun n => if n.isAnonymous then n else key.appendCore n) written
      let some derived ← introductionParts? tagged declarations | throwError "parts: lost the source of an introduction part"
      let recover := fun n => if key.isPrefixOf n then n.replacePrefix key .anonymous else .anonymous
      pure (some (derived.parts.map fun p => mapBinderNames recover p.proposition))
    else pure none
    pure (obligation.parts, formulas, ← expressionText obligation.introduce, sources)
  assemblePlan screen parts formulas headings (← partition screen parts headings) introduction sources

end ArtaCore.Input.Parser
