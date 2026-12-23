import ArtaReader.Structure
import ArtaReader.Spelling

/-! One reading of a sentence's own reasons, shared by the strict prose rules. -/

namespace Arta.ProseReason

open Lean Meta Elab

/-- The reason syntax owned by one sentence or assertion. Nested assertions and proof
justifications own their reasons independently. `explicit` means that the text states a
reason beyond an inferential connective or a reference to `this` alone. -/
structure Parsed where
  roots : Array Syntax := #[]
  items : Array Syntax := #[]
  explicit : Bool := false
  thisOnly : Bool := false
  definition : Bool := false
  deriving Inhabited

/-- The positional citation itself. Compiler-transparent wrappers are handled by the
elaborated value and its source identifier resolutions, never by a syntax wrapper list. -/
def isThis (stx : Syntax) : Bool :=
  stx.isOfKind ``citedThis || (stx.isIdent && stx.getId == `this)

/-- Parse the syntax once, with the same cited-list reader used by elaboration. A registered
reason that gives a formula or an operation is an explicit reason; its children are still
visited for any citations. Cases alone and inferential connectives provide no named reason. -/
partial def parse (env : Environment) (sentence : Syntax → Bool) (stx : Syntax) : Parsed := Id.run do
  return walk true stx {}
where
  walk (top : Bool) (node : Syntax) (parsed : Parsed) : Parsed := Id.run do
    if node.isOfKind ``justification || Spelling.isQuotation node ||
        (!top && (sentence node || node.isOfKind ``claimHead)) then return parsed
    if node.isOfKind ``citedList then
      return (citedListItems node).foldl (init := parsed) fun parsed item =>
        match citedWord? item with
        | some .definition => { parsed with definition := true, explicit := true }
        | some .recall => { parsed with explicit := true }
        | some .latest => { parsed with items := parsed.items.push item }
        | some .equation => { parsed with explicit := true, items := parsed.items.push item }
        | some .induction =>
          { parsed with
            explicit := true
            items := parsed.items.push (mkNode ``inductionHypotheses #[]) }
        | some _ => parsed
        | none =>
          { parsed with
            items := parsed.items.push item }
    let reason := !(reasonElabAttribute.getValues env node.getKind).isEmpty
    let known := node.isOfKind ``linkSince
    let word := (`Arta.ReasonWord).isPrefixOf node.getKind
    let asserted? := (sentenceWordOf? node.getKind).map (·.1)
    let definition := asserted? == some .definition
    let assumption := asserted? == some .induction ||
      asserted? == some .equation
    let parsed := { parsed with
      roots := if reason || known then parsed.roots.push node else parsed.roots
      items := if asserted? == some .induction then
        parsed.items.push (mkNode ``inductionHypotheses #[])
        else if asserted? == some .equation then
          parsed.items.push (mkNode ``citedEquationAbove #[]) else parsed.items
      definition := parsed.definition || definition
      explicit := parsed.explicit || known || definition || assumption ||
        (reason && !word && !node.isOfKind ``byCited && !node.isOfKind ``subjectReason) }
    return node.getArgs.foldl (fun parsed child => walk false child parsed) parsed

/-- How a resolved citation names its target in the conformance reading record. -/
inductive CitationKind where
  | equationAbove
  | inductionHypothesis
  | number
  | this
  | formula
  | label
  deriving BEq, Repr

/-- Wire tag of a citation kind in `arta-reading/1`. -/
def CitationKind.wire : CitationKind → String
  | .equationAbove => "equationAbove"
  | .inductionHypothesis => "inductionHypothesis"
  | .number => "number"
  | .this => "this"
  | .formula => "formula"
  | .label => "label"

/-- One actual denotation of a written citation, after ArtaReader's own resolution and Lean's
term elaboration. The complete expression and resolved citation kind are retained so consumers
need not reconstruct them from syntax wrappers. -/
structure Reference where
  written : Syntax
  resolved : Syntax
  expr : Expr
  kind : CitationKind
  named : Bool

/-- The parsed reasons together with their exact local and global references. -/
structure Resolved where
  parsed : Parsed
  references : Array Reference := #[]
  locals : Array FVarId := #[]
  constants : NameSet := {}

/-- Record the denotation of a citation. A function application cites its function, rather
than the hypotheses occurring only as arguments or type parameters. A projected proof cites
the proof it projects, whose actual free variables are collected, never possible names. -/
private def addReference (result : Resolved) (written resolved : Syntax) (expr : Expr)
    (kind : CitationKind) (named : Bool) :
    MetaM Resolved := do
  let expr ← instantiateMVars expr
  let head := expr.consumeMData.getAppFn.consumeMData
  let candidates := if head.isFVar then #[head.fvarId!]
    else (collectFVars {} expr).fvarIds
  let locals ← candidates.filterM fun id => do
    let decl ← id.getDecl
    isProp decl.type
  let locals := locals.foldl (fun ids id => if ids.contains id then ids else ids.push id)
    result.locals
  let constants := match head with
    | .const name _ => result.constants.insert name
    | _ => result.constants
  return { result with
    parsed := { result.parsed with explicit := result.parsed.explicit || named }
    references := result.references.push { written, resolved, expr, kind, named }, locals, constants }

/-- The value of a citation, ignoring compiler metadata and eliminating only beta/zeta
redexes. No definition or local hypothesis is unfolded. -/
partial def citationValue (expr : Expr) : Expr :=
  match expr with
  | .mdata _ body => citationValue body
  | .letE _ _ value body _ => citationValue (body.instantiate1 value)
  | .app .. =>
    let head := citationValue expr.getAppFn
    let args := expr.getAppArgs.map citationValue
    if head.isLambda then citationValue (head.beta args) else mkAppN head args
  | .lam name type body info => .lam name type (citationValue body) info
  | .proj name index value => .proj name index (citationValue value)
  | _ => expr

/-- References in a value, excluding binder types. An authored type annotation does not
make a hypothesis or definition into an additional reason. -/
private partial def valueReferences (expr : Expr) : Array FVarId × NameSet :=
  match expr with
  | .fvar id => (#[id], {})
  | .const name _ => (#[], ({} : NameSet).insert name)
  | .app fn arg => combine (valueReferences fn) (valueReferences arg)
  | .lam _ _ body _ | .forallE _ _ body _ | .mdata _ body => valueReferences body
  | .letE _ _ value body _ => valueReferences (body.instantiate1 value)
  | .proj _ _ value => valueReferences value
  | _ => (#[], {})
where
  combine (a b : Array FVarId × NameSet) : Array FVarId × NameSet :=
    (a.1 ++ b.1, a.2 ++ b.2)

/-- A quoted formula is an explicitly authored reason, rather than an identifier citation. -/
private partial def quotedFormulas (stx : Syntax) : Array Syntax :=
  if let `(‹$_›) := stx then #[stx]
  else if Spelling.isQuotation stx then #[]
  else stx.getArgs.flatMap quotedFormulas

/-- Lean expands a quoted fact to an assumption tactic, whose term-info hole is replaced
by tactic info. Join that tactic's proof goal to the authored quotation's exact occurrence.
The assigned proof retains lexical binding; an eliminated let or a citation-local binder
cannot name an incoming fact occurring in the citation's value. -/
private def hasQuotedFact (quoted : Array Syntax) (trees : PersistentArray InfoTree)
    (incoming : LocalContext) (locals : Array FVarId) (goal : Expr) : TermElabM Bool := do
  let proofs := trees.foldl (init := #[]) fun found tree =>
    tree.foldInfo (init := found) fun _ info found =>
      match info with
      | .ofTacticInfo tactic =>
        if quoted.any (fun stx => (stx.getPos?, stx.getTailPos?) ==
            (tactic.stx.getPos?, tactic.stx.getTailPos?)) then
          found ++ tactic.goalsBefore.toArray
        else found
      | _ => found
  for proof in proofs do
    let .fvar id := citationValue (← instantiateMVars (mkMVar proof)) | continue
    let some decl := incoming.find? id | continue
    unless ← isProp decl.type do continue
    -- Compare the formula requested by the quotation, not the selected hypothesis's
    -- type: assumption may have found that hypothesis by unfolding a definition.
    if locals.contains id then
      let sameGoal ← proof.withContext do isDefEqI (← proof.getType) goal
      unless sameGoal do return true
  return false

/-- Native term elaboration supplies lexical name resolution even inside binders, lets and
arbitrary transparent compiler wrappers. Keep only identities belonging to the incoming
context and occurring in the citation's value. Citation-local binders and unrelated names
mentioned only in a type or an eliminated let cannot provide a reason. This tracks resolved
identities, not the survival of individual proof-term occurrences of the same identity. -/
private def hasNamedReference (written : Syntax) (expr : Expr)
    (goal? : Option Expr) : TermElabM Bool := do
  if isThis written then return false
  -- These grammar forms name a result, definition or hypothesis by the language's own
  -- resolver; they are not terms whose identifier uses need a second reading.
  if written.isOfKind ``inductionHypothesis || written.isOfKind ``inductionHypotheses ||
      written.isOfKind ``claimHypothesis || written.isOfKind ``definitionOf ||
      written.isOfKind ``citedEquationAbove || written.isOfKind `Arta.crossCited ||
      (Numbering.hypothesisPhrase? written).isSome ||
      (written.isLit? scientificLitKind).isSome then return true
  -- Every source spelling goes through the language's citation resolver: words can name
  -- a declared label whether parsed as an identifier, an application or a reserved-word
  -- label slot. Only the resulting ordinary terms need lexical identifier inspection.
  let sources ← Numbering.resolveCitations #[written]
  let env ← getEnv
  if sources.any (fun source => source.isOfKind `Arta.labelCited &&
      Numbering.labelDeclared env source[0][0]) then return true
  let incoming ← getLCtx
  let (locals, constants) := valueReferences (citationValue expr)
  let named (stx : Syntax) (value : Expr) : MetaM Bool := do
    if stx.getId == `this then return false
    -- A field-notation identifier can denote an applied declaration, such as h.symm.
    -- Its head still has to occur in the citation's value, or be an incoming fact.
    match Spelling.identifierHead (← instantiateMVars value) with
    | .fvar id =>
      let some decl := incoming.find? id | return false
      return locals.contains id && (← isProp decl.type)
    | .const name _ =>
      unless constants.contains name do return false
      match (← getEnv).find? name with
      | some (.thmInfo _) | some (.axiomInfo _) | some (.defnInfo _) => return true
      | _ => return ← isProp (← inferType value)
    | _ => return false
  let saved ← saveState
  let savedInfo ← getInfoState
  modifyInfoState fun _ => { enabled := true }
  try
    let quoted := quotedFormulas written
    for source in sources do
      discard <| Term.withoutErrToSorry <| Term.elabTerm source none
    unless quoted.isEmpty do Term.synthesizeSyntheticMVarsNoPostponing
    let info ← getInfoState
    -- These fresh trees are still inside term elaboration, before the command wrapper
    -- supplies their context. Give the shared occurrence index that exact context now.
    let ctx ← CommandContextInfo.save
    let trees := info.trees.map fun tree =>
      .context (.commandCtx ctx) (tree.substitute info.assignment)
    let readings := Spelling.occurrenceReadings trees
    if let some goal := goal? <|> (← WordFormulas.desiredGoal.get) then
      if ← hasQuotedFact quoted trees incoming locals goal then return true
    for identifier in Spelling.authoredIdentifiers written readings do
      if ← named identifier.info.stx identifier.info.expr then return true
    return false
  finally
    saved.restore
    setInfoState savedInfo

/-- Parentheses and explicit-argument notation do not specialize a bare name. Ascriptions
and projections do, so they retain ordinary term elaboration and its expected type. -/
private partial def bareName? (stx : Syntax) : Option Syntax :=
  if stx.isIdent then some stx
  else if stx.isOfKind ``Lean.Parser.Term.paren || stx.isOfKind ``Lean.Parser.Term.explicit then
    bareName? stx[1]
  else none

/-- Compare citation heads modulo universe level parameters on constants. -/
private def sameCitationHead (a b : Expr) : Bool :=
  match a, b with
  | .fvar x, .fvar y => x == y
  | .const x _, .const y _ => x == y
  | _, _ => a == b

/-- Determine the resolved kind of a citation's head from the elaboration info tree,
following whichever branch produced `head` through arbitrary transparent wrappers or
annotations (`paren`, `no_index`, type ascriptions, `@`, etc.) without a syntax wrapper list. -/
private partial def resolvedKindInTree (ctx? : Option ContextInfo) (head : Expr)
    (tree : InfoTree) : Option CitationKind :=
  match tree with
  | .context ctx sub => resolvedKindInTree (ctx.mergeIntoOuter? ctx?) head sub
  | .hole _ => none
  | .node info children =>
    let ctx? := info.updateContext? ctx?
    match info with
    | .ofTermInfo ti =>
      match ctx? with
      | none => none
      | some ctx =>
        let e := (instantiateMVarsCore ctx.mctx ti.expr).1
        let ref := if ti.stx.isOfKind Lean.Parser.Term.identProjKind then ti.stx[0] else ti.stx
        let nodeHead :=
          if ref.isIdent then (Spelling.identifierHead e).consumeMData
          else (citationValue e).getAppFn.consumeMData
        if !sameCitationHead nodeHead head then
          none
        else if ti.stx.isOfKind `«term‹_›» then
          some .formula
        else if ref.isIdent then
          if ref.getId == `this && !ref.getId.hasMacroScopes then
            some .this
          else
            some .label
        else
          let ordered :=
            if ti.stx.isOfKind ``Lean.Parser.Term.let || ti.stx.isOfKind ``Lean.Parser.Term.have then
              children.toList.reverse
            else
              children.toList
          ordered.findSome? (resolvedKindInTree ctx? head)
    | _ =>
      children.toList.findSome? (resolvedKindInTree ctx? head)

/-- Citation kind fixed by ArtaReader's own grammar forms before term elaboration. -/
private def grammarCitationKind? (written resolved : Syntax) : Option CitationKind :=
  if written.isOfKind ``citedEquationAbove then some .equationAbove
  else if written.isOfKind ``inductionHypothesis ||
      written.isOfKind ``inductionHypotheses then some .inductionHypothesis
  else if (Numbering.numberText? written).isSome then some .number
  else if isThis written || isThis resolved then some .this
  else none

/-- Resolve every citation at the assertion's recorded native context. Source citations use
the same definition/induction and numbering/part/label resolvers as elaboration. With `native`,
common hints have already passed that source resolver, and link citations are the accepted
terms/labels of a `using` list. They still pass the numbering resolver and term elaboration,
but never repeat hygiene's source-name check on a resolved induction identifier such as `ih`.
Failed resolution is an error, never an exemption for a guessed alternate name. -/
def resolve (parsed : Parsed) (native : Bool := false)
    (origins : Array CitationOrigin := #[]) (goal? : Option Expr := none) : TermElabM Resolved := do
  let mut result : Resolved := { parsed }
  let origins : Array CitationOrigin := if origins.isEmpty then
      parsed.items.map fun written => { written, resolved := written }
    else origins
  for origin in origins do
    let written := origin.written
    let item := if isThis origin.resolved then (mkIdentFrom origin.resolved `this).raw
      else origin.resolved
    if item.isOfKind ``citedEquationAbove then
      let some decl ← equationAbove?
        | throwErrorAt written "the text cites the equation above, but no equation precedes it"
      result ← addReference result written (mkIdent decl.userName) (mkFVar decl.fvarId)
        .equationAbove true
      continue
    if item.isOfKind ``inductionHypotheses then
      for decl in ← Cases.inductionHypotheses do
        result ← addReference result written (mkIdent decl.userName) (mkFVar decl.fvarId)
          .inductionHypothesis true
      continue
    let grammarKind? := grammarCitationKind? written origin.resolved
    let some resolved ← (if native then pure (some item) else resolvedReason? item)
      | throwErrorAt written "the cited reason has no definition in this context"
    for resolved in ← Numbering.resolveCitations #[resolved] do
      -- A schematic theorem name such as `add_comm` has an exact denotation even when no
      -- type or class instance has been selected. Resolving that name must not try to
      -- apply its implicit arguments merely to learn which theorem the reader cited.
      if let some name := bareName? resolved then
        if let some expr ← Term.resolveId? name then
          let kind := grammarKind?.getD (if name.getId == `this then .this else .label)
          result ← addReference result written resolved expr kind (← hasNamedReference written expr goal?)
          continue
      let savedInfo ← getInfoState
      let (expr, kind) ← try
        if grammarKind?.isNone then
          modifyInfoState fun _ => { enabled := true }
        let expr ← Term.withoutErrToSorry do
          let expr ← Term.elabTerm resolved none
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars expr
        let kind ← match grammarKind? with
          | some kind => pure kind
          | none =>
            let info ← getInfoState
            let ctx ← CommandContextInfo.save
            let trees := info.trees.map fun tree =>
              .context (.commandCtx ctx) (tree.substitute info.assignment)
            let head := (citationValue expr).getAppFn.consumeMData
            pure ((trees.toList.findSome? (resolvedKindInTree none head)).getD .label)
        pure (expr, kind)
      finally
        setInfoState savedInfo
      result ← addReference result written resolved expr kind (← hasNamedReference written expr goal?)
  return { result with parsed := { result.parsed with
    thisOnly := !result.references.isEmpty && !result.parsed.explicit } }

/-- Re-read reasons in the exact environment, metavariables and locals of the native
assertion. Proof-local state, including induction ownership, belongs to that environment. -/
def resolveIn (ctx : ContextInfo) (lctx : LocalContext) (parsed : Parsed)
    (localInstances : LocalInstances := #[]) (native : Bool := false)
    (origins : Array CitationOrigin := #[]) (goal? : Option Expr := none) : IO Resolved :=
  ctx.runMetaM lctx <| withLCtx lctx localInstances <| (resolve parsed native origins goal?).run'

end Arta.ProseReason
