import ArtaReader.Theorems
import ArtaReader.LabelledLists
import ArtaReader.WordFormulas
import ArtaReader.Prerequisites

/-!
# Theories: cited results, their discharge, and conjectures

A book defines its own notions and may rest on results it does not prove. This module declares the heading of a cited result and the
adaptor line that discharges one; `ArtaReader.Cited` records them, and `ArtaReader.Prerequisites`
decides what a proof may use.

**A cited result** is a heading marked `(cited: Source, Item)`, on the heading's line or the
line after it, with no proof:

    Theorem 3.8 low_influence_bound (cited: KhotNaor2009, Theorem 3.8)
      Let n ∈ ℕ.
      Then …

It declares
- the class `Cited.KhotNaor2009.theorem_3_8 : Prop` whose one field, `holds`, states the result
  (`ArtaReader.Cited` for the key), or, where another book has already declared it, checks that the
  statement is the one that class states;
- the theorem `low_influence_bound`, whose first parameter is an instance of the class, under the
  heading's number and modifiers;
- a section variable, an instance of the class, registered as a conditional binder in
  include-then-prune mode (`ArtaReader.Theorems`): every later theorem of the section is elaborated
  with it and keeps it exactly where its statement or proof uses it, so a theorem that cites the
  result, directly or through another theorem, says so in its statement, and callers never
  notice, since the parameter is instance-implicit. Its unique id is recorded in
  `Cited.citedVariables`, so the statement checker distinguishes it from a handwritten variable.

A cited statement whose conclusion is the word layer `there exist(s) x : τ such that q`
introduces notions (resolution 15): its class has the data field `x`, beside `holds : q`; the
field's name is opened in the section, so the text writes `x` for it. Such a citation has no
`Let` or `Suppose` sentences.

**An adaptor line** discharges a cited result:

    Theorem 3.8 of KhotNaor2009 is proved by thm_5_1.
    Theorem 3.8 of KhotNaor2009 is proved by Theorem 5.1.

It declares an instance of the class from the theorem, which must state exactly what the class
states, up to reducible unfolding, as the instance's elaboration checks. A theorem that rests on
other cited results gives an instance that takes them as parameters: a partial discharge, which
proves the result where they are proved. A theorem that rests on the result itself proves
nothing of it and is refused. For a notion, the theorem states its existence and the instance
chooses the witness.

**A conjecture** is a `Prop` definition (`ArtaReader.Theorems`); this module records it as one, so
that `arta-lean check` reports the theorems that suppose it (`Suppose RH.`).
-/

namespace Arta.Theories

open Lean Elab Command Parser Arta.Theorems

/-! ## The cited heading -/

/-- A source's item number may be an integer or a book number, with an attached part. -/
def sourceNumber := leading_parser
  (numLit <|> scientificLit) >> optional Numbering.attachedPart

/-- A citation: `(cited: Source, Item)`, the source's key and the item, a word and a number,
optionally with an attached part, as `(cited: Axler2024, Theorem 8.17(b))`. Its opening is atomic, so
that a statement that begins with a bracket, `(1.5 : ℝ) = x`, keeps its own errors. -/
syntax citation := atomic("(" &"cited") ":" ident ", " ident sourceNumber ")"

/-- A cited result's statement, after its citation: `(cited: Source, Item)`, then the statement,
with no proof. The heading's `Proof`, if it has one, is refused. -/
syntax (name := citedStatement) citation ppLine Arta.Theorems.statement : arta_heading_body

/-- The `(citation, statement)` children of a `citedStatement` body. -/
def citedStatementParts? (stx : Syntax) : Option (Syntax × Syntax) :=
  if stx.isOfKind ``citedStatement && stx.getNumArgs ≥ 2 then
    some (stx[0], stx[1])
  else none

/-- The text of a number literal, `3.8` or `418`. -/
def numberText (stx : Syntax) : Option String :=
  if stx.getKind == ``sourceNumber then do
    let number ← stx[0].isLit? scientificLitKind <|> stx[0].isLit? numLitKind
    return match stx[1].getOptional? with
      | some part => s!"{number}({part[1].getId.eraseMacroScopes})"
      | none => number
  else Numbering.numberText? stx <|> stx.isLit? numLitKind

/-- The source and item of a `citation` node. -/
def citationParts (stx : Syntax) : Option (Name × String) := do
  let number ← numberText stx[6]
  return (stx[3].getId, s!"{stx[5].getId.eraseMacroScopes} {number}")

/-- The parameters' names of the class `cls`, in order: the section variables its statement
mentions. -/
def classParameters (cls : Name) : CommandElabM (Array Name) := do
  let info ← getConstInfo cls
  liftTermElabM <| Meta.forallTelescope info.type fun xs _ =>
    xs.mapM fun x => return (← x.fvarId!.getUserName)

/-- Reapply section parameters explicitly, synthesizing class arguments in the live scope.
Anonymous instance binders have no source identifier a generated command can name. -/
def classArguments (cls : Name) : CommandElabM (Array Term) := do
  let info ← getConstInfo cls
  liftTermElabM <| Meta.forallTelescope info.type fun xs _ =>
    xs.mapM fun x => do
      let decl ← x.fvarId!.getDecl
      if decl.binderInfo.isInstImplicit then `(inferInstance)
      else pure ⟨Lean.mkIdent decl.userName⟩

/-- The fields of a cited notion's class, from the bindings of its `there exists` formula
(`WordFormulas.thereExists`): each a name with its type. -/
def notionFields (layer : Syntax) : CommandElabM (Array (Ident × Term)) := do
  let mut fields := #[]
  for g in Binders.groupsOf layer[2] do
    let some τ := g.type?
      | throwErrorAt g.ref "a cited notion is introduced with its type, as `there exists \
          μ : ℕ → ℤ such that …`"
    for name in g.names do
      fields := fields.push (name, τ)
  return fields

/-- `arta_cited% p`: the proposition `p`, with each universe it leaves open made a universe
parameter of the declaration, as `Type*` makes one for a type. A cited heading may bind a type by a
phrase, `Let K be ℝ or ℂ.`, which fixes no universe, and its class states the result at every
universe (`declareClass`), as it does for `Let K : Type*.`. -/
syntax (name := artaCitedTerm) "arta_cited% " term : term

@[term_elab artaCitedTerm] def elabArtaCitedTerm : Term.TermElab := fun stx _ => do
  let statement ← Term.elabType stx[1]
  Term.synthesizeSyntheticMVarsNoPostponing
  Term.levelMVarToParam (← instantiateMVars statement)

/-- Declare the class `cls` stating `prop`, or with the notions `fields` and `holds : prop`. -/
def declareClass (cls : Name) (prop : Term) (fields : Array (Ident × Term)) (data : Bool) :
    CommandElabM Unit := do
  let id := Lean.mkIdent (`_root_ ++ cls)
  let holds := Lean.mkIdent `holds
  if data then
    let names := fields.map (·.1)
    let types := fields.map (·.2)
    elabCommand (← `(command| class $id:ident where
      $[$names:ident : $types]*
      $holds:ident : $prop))
  else
    elabCommand (← `(command| class $id:ident : Prop where $holds:ident : arta_cited% $prop))

/-- Check that the existing cited class `cls` states `prop`, as a second book that cites the same
item must state what the first states. Only a closed proposition is shared. -/
def checkSameStatement (ref : Syntax) (cls : Name) (citation : Cited.Citation) (prop : Term) :
    CommandElabM Unit := do
  let env ← getEnv
  let some existing := Cited.citation? env cls
    | throwErrorAt ref "`{cls}` is declared, and is not a cited result"
  if existing.data || citation.data then
    throwErrorAt ref "{citation.text} is a cited notion, declared once, by `{cls}`: import the \
      book that declares it"
  unless (← classParameters cls).isEmpty do
    throwErrorAt ref "`{cls}` states a result about the variables of the book that cites it, so \
      no other statement can share it; give this citation another item"
  runTermElabM fun _ => do
    let stated ← Term.elabType prop
    Term.synthesizeSyntheticMVarsNoPostponing
    let stated ← instantiateMVars stated
    -- A class whose statement quantifies over a type is universe-polymorphic.
    let field ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels (cls ++ `holds))
    Meta.forallBoundedTelescope field (some 1) fun _ expected => do
      unless ← Meta.withReducible (Meta.isDefEq stated expected) do
        throwErrorAt ref m!"{citation.text} is cited elsewhere, as `{cls}`, with another \
          statement:{indentExpr expected}\nnot{indentExpr stated}\nA citation of the same item \
          states what the first states"

/-- The section variables in include-then-prune mode, as identifiers. -/
def prunableIdents : CommandElabM (Array (TSyntax [`ident, ``Lean.Parser.Term.instBinder])) :=
  return (prunableBinders (← getEnv)).map fun n => ⟨(Lean.mkIdent n).raw⟩

/-- `cmd` with every include-then-prune section variable omitted. -/
def omittingCited (cmd : Syntax) : CommandElabM Syntax := do
  let ids ← prunableIdents
  if ids.isEmpty then return cmd
  return (← `(command| omit $ids* in $(⟨cmd⟩))).raw

/-- Elaborate a cited heading, whose statement is `body` and whose citation is `source`, `item`
(written at `ref`). -/
def elabCited (h : Heading) (source : Name) (item : String) (ref body : Syntax) :
    CommandElabM Unit := do
  if h.kind == .conjecture then
    throwErrorAt ref "a conjecture is not cited: a result that rests on it supposes it, as \
      `Suppose RH`"
  unless [HeadingKind.theorem, .lemma, .proposition, .corollary].contains h.kind do
    throwErrorAt h.word m!"a cited result is a Theorem, Lemma, Proposition or Corollary, not \
      {h.kind.word}"
  if let some proof := h.proof? then
    throwErrorAt proof[0][0] "a cited result has no proof: to prove it here, remove its \
      citation, `(cited: …)`"
  if source.isAnonymous then throwErrorAt ref "a citation names its source's key, as \
    `(cited: KhotNaor2009, Theorem 3.8)`"
  refuseThenOpening body
  if let some (ref, _) := Preamble.citedConventions? body[1] then
    throwErrorAt ref "a cited result is not proved here, and the conventions a statement cites are \
      those its proof relies on: state it without `under …`"
  let items ← preambleItems body
  liftTermElabM <| Preamble.refuseNoted items "a cited result, whose statement is not proved here"
  let parameters ← runTermElabM fun _ => Preamble.decide items
  Theorems.recordPreamble body parameters
  let conclusion ← liftMacroM <| Preamble.conclusionTerm body[1]
  refuseProofsInStatement h parameters conclusion
  let formula := Preamble.conclusionBody body[1]
  if formula.getKind == ``LabelledLists.labelledBody then
    LabelledLists.recordLabels h parameters.size formula
  -- A notion: `there exists μ : τ such that p`, its witness not said to be unique.
  let data := formula.getKind == ``WordFormulas.thereExists && formula[1][1].isNone
  let cls := Cited.classOf source item
  let citation : Cited.Citation := { source, item, data }
  -- The class: declared here, or shared with a book that cites the same item.
  let fields ← if data then notionFields formula else pure #[]
  if data && !items.isEmpty then
    throwErrorAt body "a cited notion is introduced without `Let` or `Suppose` sentences: state \
      it as `there exists μ : ℕ → ℤ such that …`"
  let binders ← liftMacroM <| parameters.mapM (·.binder)
  let prop : Term ← if data then pure ⟨formula[3][2]⟩
    else if binders.isEmpty then pure conclusion
    else `(∀ $binders*, $conclusion)
  if (← getEnv).contains cls then
    checkSameStatement ref cls citation prop
  else
    declareClass cls prop fields data
    Cited.record (.cited cls citation)
  -- The theorem citing it, which takes the class as an instance parameter.
  let arguments ← classArguments cls
  let clsId := Lean.mkIdent (`_root_ ++ cls)
  let holdsId := Lean.mkIdent (`_root_ ++ cls ++ `holds)
  let declId : TSyntax ``Lean.Parser.Command.declId := ⟨h.declId⟩
  let theorem_ ← `(command| theorem $declId:declId [inst : @$clsId $arguments*] :
      type_of% (@$holdsId $arguments* inst) := @$holdsId $arguments* inst)
  elabCommand (← omittingCited (h.declare theorem_.raw[1]))
  -- Every later theorem of the section may cite it, and keeps it where it does.
  -- Leave its universes open here: the heading's citationUniverses node determines them from
  -- the proof's use, after fixing the written statement's universes, before Lean finalizes
  -- the header. A closed citation can thus be used at a phrase-bound standing type.
  let variable_ := Lean.mkIdent (← withFreshMacroScope (MonadQuotation.addMacroScope `cited))
  elabCommand (← `(command| variable [$variable_ : @$clsId $arguments*]))
  let some uid := (← getScope).varUIds.back?
    | throwError "the cited heading did not introduce its premise"
  modifyEnv (Cited.citedVariables.addLocalEntry · uid)
  addConditionalBinder { binder := variable_.getId, mode := .includeThenPruneIfUnused }
  if data then
    let names := fields.map (·.1)
    elabCommand (← `(command| open $(Lean.mkIdent (`_root_ ++ cls)):ident ($names*)))

@[heading_elab citedStatement] def elabCitedStatement : HeadingElab := fun h => do
  let some (source, item) := citationParts h.body[0]
    | throwErrorAt h.body[0] "expected a citation, `(cited: Source, Item)`"
  let (citStx, stmtStx) := (citedStatementParts? h.body).getD (h.body[0], h.body[1])
  elabCited h source item citStx stmtStx

/-- A statement's heading, as `ArtaReader.Theorems` elaborates it, recording a conjecture as one. A
citation is never a title (`Theorems.titleTextFn`), so a cited heading without a title is a
`citedStatement`. -/
@[heading_elab Arta.Theorems.statement] def elabStatement : HeadingElab := fun h => do
  elabStatementHeading h
  if h.kind == .conjecture then
    if let some name ← DeclarationNames.declarationName? h.name then
      Cited.record (.conjecture name)

/-! ## The adaptor line -/

/-- How an adaptor line names the theorem that proves a cited result: by its Lean name, or by its
kind and number, as `Theorem 5.1`. -/
def provingReference : Parser :=
  atomic (group (resultWord >> Numbering.bookNumber)) <|> ident

/-- `Theorem 3.8 of KhotNaor2009 is proved by thm_5_1`: the theorem `thm_5_1`, or the result the
book numbers, `Theorem 5.1`, proves the cited result `Theorem 3.8` of the source `KhotNaor2009`,
and an instance of its class is declared from it (`ArtaReader.Theories`). -/
@[command_parser] def adaptorLine := leading_parser
  Preamble.guardedBookBoundary
    (resultWord >> sourceNumber >> nonReservedSymbol "of" >> ident >>
      nonReservedSymbol "is" >> nonReservedSymbol "proved")
    (resultWord >> sourceNumber >> nonReservedSymbol "of" >> ident >>
      nonReservedSymbol "is" >> nonReservedSymbol "proved" >> " by " >> provingReference)

/-- The theorem an adaptor line's reference names. -/
def provingTheorem (ref : Syntax) : CommandElabM Name := do
  if ref.isIdent then return ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo ref
  let some number := Numbering.numberText? ref[1] | throwErrorAt ref "expected a reference"
  match ← liftCoreM (Numbering.resolve? number) with
  | some name => return name
  | none => throwErrorAt ref m!"no result of this book is numbered {number}"

/-- The value of an instance of a notion's class with `n` fields from `proof`, a proof of the
existence of its fields: each witness chosen in turn, then the property. -/
def chosen (proof : Term) (n : Nat) : MacroM (Array Term) := do
  let mut spec := proof
  let mut out := #[]
  for _ in [0:n] do
    out := out.push (← `(Classical.choose $spec))
    spec ← `(Classical.choose_spec $spec)
  return out.push spec

/-- `k` on `type` without its leading instance parameters of cited classes, each a local
hypothesis. -/
partial def withoutCitedBinders {α : Type} (type : Expr) (k : Expr → MetaM α) : MetaM α := do
  match type with
  | .forallE name domain body info =>
    if info.isInstImplicit &&
        (← Cited.citedClass? domain).isSome then
      Meta.withLocalDecl name info domain fun x => withoutCitedBinders (body.instantiate1 x) k
    else k type
  | _ => k type

/-- Parsed components of an `adaptorLine` command (`Theorem 3.8 of Source is proved by ref`). -/
structure AdaptorLineParts where
  source : Name
  item : String
  provingRef : Syntax
  deriving Inhabited

/-- Extract the source, item label, and proving reference of an `adaptorLine` command. -/
def adaptorLineParts? (stx : Syntax) : Option AdaptorLineParts := do
  guard (stx.isOfKind ``adaptorLine && stx.getNumArgs ≥ 8)
  let word := if stx[0].isIdent then stx[0].getId.eraseMacroScopes.toString else stx[0].getAtomVal
  let number ← numberText stx[1]
  return { source := stx[3].getId, item := s!"{word} {number}", provingRef := stx[7] }

/-- Resolved proving theorem and its declaring module recorded during `elabAdaptorLine` inside
its live command scope (`open ... in`, `namespace`, etc.). -/
structure RecordedAdaptor where
  ref : Syntax
  source : Name
  item : String
  proof : Name
  module : Name
  deriving TypeName

private def recordAdaptor (stx : Syntax) (source : Name) (item : String)
    (proof module : Name) : CommandElabM Unit :=
  pushInfoLeaf <| .ofCustomInfo {
    stx
    value := Dynamic.mk (RecordedAdaptor.mk stx source item proof module)
  }

/-- Collect every `RecordedAdaptor` stored in `trees`. -/
partial def recordedAdaptors (trees : PersistentArray InfoTree) : Array RecordedAdaptor :=
  trees.toArray.foldl (init := #[]) fun acc t => acc ++ go t
where
  go : InfoTree → Array RecordedAdaptor
    | .context _ child => go child
    | .node info children =>
      let here := match info with
        | .ofCustomInfo ci =>
          match ci.value.get? RecordedAdaptor with
          | some r => #[r]
          | none => #[]
        | _ => #[]
      children.toArray.foldl (init := here) fun acc c => acc ++ go c
    | .hole _ => #[]

@[command_elab adaptorLine] def elabAdaptorLine : CommandElab := fun stx => do
  let some parts := adaptorLineParts? stx
    | throwErrorAt stx[1] "expected the item's number"
  let source := parts.source
  let item := parts.item
  let cls := Cited.classOf source item
  let env ← getEnv
  let some citation := Cited.citation? env cls
    | throwErrorAt stx m!"{source}, {item} is not a cited result here: a heading cites it as \
        `(cited: {source}, {item})`"
  unless (← classParameters cls).isEmpty do
    throwErrorAt stx m!"`{cls}` states a result about the variables of the book that cites it, \
      and an adaptor line discharges only a closed result"
  let proof ← provingTheorem parts.provingRef
  let proofMod := (← liftTermElabM Arta.Prerequisites.scope).moduleOf proof
  recordAdaptor stx source item proof proofMod
  -- A theorem that rests on the result itself proves nothing of it.
  if (← liftTermElabM (Cited.standingOfDeclaration proof)).cited.contains cls then
    throwErrorAt stx[7] m!"`{proof}` rests on {citation.text} itself, so it does not prove it"
  -- A proposition is proved by a theorem that states it, up to reducible unfolding, once the
  -- other cited results it rests on are given: a partial discharge.
  unless citation.data do
    liftTermElabM do
      let info ← getConstInfo proof
      let stated := info.instantiateTypeLevelParams
        (← info.levelParams.mapM fun _ => Meta.mkFreshLevelMVar)
      -- A class whose statement quantifies over a type is universe-polymorphic.
      let field ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels (cls ++ `holds))
      withoutCitedBinders stated fun stated =>
      Meta.forallBoundedTelescope field (some 1) fun _ expected => do
        unless ← Meta.withReducible (Meta.isDefEq stated expected) do
          throwErrorAt stx[7] m!"`{proof}` does not state {citation.text}: its statement\
            {indentExpr stated}\nis not the cited result's{indentExpr expected}"
  let proofId := Lean.mkCIdent proof
  let clsId := Lean.mkIdent (`_root_ ++ cls)
  let instId := Lean.mkIdent (Name.mkSimple s!"{cls.toString.replace "." "_"}_by_{proof.getString!}")
  let value ← if citation.data then do
      let fieldCount := (getStructureFields env cls).size - 1
      let parts ← liftMacroM <| chosen proofId fieldCount
      `(⟨$parts,*⟩)
    else `(⟨$proofId⟩)
  let cmd ← if citation.data then
      `(command| noncomputable instance $instId:ident : $clsId := $value)
    else `(command| instance $instId:ident : $clsId := $value)
  elabPruning instId cmd
  if let some name ← DeclarationNames.declarationName? instId then
    Cited.record (.discharged cls name proof)

end Arta.Theories
