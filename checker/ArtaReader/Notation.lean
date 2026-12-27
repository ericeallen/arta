import Lean.Elab.Extra
import ArtaReader.Budget
import ArtaReader.Binders
import ArtaReader.ApplicationRegistry

/-!
# Formula reading and notation

`ArtaReader/Sentence.lean` imports this module so the elaborator, validator, and certificate reader
share one interpretation of named types in set and membership positions. It also declares two term notations
that every reader of ArtaReader text has.

**`⋅` (U+22C5) is multiplication**: in the source and on the page, never an asterisk. It is declared at `*`'s
precedence and elaborated as `*` is, through `binop%`, so it inserts coercions as `*` does. Its
unexpander is newer than core's, so `HMul.hMul a b` prints as `a ⋅ b` in goals and messages
wherever ArtaReader is imported. Lean's `·` (U+00B7) is not usable: as an infix it would break tactic
bullets. ArtaReader text refuses `*` as multiplication and `·` everywhere (`ArtaReader/Spelling.lean`).
In VS Code, ArtaReader's extension types `⋅` for `\*`.

**Application may be written `U(ℓ)` or `W(1, 2)`**.
Juxtaposition is application and parentheses only group, so `U ℓ` and `U(ℓ)` are the same term,
as are `W 1 2` and `W(1, 2)`. Lean refuses an argument written with no space before it; this form
reads a name or parenthesized expression followed directly by a parenthesized list of arguments.
Ordinary application goes first. If it fails, a book-adopted application convention may read
the head and its single argument by their types; if two adopted conventions read it, it is
refused. Ordinary application that must coerce its argument gives way to a convention that reads
the application, which keeps that convention's domain check. Every failed alternative restores
elaboration state, including metavariable assignments and information trees.
`U (ℓ)` is Lean's own application of `U` to `(ℓ)`. The source keeps what was written, and so does
the page.
-/

namespace Arta

open Lean Elab Term Meta

/-- `ensureHasType`, for a reading that another one stands in for where it fails. Lean says of a coercion whose search
stopped only that the types differ, so the coercion is asked for first, and the error of the search is thrown. -/
private def coercedTo (expected? : Option Expr) (e : Expr) : TermElabM Expr := do
  if let some expected := expected? then
    unless ← isDefEq (← inferType e) expected do discard <| withoutModifyingState <| coerce? e expected
  ensureHasType expected? e

/-- When a named type or sort-coercible value is required as a set of its carrier's
elements, use its whole carrier. A set keeps its ordinary ambient meaning unless
the expected element type specifically requires its subtype. Lean's
ordinary identifier elaboration goes first: existing coercions and overload resolution retain
their exact terms. The failed attempt's state is restored before trying the one set mismatch. -/
@[term_elab ident] def elabTypeAsSet : TermElab := fun stx expected? => do
  let some expected := expected? | return ← Lean.Elab.Term.elabIdent stx expected?
  let .app (.const `Set _) carrier := (← instantiateMVars expected).consumeMData
    | return ← Lean.Elab.Term.elabIdent stx expected?
  let ordinary ← Lean.Elab.Term.elabIdent stx (some expected)
  let ordinaryType ← inferType ordinary
  if ← isDefEq ordinaryType expected then return ordinary
  let saved ← saveState
  if let some coerced ← Unanswered.trial? (withSynthesize <| coercedTo expected ordinary) then
    return coerced
  saved.restore (restoreInfo := true)
  try
    let named ← Lean.Elab.Term.elabIdent stx none
    let namedCarrier ← match ← Binders.typeCarrier? named with
      | some namedCarrier => pure namedCarrier
      | none => do
        -- A collection keeps its ambient reading until another operand fixes
        -- the required element type. Do not invent a whole-carrier reading
        -- while testing overloads or whether a phrase is already defined.
        if (← whnfR (← instantiateMVars carrier)).hasExprMVar then throwUnsupportedSyntax
        let some namedCarrier ← coerceToSort? named | throwUnsupportedSyntax
        pure namedCarrier
    unless ← isDefEq carrier namedCarrier do throwUnsupportedSyntax
    return ← mkAppOptM `Set.univ #[some namedCarrier]
  catch _ =>
    saved.restore (restoreInfo := true)
    throwUnsupportedSyntax

/-- Membership notation expands to `Membership.mem V x` before term elaborators run. Its
collection argument has a type-class metavariable, not an expected `Set` type. After the
ordinary application fails, supply that expected set type for a named carrier. This also
covers `Let x ∈ V` and its independent validation without a binder-specific rule. -/
@[term_elab app] def elabMembershipOfType : TermElab := fun stx expected? => do
  if stx[0].getId.eraseMacroScopes != ``Membership.mem || stx[1].getNumArgs != 2 ||
      stx[1][0].getKind != `ident then
    return ← Lean.Elab.Term.elabApp stx expected?
  let saved ← saveState
  if let some ordinary ← Unanswered.trial? (withSynthesize <| Lean.Elab.Term.elabApp stx expected?) then
    return ordinary
  saved.restore (restoreInfo := true)
  let converted? ← try
      let named ← Lean.Elab.Term.elabIdent stx[1][0] none
      unless (← Binders.typeCarrier? named).isSome do throwUnsupportedSyntax
      let element : TSyntax `term := ⟨stx[1][1]⟩
      let carrier : TSyntax `term := ⟨stx[1][0]⟩
      let rewritten ← `($(mkCIdent ``Membership.mem)
        ($(mkCIdent `Set.univ) : $(mkCIdent `Set) $carrier) $element)
      some <$> withMacroExpansion stx rewritten (elabTerm rewritten expected?)
    catch _ => pure none
  if let some converted := converted? then return converted
  saved.restore (restoreInfo := true)
  Lean.Elab.Term.elabApp stx expected?

/-- Recognize only a written name, without re-elaborating a relation's other operand.
In particular a proposition name cannot be a set carrier. This keeps nested proposition
equalities on Lean's linear elaboration path. -/
private partial def relationName? (stx : Syntax) : Option Syntax := do
  if stx.isIdent then return stx
  match stx with
  | `(($h:hygieneInfo $e)) =>
    if hasCDot e h.getHygieneInfo then none else relationName? e
  | _ => none

private def relationCarrier? (stx : Syntax) : TermElabM (Option Expr) := do
  let some stx := relationName? stx | return none
  let saved ← saveState
  try
    withoutErrToSorry do
      let named ← if let some (e, projections) ← resolveLocalName stx.getId then
          if projections.isEmpty then pure e else return none
        else elabIdent stx none
      let type ← whnf (← inferType named)
      if type == mkSort .zero || type.hasExprMVar then return none
      Binders.typeCarrier? named
  catch error =>
    saved.restore (restoreInfo := true)
    Unanswered.rethrow error
    return none

/-- A speculative reading succeeds only without logged errors as well as exceptions.
Instance synthesis can record an error and still return an expression. One that says why there is
no answer is thrown on, logged or not (`Unanswered.thrown`). -/
private def relationAttempt? {α : Type} (action : TermElabM α) : TermElabM (Option α) := do
  let saved ← saveState
  Core.resetMessageLog
  try
    let result ← Unanswered.thrown action
    if ← MonadLog.hasErrors then saved.restore (restoreInfo := true); return none
    Core.setMessageLog (saved.meta.core.messages ++ (← Core.getMessageLog))
    return some result
  catch error =>
    saved.restore (restoreInfo := true)
    Unanswered.rethrow error
    return none

/-- A collection names its whole carrier only when the other operand already
has exactly that carrier as its set element type. Ambient set comparisons stay ordinary. -/
private def relationCollectionCarrier? (name other : Syntax) : TermElabM (Option Expr) :=
  relationAttempt? do
    let some name := relationName? name | throwUnsupportedSyntax
    let named ← elabIdent name none
    let type ← whnf (← inferType named)
    if type.isSort || type.hasExprMVar then throwUnsupportedSyntax
    let some carrier ← coerceToSort? named | throwUnsupportedSyntax
    let value ← withSynthesize <| elabTerm other none
    let .app (.const `Set _) element := (← instantiateMVars (← inferType value)).consumeMData
      | throwUnsupportedSyntax
    if element.hasExprMVar then throwUnsupportedSyntax
    unless ← isDefEq element carrier do throwUnsupportedSyntax
    return carrier

private def relationSort? (named : Expr) : TermElabM (Option Expr) := do
  if let some carrier ← Binders.typeCarrier? named then return some carrier
  coerceToSort? named

/-- An actual set is not read as its subtype in order to equal a type, even when no whole-set
reading elaborates. `↥S = V` remains available by writing the subtype. -/
private def refuseSetAsType (stx : Syntax) (relation : Name) (other : Syntax)
    (ordinary : TermElabM Expr) : TermElabM Unit := do
  unless relation == ``Eq || relation == ``Ne do return
  let otherIsSet ← relationAttempt? do
    let value ← withSynthesize <| elabTerm other none
    return (← whnfR (← instantiateMVars (← inferType value))).consumeMData.isAppOfArity `Set 1
  unless otherIsSet == some true do return
  let reading? ← relationAttempt? (do instantiateMVars (← withSynthesize ordinary))
  let some reading := reading? | return
  let args := reading.getAppArgs
  if args.size == 3 && args[0]!.isSort then
    throwErrorAt stx "a set is related to a type here only as a type itself: its elements are not \
      the named carrier's. Write the set's elements in the carrier, or `↥S` if the subtype is meant"

/-- Read a named carrier on either side of a relation against a set of its elements.
Actual sets keep their set meaning, rather than becoming subtypes just because the other
operand names a type. Two named carriers retain ordinary type/value comparison. Other
competing elaborations are refused, except the existing left-subtype equality reading. -/
private def elabCarrierSetRelation (stx lhs rhs : Syntax) (relation : Name)
    (expected? : Option Expr) (ordinary : TermElabM Expr)
    (replace : Syntax → Syntax → Syntax)
    (eligible : TermElabM Bool := pure true) : TermElabM Expr := do
  if (relationName? lhs).isNone && (relationName? rhs).isNone then return ← ordinary
  let initial ← saveState
  let leftCarrier? ← relationCarrier? lhs
  initial.restore (restoreInfo := true)
  let rightCarrier? ← relationCarrier? rhs
  let (leftCarrier?, rightCarrier?) ← if leftCarrier?.isNone && rightCarrier?.isNone then do
      initial.restore (restoreInfo := true)
      let left? ← relationCollectionCarrier? lhs rhs
      initial.restore (restoreInfo := true)
      let right? ← relationCollectionCarrier? rhs lhs
      pure (left?, right?)
    else pure (leftCarrier?, rightCarrier?)
  let (name, other, reversed) ← match leftCarrier?, rightCarrier? with
    | some _, none => pure (lhs, rhs, false)
    | none, some _ => pure (rhs, lhs, true)
    | _, _ => initial.restore (restoreInfo := true); return ← ordinary
  initial.restore (restoreInfo := true)
  -- Ordinary relations need no symbol-resolution work. Only a named carrier can
  -- select this reading; check shadowing before elaborating any replacement.
  unless ← eligible do initial.restore (restoreInfo := true); return ← ordinary
  initial.restore (restoreInfo := true)
  let name : Term := ⟨name⟩
  let otherTerm : Term := ⟨other⟩
  let whole ← `(($(mkCIdent `Set.univ) : $(mkCIdent `Set) $name))
  let otherSet ← `(($otherTerm : $(mkCIdent `Set) $name))
  let rewritten := if reversed then replace otherSet whole else replace whole otherSet
  let candidate? ← relationAttempt? do
    let value ← withSynthesize <|
      withMacroExpansion stx rewritten <| elabTerm rewritten expected?
    instantiateMVars value
  let some candidate := candidate? | do
    initial.restore (restoreInfo := true)
    refuseSetAsType stx relation other ordinary
    initial.restore (restoreInfo := true)
    ordinary
  let candidateState ← saveState
  initial.restore (restoreInfo := true)
  -- An existing coercion to a different set is a genuine second reading, even if
  -- the relation elaborator would instead choose a common type through CoeSort.
  let competingCoercion ← relationAttempt? do
    let named ← elabIdent (relationName? name.raw).get! none
    let some carrier ← relationSort? named | throwUnsupportedSyntax
    let setType ← mkAppM `Set #[carrier]
    let coerced ← withSynthesize <| coercedTo setType named
    let univ ← mkAppOptM `Set.univ #[some carrier]
    return !(← isDefEq (← instantiateMVars coerced) univ)
  initial.restore (restoreInfo := true)
  if competingCoercion == some true then
    throwErrorAt stx "ambiguous relation: an existing set coercion and the named carrier's whole set give different readings; write the intended set explicitly"
  -- An ordinary reading that leaves a term undetermined, as a comprehension's element type alone,
  -- cannot finish: Lean would refuse it at the end. It is no second reading.
  let ordinary? ← relationAttempt? do
    let value ← instantiateMVars (← withSynthesize ordinary)
    if value.hasExprMVar then throwUnsupportedSyntax
    return value
  let some ordinaryValue := ordinary? | candidateState.restore (restoreInfo := true); return candidate
  -- Existing coercions that give the same relation need no new reading.
  if ← withNewMCtxDepth <| isDefEq ordinaryValue candidate then return ordinaryValue
  let ordinaryState ← saveState
  -- Whether the other operand, read alone, is a set, and whether its elements are the carrier's.
  let otherSet ← relationAttempt? do
    let value ← withSynthesize <| elabTerm other none
    let type ← instantiateMVars (← inferType value)
    let isSet := (← whnfR type).consumeMData.isAppOfArity `Set 1
    if type.hasExprMVar then return (isSet, false)
    let named ← elabIdent (relationName? name.raw).get! none
    let some carrier ← relationSort? named | return (isSet, false)
    let actual ← withNewMCtxDepth <| isDefEq type (← mkAppM `Set #[carrier])
    return (isSet || actual, actual)
  let (isSet, actualSet) := otherSet.getD (false, false)
  let args := ordinaryValue.getAppArgs
  let typeEquality := (relation == ``Eq || relation == ``Ne) && args.size == 3 &&
    args[0]!.isSort
  if actualSet && typeEquality then candidateState.restore (restoreInfo := true); return candidate
  -- Before this extension, a collection that coerces to a subtype (but is not a Set)
  -- on the left of `= V` retained Lean's equality of types. Keep that reading. A set
  -- whose elements are read alone as another type is not such a collection: with the
  -- whole-set reading elaborating too, the relation is ambiguous.
  if relation == ``Eq && reversed && typeEquality && !isSet then
    ordinaryState.restore (restoreInfo := true)
    return ordinaryValue
  initial.restore (restoreInfo := true)
  throwErrorAt stx "ambiguous relation: both the relation as written and the relation with the named carrier read as its whole set elaborate; write the set or carrier explicitly"

/-- Equality and inequality use Lean's symmetric relation syntax. -/
@[term_elab binrel] def elabSetEquality : TermElab := fun stx expected? => do
  let relation := stx[1].getId.eraseMacroScopes
  if relation != ``Eq && relation != ``Ne then
    return ← Lean.Elab.Term.Op.elabBinRel stx expected?
  elabCarrierSetRelation stx stx[2] stx[3] relation expected?
    (Lean.Elab.Term.Op.elabBinRel stx expected?)
    (fun lhs rhs => (stx.setArg 2 lhs).setArg 3 rhs)
    (do
      if (← resolveLocalName stx[1].getId).isSome then return false
      return (← resolveGlobalConstNoOverload stx[1]) == relation)

/-- Inclusion notation uses an ordinary application, not `binrel%`. -/
@[term_elab app] def elabSetInclusion : TermElab := fun stx expected? => do
  let relation := stx[0].getId.eraseMacroScopes
  if (relation != ``HasSubset.Subset && relation != ``HasSSubset.SSubset &&
      relation != `Subset && relation != `SSubset) || stx[1].getNumArgs != 2 then
    throwUnsupportedSyntax
  if (← resolveLocalName stx[0].getId).isSome then throwUnsupportedSyntax
  let resolved ← resolveGlobalConstNoOverload stx[0]
  unless resolved == ``HasSubset.Subset || resolved == ``HasSSubset.SSubset do
    throwUnsupportedSyntax
  elabCarrierSetRelation stx stx[1][0] stx[1][1] relation expected?
    (Lean.Elab.Term.elabApp stx expected?)
    (fun lhs rhs => stx.setArg 1 ((stx[1].setArg 0 lhs).setArg 1 rhs))

/-- A type-valued application has the same whole-set reading as a named type.
Ordinary applications win; a collection needs a determined expected carrier. -/
@[term_elab app] def elabTypeApplicationAsSet : TermElab := fun stx expected? => do
  let some expected := expected? | throwUnsupportedSyntax
  let .app (.const `Set _) carrier := (← instantiateMVars expected).consumeMData
    | throwUnsupportedSyntax
  -- Probe the carrier reading first. Ordinary applications must not acquire
  -- numeric defaults while their surrounding arguments are still being inferred.
  let initial ← saveState
  let converted? ← relationAttempt? (withSynthesize do
      let value ← Lean.Elab.Term.elabApp stx none
      let valueCarrier ← match ← Binders.typeCarrier? value with
        | some valueCarrier => pure valueCarrier
        | none => do
          if (← whnfR (← instantiateMVars carrier)).hasExprMVar then throwUnsupportedSyntax
          let some valueCarrier ← coerceToSort? value | throwUnsupportedSyntax
          pure valueCarrier
      unless ← isDefEq carrier valueCarrier do throwUnsupportedSyntax
      instantiateMVars (← mkAppOptM `Set.univ #[some valueCarrier]))
  -- Formula checks inspect elaboration information as well as the returned term.
  -- A discarded probe's binder information may name its now-discarded metavariables.
  let some converted := converted? | initial.restore (restoreInfo := true); return ← Lean.Elab.Term.elabApp stx expected?
  let convertedState ← saveState
  initial.restore (restoreInfo := true)
  if let some ordinary ← relationAttempt? (withSynthesize do
      instantiateMVars (← coercedTo expected (← Lean.Elab.Term.elabApp stx expected?))) then
    return ordinary
  convertedState.restore (restoreInfo := true)
  return converted

/- Mathlib's optional inclusion parser uses an elaborator that calls `elabApp` directly.
A macro routes that syntax through the same set-reading decision, then delegates ordinary
operands to the registered elaborator. Registering the node kinds imports no Mathlib syntax,
instances, or tactics, and works in either import order. -/
run_cmd do
  let kinds := [`Mathlib.Meta.SetNotationForOrder.subsetStx',
    `Mathlib.Meta.SetNotationForOrder.ssubsetStx', `Arta.setRelationReading]
  modifyEnv fun env => kinds.foldl Parser.addSyntaxNodeKind env

private def wrapSetRelation (stx : Syntax) : MacroM Syntax :=
  pure (mkNode `Arta.setRelationReading #[stx])

@[macro Mathlib.Meta.SetNotationForOrder.subsetStx']
def wrapSetSubset : Macro := wrapSetRelation

@[macro Mathlib.Meta.SetNotationForOrder.ssubsetStx']
def wrapSetStrictSubset : Macro := wrapSetRelation

/-- Delegate in Lean's registered order, backtracking only when a reader declines this
syntax. Ordinary errors and postponement retain Lean's enclosing elaborator handling. -/
private def elabOriginalSetRelation (original : Syntax) (expected? : Option Expr) :
    TermElabM Expr := do
  let saved ← saveState
  let rec read : List (KeyedDeclsAttribute.AttributeEntry TermElab) → TermElabM Expr
    | [] => throwErrorAt original "no registered elaborator supports inclusion notation"
    | reader :: rest => do
      try
        withRef original <| withTermInfoContext' reader.declName original (reader.value original expected?)
          (expectedType? := expected?)
      catch ex =>
        match ex with
        | .internal id _ =>
          if id == unsupportedSyntaxExceptionId then
            saved.restore (restoreInfo := true)
            read rest
          else throw ex
        | _ => throw ex
  read (termElabAttribute.getEntries (← getEnv) original.getKind)

@[term_elab Arta.setRelationReading]
def elabOptionalSetRelation : TermElab := fun stx expected? => do
  let original := stx[0]
  let relation := if original.getKind == `Mathlib.Meta.SetNotationForOrder.subsetStx'
    then ``HasSubset.Subset else ``HasSSubset.SSubset
  elabCarrierSetRelation original original[0] original[2] relation expected?
    (elabOriginalSetRelation original expected?)
    (fun lhs rhs => (original.setArg 0 lhs).setArg 2 rhs)

/-- Multiplication, written `⋅` (U+22C5; `\*` with ArtaReader's VS Code extension): `a ⋅ b` is
`a * b`, at the same precedence, and elaborated the same way. -/
infixl:70 " ⋅ " => HMul.hMul

macro_rules | `($x ⋅ $y) => `(binop% HMul.hMul $x $y)

/-- Application with its arguments in parentheses, written with no space before them: `U(ℓ)` is
`U ℓ`, and `W(1, 2)` is `W 1 2`. -/
syntax:max (name := parenthesizedApplication) ident noWs "(" term,+ ")" : term

/-- An expression can occupy the function position, as in `(p ⋅ q)(T)`. -/
syntax:max (name := parenthesizedExpressionApplication) "(" term ")" noWs "(" term,+ ")" : term

private def elaborateApplicationAttempt (source : Syntax)
    (elaborate : TermElabM Expr) : TermElabM Expr := do
  let previousMessages ← Core.getMessageLog
  Core.resetMessageLog
  -- The surrounding formula may still determine an ordinary application's scalar type.
  -- Resolve ready obligations without defaulting a polymorphic numeral to Nat here.
  let value ← Unanswered.thrown <| withSynthesizeLight elaborate
  let messages ← Core.getMessageLog
  if messages.hasErrors then
    if let some error := messages.toList.find? (·.severity == .error) then
      throwErrorAt source "{error.data}"
    throwErrorAt source "application elaboration reported an error"
  Core.setMessageLog (previousMessages ++ messages)
  return value

/-- If the head's carrier does not determine an implicit parameter, the operand may do so.
Keep this a fallback: constructor arguments can instead need the head's expected type. -/
private def elaborateApplicationFromArgument (operation : Name) (head argument : Term)
    (expected? : Option Expr) : TermElabM Expr := do
  let fn ← mkConstWithFreshMVarLevels operation
  let (parameters, binderInfos, _) ← forallMetaTelescope (← inferType fn)
  let explicit := (parameters.zip binderInfos).filterMap fun (parameter, info) =>
    if info.isExplicit then some parameter else none
  let #[headParameter, argumentParameter] := explicit
    | throwError "an application convention needs exactly two explicit arguments"
  for (parameter, term) in [(argumentParameter, argument), (headParameter, head)] do
    let type ← inferType parameter
    let value ← elabTerm term type
    unless ← isDefEq parameter (← withRef term <| coercedTo type value) do
      throwErrorAt term "could not determine the application argument"
  let applied := mkAppN fn parameters
  synthesizeAppInstMVars ((parameters.zip binderInfos).filterMap fun (parameter, info) =>
    if info.isInstImplicit then some parameter.mvarId! else none) applied
  ensureHasType expected? applied

/-- Finish what an elaborator postponed in the reading so far, as Lean finishes a term, defaulting a
numeral where it must (`match 0 with …` has to know its discriminant's type). Only a postponed
elaborator triggers this: a pending numeral alone stays open, so `p(0)` keeps a type open to the
head's domain. -/
private def finishPostponed : TermElabM Unit := do
  synthesizeSyntheticMVars (postpone := .yes)
  let postponed ← (← get).pendingMVars.anyM fun pending => do
    return (← getSyntheticMVarDecl? pending).any (·.kind matches .postponed ..)
  if postponed then synthesizeSyntheticMVars (postpone := .partial)

/-- Whether `term` is `↑x`, perhaps in parentheses. -/
private partial def isExplicitCoercion (term : Syntax) : Bool :=
  term.isOfKind ``coeNotation ||
    (term.isOfKind ``Lean.Parser.Term.paren && isExplicitCoercion term[1])

/-- Whether ordinary application of `head` must coerce `argument`: read alone, the argument has a
type that is not the head's domain, and a coercion takes that type to the domain. The argument's
postponed reading is finished first (`finishPostponed`): a postponed `match` has an open type,
which any domain would unify with, and it would then be read at the domain with the coercion inside
its branches. A head or argument that does not read alone, such as `⟨x⟩`, whose reading reports an
error, or whose type is still open to the domain, shows no coercion. Nor does a reading at the
domain that uses none, such as a named type read as its whole carrier. An explicit coercion `↑x`
has no type of its own either: finished with its type open, it would read as `x` itself, but the
text asks for ordinary application through the coercion. The state on return is the one on entry. -/
private def argumentNeedsCoercion (head argument : Term) : TermElabM Bool := do
  if isExplicitCoercion argument then return false
  let saved ← saveState
  try
    let needed? ← Unanswered.trial? <| withSynthesizeLight do
      let fn ← elabTerm head none
      let type ← whnf (← inferType fn)
      let type ← if type.isForall then pure type else
        match ← coerceToFunction? fn with
        | some coerced => whnf (← inferType coerced)
        | none => return false
      let .forallE _ domain _ .default := type | return false
      let before := (← Core.getMessageLog).toList.length
      let value ← elabTerm argument none
      finishPostponed
      if ((← Core.getMessageLog).toList.drop before).any (·.severity == .error) then return false
      let argumentType ← instantiateMVars (← inferType value)
      if ← isDefEq argumentType domain then return false
      withLocalDeclD `argument argumentType fun read =>
        return !(← coerce? read domain) matches .none
    return needed?.getD false
  finally
    saved.restore (restoreInfo := true)

/-- Read `f(x)` once: ordinary application, when the argument is already in the head's domain;
otherwise exactly one adopted convention; otherwise ordinary application through a coercion. Two
adopted conventions that both elaborate are refused, whatever their adoption order. -/
private def readParenthesizedApplication (source : Syntax) (head : Term) (argument : Term)
    (ordinary : Term) (alternatives : Array Name) (expected? : Option Expr) : TermElabM Expr := do
  let saved ← saveState
  let elaborate (application : Term) : TermElabM Expr := withMacroExpansion source application do
    let value ← elabTerm application expected?
    withRef application <| coercedTo expected? value
  let ordinaryReading ← try
      let value ← elaborateApplicationAttempt source (elaborate ordinary)
      pure (Except.ok (value, ← saveState))
    catch ordinaryError =>
      saved.restore (restoreInfo := true)
      Unanswered.rethrow ordinaryError
      pure (Except.error ordinaryError)
  saved.restore (restoreInfo := true)
  if let .ok (value, reached) := ordinaryReading then
    unless ← argumentNeedsCoercion head argument do
      reached.restore (restoreInfo := true)
      return value
  let mut readings : Array (Name × Expr × Term.SavedState) := #[]
  -- A convention reads the argument at its operation's own parameter type, so nothing in it waits
  -- for the surrounding formula. A postponed part that cannot be read there fails this reading
  -- here, rather than the formula after the reading was chosen.
  let complete (attempt : TermElabM Expr) : TermElabM Expr := do
    let value ← attempt
    finishPostponed
    return value
  for operation in alternatives do
    let applied ← `($(mkCIdent operation) $head $argument)
    let attempts : List (TermElabM Expr) := [
      complete (elaborate applied),
      complete <| elaborateApplicationFromArgument operation head argument expected?]
    for attempt in attempts do
      try
        let value ← elaborateApplicationAttempt source attempt
        readings := readings.push (operation, value, ← saveState)
        saved.restore (restoreInfo := true)
        break
      catch error =>
        saved.restore (restoreInfo := true)
        Unanswered.rethrow error
  match readings, ordinaryReading with
  | #[], .error ordinaryError => throw ordinaryError
  | #[], .ok (value, reached) =>
    reached.restore (restoreInfo := true)
    return value
  | #[(_, value, reached)], _ =>
    reached.restore (restoreInfo := true)
    return value
  | _, _ =>
    throwErrorAt source "ambiguous application: the adopted conventions \
      {readings.map (·.1)} all read this application; write the operation explicitly"

private def elaborateParenthesizedApplication (source : Syntax) (head : Term)
    (arguments : Array Term) (expected? : Option Expr) : TermElabM Expr := do
  let ordinary ← `($head $arguments*)
  let alternatives := Application.active.getState (← getEnv)
  if alternatives.isEmpty || arguments.size != 1 then
    return ← withMacroExpansion source ordinary <| elabTerm ordinary expected?
  readParenthesizedApplication source head arguments[0]! ordinary alternatives expected?

@[term_elab parenthesizedApplication] def elabParenthesizedApplication : TermElab :=
  fun stx expected? =>
    elaborateParenthesizedApplication stx ⟨stx[0]⟩ (stx[2].getSepArgs.map (⟨·⟩)) expected?

@[term_elab parenthesizedExpressionApplication] def elabParenthesizedExpressionApplication :
    TermElab := fun stx expected? =>
  elaborateParenthesizedApplication stx ⟨stx[1]⟩ (stx[4].getSepArgs.map (⟨·⟩)) expected?

end Arta
