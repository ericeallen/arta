import Lean
import ArtaReader.Budget
import ArtaReader.Rules
import ArtaReader.Hygiene

/-!
# The cases of an induction, a case analysis, an inversion, or a disjunction

What a case of a structural induction or a case analysis is, computed from the eliminator's own
type, for the elaborator and the validator alike: the value the case is for, over the rule's binders (`m + 1`
for `Nat.recAux`'s second rule); which binders are induction hypotheses, and for which field;
and which rule a text's `Case` pattern names, with the names it gives the fields. A pattern
names a rule as an application of its name to its fields, `Case app g a`, or as the value the
case is for, `Case 0`, `Case m + 1`, `Case x :: xs`, its new names standing for the fields they
match. An induction hypothesis is named after its field, `ihg` for `g`, as `hx` is after `x`.
An inversion's case may state its rule's premises (`premiseNames`), and a disjunction's case
states its disjunct (`disjunctsOf`).
-/

namespace Arta.Cases

open Lean Meta Elab Term

/-- The two-binder minor of the obtain wrapper used before splitting an indexed expression.
Its value and equation belong to the outer scope, before the actual case binders. -/
def obtainedValueMinor? (e : Expr) : Option Expr := do
  let e := e.consumeMData
  if !e.isAppOfArity ``Exists.casesOn 5 then none else do
    let minor := (e.getArg! 4).consumeMData
    let .lam _ _ body _ := minor | none
    if body.consumeMData.isLambda then some minor else none

/-- A rule of an eliminator, in a case's context. -/
structure Alt where
  /-- The rule's name in the eliminator, `zero`, `succ`, `app`. -/
  name : Name
  /-- What the case says the inducted value is, in terms of `binders`: `n + 1`. -/
  value : Expr
  /-- The rule's binders: its fields and its induction hypotheses. -/
  binders : Array Expr
  /-- For each binder, if it is an induction hypothesis for one of the rule's fields, the
  index of that field. -/
  hypothesisFor : Array (Option Nat)
  /-- For each binder, whether it is an induction hypothesis, for a field or for a value that
  is none, as `motive (n + 1)` in `Nat.twoStepInduction`. -/
  isHypothesis : Array Bool := #[]
  /-- In an inversion, what the case knows after unification: the rule's premises and the
  values its conclusion did not fix, as `σ`, which `Case …, where p` states and names. -/
  premises : Array Expr := #[]
  /-- In the cases of a disjunction, the case's disjunct, which `Case p` states. -/
  disjunct? : Option Expr := none
  /-- For each binder, whether the rule declares it explicit; a pattern names the explicit
  fields, as Lean's `| var i` does, or all of them, as `| @var j k i` does. -/
  isExplicit : Array Bool := #[]
  /-- The names of the inducted value's type's indices, where they are variables, as `j` and `k`
  of `e : Tm B D j k`: an implicit field standing for an index is named after it. -/
  indexNames : Array Name := #[]
  /-- The variables that the induction or the cases are of: a pattern may go on with their names. -/
  targetNames : Array Name := #[]
  /-- Whether the case is an inversion's. Its binders are the rule's fields, each the value the
  case knows it as, or a placeholder for a field the derivation's statement fixed; a pattern
  may name none of them. -/
  isInversion : Bool := false
  /-- Whether the case is a computation's, a branch of a definition (`We consider how f x was
  computed`): its binders are what the branch binds, values and the conditions it tests, and its
  patterns are those of the arguments the definition matches on, `values`, which a `Case` gives
  in order, `Case p₁, p₂`. -/
  isComputation : Bool := false
  /-- In a computation, the values of the arguments the definition matches on, in terms of
  `binders`: what the branch's patterns make them. -/
  values : Array Expr := #[]
  /-- In a simultaneous induction, for each binder that is an induction hypothesis, the label of
  the claim it is an instance of, `(b)`, after which it is named, `(b) for t`. -/
  hypothesisClaim : Array (Option Char) := #[]

/-- `alt` with each variable that `s` maps renamed, as a case's hypotheses restated bind again
those after them under new variables (`restateHypothesis`). -/
def Alt.applyFVarSubst (s : FVarSubst) (alt : Alt) : Alt :=
  if s.isEmpty then alt else
  { alt with value := s.apply alt.value, binders := alt.binders.map s.apply,
             premises := alt.premises.map s.apply, disjunct? := alt.disjunct?.map s.apply,
             values := alt.values.map s.apply }

/-- The eliminator `induction` uses for `value`, as Lean chooses it: its type's
`@[induction_eliminator]`, as `Nat.recAux` for ℕ, or else the type's recursor. -/
def eliminatorFor (value : Expr) (induction : Bool := true) : MetaM Name := do
  if let some name ← getCustomEliminator? #[value] induction then return name
  let type ← whnfD (← inferType value)
  let some typeName := type.getAppFn.constName?
    | throwError "{value} is not of an inductive type, so there is nothing to induct on"
  let some (.inductInfo _) := (← getEnv).find? typeName
    | throwError "{value} is not of an inductive type, so there is nothing to induct on"
  -- A case analysis needs only the type's `casesOn`, which a mutual or nested type has as any
  -- other does; its induction, by the type's recursor, is simultaneous, with a motive for each
  -- type (`We prove the following simultaneously`).
  unless induction do return mkCasesOnName typeName
  return mkRecName typeName

/-- The outermost application of `f` in `e`, looking into the values pending for `e`'s
delayed-assigned metavariables, as an elaborator's term has them while its goals are open. -/
partial def findApp (f : Name) (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  if let some app := e.find? (·.isAppOf f) then return some app
  for m in ← getMVars e do
    if let some delayed ← getDelayedMVarAssignment? m then
      if let some app ← findApp f (mkMVar delayed.mvarIdPending) then return some app
  return none

/-- The names Lean's case analysis `proof` gives the fields of rule `k` of the inductive
`info`: the binders of the rule's minor premise in its outermost `casesOn`. A case's own values
keep these names: a field that the unification of the rule's conclusion substitutes for is
introduced again under its name, or else is gone. `none` if the term has no such binders. -/
def caseFieldNames (info : InductiveVal) (k : Nat) (proof : Expr) :
    MetaM (Option (Array Name)) := do
  let some app ← findApp (mkCasesOnName info.name) proof | return none
  let some minor := app.getAppArgs[info.numParams + 1 + info.numIndices + 1 + k]? | return none
  let some ctor := info.ctors[k]? | return none
  let numFields := (← getConstInfoCtor ctor).numFields
  let rec binders (e : Expr) (n : Nat) (found : Array Name) : Option (Array Name) :=
    if n == 0 then some found else
    match e with
    | .mdata _ body => binders body n found
    | .lam name _ body _ => binders body (n - 1) (found.push name)
    | _ => none
  return binders minor numFields #[]

/-- For each field of the constructor `ctor`, whether it declares it explicit. -/
def fieldsExplicit (ctor : Name) : MetaM (Array Bool) := do
  let info ← getConstInfoCtor ctor
  forallTelescope info.type fun xs _ =>
    (xs.extract info.numParams (info.numParams + info.numFields)).mapM fun x =>
      return (← x.fvarId!.getBinderInfo).isExplicit

/-- The case of an inversion for rule `k` of `info`, whose fields Lean named `fieldNames`:
each field is the latest of `known`, the values in scope, that has its name, or a placeholder
if none does. -/
def inversionAlt (info : InductiveVal) (k : Nat) (fieldNames : Array Name) (known : Array Expr)
    (premises : Array Expr := #[]) : MetaM Alt := do
  let ctor := info.ctors[k]!
  let binders ← fieldNames.mapM fun name => do
    for x in known.reverse do
      if (← x.fvarId!.getUserName) == name then return x
    return mkConst ``Unit.unit
  -- At its own universe levels, which a polymorphic family's rule has, as `Eq.refl`.
  return { name := .mkSimple ctor.getString!, value := ← mkConstWithLevelParams ctor, binders,
           hypothesisFor := binders.map fun _ => none, isExplicit := ← fieldsExplicit ctor,
           premises, isInversion := true }

/-- Whether binder `i` of `alt` is a field, not an induction hypothesis. -/
def Alt.isField (alt : Alt) (i : Nat) : Bool :=
  !(alt.isHypothesis[i]?.getD false) && (alt.hypothesisFor[i]?.getD none).isNone

/-- The positions of an eliminator's fixed parameters among its binders: the explicit binders
before its motive that are not targets, as `Γ` in `f.induct : ∀ Γ motive, … → ∀ p φ, motive p φ`
for a definition `f Γ p φ` that recurses on `p` and `φ` with `Γ` fixed. They are neither rules,
which come after the motive they prove, nor values the induction is on; an induction takes them
from its goal (`fixedParameters`). -/
def fixedPositions (info : ElimInfo) : MetaM (Array Nat) :=
  forallTelescopeReducing info.elimType fun xs _ =>
    (List.range info.motivePos).toArray.filterM fun i => do
      if info.targetsPos.contains i then return false
      return (← xs[i]!.fvarId!.getDecl).binderInfo.isExplicit

/-- The positions of an eliminator's rules among its binders: the explicit binders after the
motive that are not targets. -/
def rulePositions (elim : Expr) (info : ElimInfo) : MetaM (Array Nat) := do
  forallTelescopeReducing (← inferType elim) fun xs _ => do
    let mut positions := #[]
    for h : i in [:xs.size] do
      if i > info.motivePos && !info.targetsPos.contains i then
        if (← xs[i].fvarId!.getDecl).binderInfo.isExplicit then positions := positions.push i
    return positions

/-- An eliminator's rules, in order, as `rulePositions` finds them: Lean's `altsInfo`, which lists
every explicit binder that is neither the motive nor a target, without the fixed parameters
before the motive (`fixedPositions`). A case's `Rule.case k` is rule `k` of these. -/
def ruleInfos (info : ElimInfo) : MetaM (Array ElimAltInfo) := do
  let fixed := (← fixedPositions info).size
  return info.altsInfo.extract fixed info.altsInfo.size

/-- How the definitions whose functional induction is `elim` are called: for each, its name and,
for each of its arguments, whether the principle keeps it fixed, as a parameter before its motive,
takes it as a value it is on, or drops it. A definition's own principle, `f.induct`, has Lean's
record of this (`FunIndInfo`); a mutual definition's has none, and each function of the block
takes the principle's `fixed` parameters first, then the values. Empty if `elim` is no
definition's functional induction. -/
def functionalCalls (elim : Name) (fixed : Nat) : MetaM (Array (Name × Array FunIndParamKind)) := do
  let .str f suffix := elim | return #[]
  let unfolding := suffix == "induct_unfolding"
  unless suffix == "induct" || unfolding do return #[]
  let some (.defnInfo d) := (← getEnv).find? f | return #[]
  if let some info ← getFunIndInfo? (cases := false) (unfolding := unfolding) f then
    if info.funIndName == elim then return #[(info.funName, info.params)]
  d.all.toArray.filterMapM fun g => do
    let some (.defnInfo gInfo) := (← getEnv).find? g | return none
    let arity ← forallTelescopeReducing gInfo.type fun xs _ => pure xs.size
    if arity < fixed then return none
    return some (g, (Array.replicate fixed .param) ++ Array.replicate (arity - fixed) .target)

/-- Assigns `params`, the metavariables for the leading parameters of `elim`, a definition's
functional induction principle, from the calls in `goal` of the definitions it is the induction
of (`functionalCalls`) at `targets`, the values the induction is on: the calls' arguments the
principle keeps fixed, as `fun_induction` reads them. Nothing if `elim` is no functional
induction or `goal` makes no such call; an error if it makes several that disagree on them. -/
def assignFixedFromCall (elim : Name) (params targets : Array Expr) (goal : Expr) : MetaM Unit := do
  let shapes ← functionalCalls elim params.size
  if shapes.isEmpty then return
  let goal ← instantiateMVars goal
  let argumentsOf (kinds : Array FunIndParamKind) (wanted : FunIndParamKind) (call : Expr) :=
    (kinds.zip call.getAppArgs).filterMap fun (kind, a) => if kind == wanted then some a else none
  let shapeOf? (e : Expr) : Option (Array FunIndParamKind) :=
    shapes.findSome? fun (f, kinds) =>
      if e.isAppOfArity f kinds.size && argumentsOf kinds .target e == targets then some kinds
      else none
  let found ← IO.mkRef (#[] : Array (Array Expr))
  goal.forEach fun e => do
    if e.hasLooseBVars then return
    if let some kinds := shapeOf? e then found.modify (·.push (argumentsOf kinds .param e))
  let calls ← found.get
  let some first := calls[0]? | return
  if let some other := calls.find? (· != first) then
    let some (a, b) := (first.zip other).find? fun (a, b) => a != b | return
    throwError "the goal calls {elim.getPrefix} at the values the induction is on with {a} and \
      with {b} where {elim} has one fixed parameter: say which, by naming the call's value first"
  for (p, a) in params.zip first do
    unless ← isDefEq p a do
      throwError "{elim}'s parameter cannot be{indentExpr a}\nthe argument the goal calls \
        {elim.getPrefix} with"

/-- The `count` values a split's marker records, in order: the marker itself, or its nested pairs
of several values (`PProd.mk`), as an induction by a principle on several records them. -/
def markerTargets (marker : Expr) : Nat → Option (Array Expr)
  | 0 => none
  | 1 => some #[marker]
  | count + 1 =>
    if marker.isAppOfArity ``PProd.mk 4 then
      (markerTargets marker.appArg! count).map (#[marker.appFn!.appArg!] ++ ·)
    else none

/-- The positions of an eliminator's explicit targets: the values a text names, as `induction`
takes them, `on x, y and z`; Lean finds the implicit ones, as a family's indices, from them. -/
def explicitTargetPositions (info : ElimInfo) : MetaM (Array Nat) :=
  forallTelescopeReducing info.elimType fun xs _ =>
    info.targetsPos.filterM fun i => do
      let some x := xs[i]? | return false
      return (← x.fvarId!.getDecl).binderInfo.isExplicit

/-- How many of an eliminator's targets are explicit (`explicitTargetPositions`). -/
def explicitTargetCount (info : ElimInfo) : MetaM Nat :=
  return (← explicitTargetPositions info).size

/-- The eliminator `elim` applied to the binders before its motive, when it has fixed parameters
(`fixedPositions`), as an induction on `targets`, its explicit targets' values, proving `goal`
determines them: from the call of the definition whose functional induction `elim` is
(`assignFixedFromCall`), and from the targets' types. `none` if it has none, as Lean's `induction`
then finds the implicit binders before the motive itself; an error if the goal leaves one open. -/
def fixedParameters (elim : Name) (targets : Array Expr) (goal : Expr) : MetaM (Option Expr) := do
  let c ← mkConstWithFreshMVarLevels elim
  let info ← getElimExprInfo c
  if (← fixedPositions info).isEmpty then return none
  let names ← forallTelescopeReducing info.elimType fun xs _ =>
    xs.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes
  let (metas, _, _) ← forallMetaTelescopeReducing info.elimType
  let leading := metas.extract 0 info.motivePos
  for (i, v) in (← explicitTargetPositions info).zip targets do
    unless ← isDefEq metas[i]! v do throwError "{elim} does not apply to{indentExpr v}"
  assignFixedFromCall elim leading targets goal
  for h : i in [:leading.size] do
    if (← instantiateMVars leading[i]).hasExprMVar then
      throwError "the goal does not determine {names[i]!}, a parameter of {elim} before its \
        motive: the induction takes it from the goal's call of the definition at the values it is \
        on, or from their types, and neither gives it"
  return some (← instantiateMVars (mkAppN c leading))

/-- The values an eliminator's application gives its explicit targets, in order. -/
def explicitTargetValues (app : Expr) (info : ElimInfo) : MetaM (Array Expr) :=
  return (← explicitTargetPositions info).filterMap (app.getAppArgs[·]?)

/-- Rule `k` of the eliminator applied in `elimApp`, with `binders`, the case's fvars for the
rule's binders: the value the case is for and which binders are induction hypotheses. The
rule's type is read from the eliminator's type with the application's arguments before it,
the motive left a variable, so that its conclusion, `motive … v`, gives the value `v`. -/
partial def altOf (elimApp : Expr) (k : Nat) (binders : Array Expr) : MetaM Alt := do
  let elim := elimApp.getAppFn
  let args := elimApp.getAppArgs
  let info ← getElimExprInfo elim
  let some position := (← rulePositions elim info)[k]?
    | throwError "the eliminator{indentExpr elim}\nhas no rule {k}"
  if info.targetsPos.isEmpty then throwError "the eliminator{indentExpr elim}\nhas no target"
  -- The value inducted on is the last target; the others are its type's indices. A principle
  -- the text applies to several values, as a definition's functional induction, has hypotheses
  -- for no single field: the recursive calls' arguments are not the case's fields.
  let majorIndex := info.targetsPos.size - 1
  let several := (← explicitTargetCount info) > 1
  let rec go (j : Nat) (type : Expr) (motive? : Option Expr) : MetaM Alt := do
    let .forallE name domain body _ ← whnfD type
      | throwError "the eliminator's type has no rule {k}"
    if j < position then
      if j == info.motivePos then
        return ← withLocalDeclD `motive domain fun motive =>
          go (j + 1) (body.instantiate1 motive) (some motive)
      let some arg := args[j]? | throwError "the eliminator is not applied to its rules"
      return ← go (j + 1) (body.instantiate1 arg) motive?
    let some motive := motive? | throwError "the eliminator's motive comes after its rules"
    let conclusion ← instantiateForall domain binders
    let conclusion ← whnfR conclusion
    unless conclusion.getAppFn == motive do
      throwError "rule {name} of the eliminator does not prove its motive"
    let some value := conclusion.getAppArgs[majorIndex]?
      | throwError "rule {name} of the eliminator does not state its value"
    -- A binder is an induction hypothesis if the rule declares it of the motive, as
    -- `motive n` in `(n : ℕ) → motive n → motive (n + 1)`; the case's own binder has the
    -- motive substituted, so the rule's declared types are read, instantiated in turn.
    let mut hypothesisFor := #[]
    let mut isHypothesis := #[]
    let mut isExplicit := #[]
    let mut rest := domain
    for b in binders do
      let .forallE _ declared body bi ← whnfD rest
        | throwError "rule {name} of the eliminator has fewer binders than the case"
      let (hypothesis, field?) ← forallTelescopeReducing declared fun _ c => do
        let c ← whnfR c
        unless c.getAppFn == motive do return (false, none)
        if several then return (true, none)
        let some target := c.getAppArgs[majorIndex]? | return (true, none)
        return (true, binders.findIdx? fun x => x == target || x == target.getAppFn)
      isHypothesis := isHypothesis.push hypothesis
      hypothesisFor := hypothesisFor.push field?
      isExplicit := isExplicit.push bi.isExplicit
      rest := body.instantiate1 b
    return { name, value, binders, hypothesisFor, isHypothesis, isExplicit }
  go 0 (← inferType elim) none

/-- The name of the induction hypothesis for the field named `field`: `ihg` for `g`, and `ih`
for a field the text does not name. -/
def hypothesisName (field : Name) : Name :=
  if field.isAnonymous then `ih else field.eraseMacroScopes.appendBefore "ih"

/-- The name of a simultaneous induction's hypothesis for the field `field`, an instance of the
claim labelled `label`: `(b) for t`, as the text cites it. -/
def claimHypothesisName (label : Char) (field : Name) : Name :=
  .mkSimple s!"({label}) for {field.eraseMacroScopes}"

/-- Whether `n` is a simultaneous induction's hypothesis's name, `(b) for t`. -/
def isClaimHypothesisName (n : Name) : Bool :=
  match n with
  | .str .anonymous s => s.startsWith "(" && (s.splitOn ") for ").length == 2
  | _ => false

/-- The name of the induction hypothesis for binder `i` of `alt`, for the field named `field`:
`ihg`, or, in a simultaneous induction, its claim's, `(b) for g`. -/
def Alt.hypothesisNameFor (alt : Alt) (i : Nat) (field : Name) : Name :=
  match alt.hypothesisClaim[i]?.join with
  | some label => if field.isAnonymous then .anonymous else claimHypothesisName label field
  | none => hypothesisName field

/-- Whether a pattern's head `head` names the rule `rule`: by its last component, or, for a rule
named in full as a simultaneous induction's are, `Even.succ`, by as many of its last components
as the head has, so that `Case Even.succ` and `Case Odd.succ` are told apart. -/
def namesRule (head rule : Name) : Bool :=
  let head := head.eraseMacroScopes
  let rule := rule.eraseMacroScopes
  if rule.isAtomic || head.isAtomic then head.getString! == rule.getString!
  else
    let hs := head.components
    let rs := rule.components
    hs.length ≤ rs.length && rs.drop (rs.length - hs.length) == hs

/-- The rule's name in `pattern` and the names after it, if `pattern` names the rule `rule` by its words: `app g a`, or
`@app j k g a`, which names the implicit fields too. With no field after it, `@zero` is a value and no rule's name. A
case may pass over a field, `_`: an index's, which has its name, or in an inversion one the rule's conclusion fixes. -/
def ruleHead? (pattern : Syntax) (rule : Name) : Option (Syntax × Array Syntax) := do
  let (head, fields) := if pattern.isOfKind ``Lean.Parser.Term.app then
      (if pattern[0].isOfKind ``Lean.Parser.Term.explicit then pattern[0][1] else pattern[0], pattern[1].getArgs)
    else (pattern, #[])
  guard <| head.isIdent && fields.all (fun x => x.isIdent || x.isOfKind ``Lean.Parser.Term.hole) &&
    namesRule head.getId rule
  return (head, fields)

/-- The names of `type`'s indices that are variables, in order, `.anonymous` for the others:
`j`, `k` for `Tm B D j k`. -/
def indexNamesOf (type : Expr) : MetaM (Array Name) := do
  let type ← whnfD type
  let some typeName := type.getAppFn.constName? | return #[]
  let some (.inductInfo info) := (← getEnv).find? typeName | return #[]
  let indices := type.getAppArgs.extract info.numParams (info.numParams + info.numIndices)
  indices.mapM fun i => do
    if i.isFVar then return (← i.fvarId!.getUserName) else return .anonymous

/-- The names the index convention gives `alt`'s implicit fields: the name of the index each
stands for in the case's value's type, where that index of the inducted value was a variable. -/
def indexFieldNames (alt : Alt) : MetaM (Array Name) := do
  let mut names := Array.replicate alt.binders.size Name.anonymous
  let type ← whnfD (← inferType alt.value)
  let some typeName := type.getAppFn.constName? | return names
  let some (.inductInfo info) := (← getEnv).find? typeName | return names
  let indices := type.getAppArgs.extract info.numParams (info.numParams + info.numIndices)
  for i in [:alt.binders.size] do
    if alt.isExplicit[i]?.getD true then continue
    if let some p := indices.findIdx? (· == alt.binders[i]!) then
      if let some name := alt.indexNames[p]? then names := names.set! i name
  return names

/-- Whether `pattern` is the name of `alt`'s rule alone, a rule with fields to name, as "in
the cases var, lam, and ulam" names cases: in `In the cases …`, their fields then have the
names `In each case` gives them; a `Case` names them all. An inversion's rule alone is
`patternNames?`'s, its values named by its premises. -/
def namesRuleAlone (pattern : Syntax) (alt : Alt) : Bool :=
  pattern.isIdent && !alt.isInversion && namesRule pattern.getId alt.name &&
    (List.range alt.binders.size).any fun i => alt.isField i && (alt.isExplicit[i]?.getD true)

/-- The names a `Case` pattern gives the binders of `alt`, if it names that rule; induction
hypotheses are named after their fields. `none` if the pattern names another rule. -/
def patternNames? (pattern : Syntax) (alt : Alt) (alone := false) :
    TermElabM (Option (Array Name)) := do
  let allFields := (List.range alt.binders.size).filter alt.isField |>.toArray
  -- The fields a pattern names: the explicit ones, or all of them after `@`.
  let explicitHead := pattern.getKind == ``Lean.Parser.Term.app &&
    pattern[0].getKind == ``Lean.Parser.Term.explicit
  let fields := if explicitHead then allFields
    else allFields.filter (alt.isExplicit[·]?.getD true)
  let byIndex ← indexFieldNames alt
  let named (fieldNames : Array Name) : Array Name := Id.run do
    let mut names := byIndex
    -- A field the pattern passes over, `_`, keeps the name it has otherwise: its index's, or
    -- none.
    for (i, name) in fields.zip fieldNames do
      unless name.isAnonymous do names := names.set! i name
    -- A hypothesis for a field is named after it, and has no name if the field has none; one
    -- for another value is `ih`.
    for i in [:alt.binders.size] do
      if let some j := alt.hypothesisFor[i]?.getD none then
        names := names.set! i (if names[j]!.isAnonymous then .anonymous
          else alt.hypothesisNameFor i names[j]!)
      else if alt.isHypothesis[i]?.getD false then
        names := names.set! i `ih
    return names
  if let some (_, rest) := ruleHead? pattern alt.name then
    -- An inversion's case may name its rule alone, its values named by its premises, if at all;
    -- so may an induction's that states its hypothesis fields (`alone`, `fieldPremiseNames`).
    if (alt.isInversion || alone) && rest.isEmpty then return some (named #[])
    unless rest.size == fields.size do
      throwErrorAt pattern m!"rule {alt.name} has {fields.size} field(s), but the case names \
        {rest.size}"
    return some (named (rest.map fun x => if x.isIdent then x.getId else .anonymous))
  -- `Case m + 1`: the value, its new names bound to the fields they match. A pattern that does
  -- not elaborate as a value of the type names no rule.
  let saved ← saveState
  let elaborated? ← Unanswered.trial? do elabPattern pattern (← inferType alt.value)
  let some (xs, abstracted) := elaborated?
    | saved.restore
      return none
  let (mvars, _, p) ← lambdaMetaTelescope abstracted (some xs.size)
  let matched ← isDefEq p alt.value
  let assigned ← mvars.mapM instantiateMVars
  saved.restore
  unless matched do return none
  let mut fieldNames := Array.replicate fields.size Name.anonymous
  for (value, name) in assigned.zip xs do
    let some i := fields.findIdx? fun f => alt.binders[f]! == value
      | return none
    fieldNames := fieldNames.set! i name
  if fieldNames.any (· == .anonymous) then
    throwErrorAt pattern m!"this case is rule {alt.name}, but the pattern does not name each of \
      its fields"
  return some (named fieldNames)
where
  /-- The pattern elaborated at `type`, its names not in scope bound: the names, and the
  pattern abstracted over them. -/
  elabPattern (pattern : Syntax) (type : Expr) : TermElabM (Array Name × Expr) :=
    withOptions (fun o => (o.setBool `autoImplicit true).setBool `relaxedAutoImplicit true) do
      Term.withAutoBoundImplicit do
        let p ← Term.elabTerm pattern (some type)
        Term.synthesizeSyntheticMVarsNoPostponing
        let xs := ((← read).autoBoundImplicitContext.map (·.boundVariables.toArray)).getD #[]
        let names ← xs.mapM fun x => x.fvarId!.getUserName
        return (names, ← instantiateMVars (← mkLambdaFVars xs (← instantiateMVars p)))

/-- The shape of a definition's functional cases principle, `f.fun_cases_unfolding`, its
conclusion `motive xs (f …)`: how many binders it has; where its motive is; where each argument
the definition matches on is among its binders, the motive's targets, in order; where each
argument of `f` in its conclusion is among its binders, in order; and, for each of its cases,
the premise just after the motive, its name and how many binders it has before its conclusion. -/
structure ComputationShape where
  arity : Nat
  motivePos : Nat
  targetPos : Array Nat
  callPos : Array Nat
  cases : Array (Name × Nat)
  deriving Inhabited

/-- `e` with the `let`s and `have`s around it substituted: a branch's conclusion, where Lean's
principle keeps the definitions the branch makes before its value, `have step := …; motive xs v`.
-/
partial def zetaHead : Expr → Expr
  | .letE _ _ value body _ => zetaHead (body.instantiate1 value)
  | .mdata _ e => zetaHead e
  | e => e

/-- The shape of the functional cases principle `elim` (`ComputationShape`). -/
def computationShape (elim : Name) : MetaM ComputationShape := do
  let type ← inferType (← mkConstWithFreshMVarLevels elim)
  forallTelescopeReducing type fun xs concl => do
    let some motivePos := xs.findIdx? (· == concl.getAppFn)
      | throwError "{elim} concludes no motive"
    let args := concl.getAppArgs
    let some call := args.back? | throwError "{elim}'s motive states no value"
    let position (x : Expr) : MetaM Nat := do
      let some i := xs.findIdx? (· == x)
        | throwError "{elim}'s conclusion applies its motive to{indentExpr x}
none of its binders"
      return i
    let targetPos ← args.pop.mapM position
    let callPos ← call.getAppArgs.mapM position
    let firstTarget := targetPos.foldl min xs.size
    let motive := xs[motivePos]!
    let cases ← (xs.extract (motivePos + 1) firstTarget).mapM fun minor => do
      let decl ← minor.fvarId!.getDecl
      let count ← forallTelescopeReducing decl.type fun ys c => do
        unless (zetaHead c).getAppFn == motive do
          throwError "a case of {elim} concludes no motive"
        return ys.size
      return (decl.userName, count)
    return { arity := xs.size, motivePos, targetPos, callPos, cases }

/-- Case `k` of the functional cases principle applied in `elimApp`, with `binders`, the case's
variables for the branch's own binders and those after them: what the branch's patterns make the
arguments the definition matches on, read off the principle's type with the motive a variable,
and the value the branch computes. -/
partial def computationAltOf (elimApp : Expr) (shape : ComputationShape) (k : Nat)
    (binders : Array Expr) : MetaM Alt := do
  let some (name, count) := shape.cases[k]? | throwError "the definition has no case {k}"
  let args := elimApp.getAppArgs
  let rec go (j : Nat) (type : Expr) (motive? : Option Expr) : MetaM Alt := do
    let .forallE _ domain body _ ← whnfD type
      | throwError "the definition's principle has no case {k}"
    if j == shape.motivePos then
      return ← withLocalDeclD `motive domain fun motive =>
        go (j + 1) (body.instantiate1 motive) (some motive)
    if j < shape.motivePos + 1 + k then
      let some arg := args[j]? | throwError "the principle is not applied to its cases"
      return ← go (j + 1) (body.instantiate1 arg) motive?
    let some motive := motive? | throwError "the principle's motive comes after its cases"
    let own := binders.extract 0 count
    let conclusion := zetaHead (← instantiateForall domain own)
    unless conclusion.getAppFn == motive do
      throwError "case {name} of the principle does not prove its motive"
    let concluded := conclusion.getAppArgs
    let some computed := concluded.back? | throwError "case {name} states no value"
    return { name, value := computed, binders := own,
             hypothesisFor := own.map fun _ => none, isHypothesis := own.map fun _ => false,
             premises := binders, isExplicit := own.map fun _ => true,
             values := concluded.pop, isComputation := true }
  go 0 (← inferType elimApp.getAppFn) none

/-- The identifiers of a pattern that may be its variables: not a dotted constructor, `.mk`, nor
the name of a named argument or of a structure's field. -/
partial def patternIdents (stx : Syntax) : Array Syntax :=
  let k := stx.getKind
  if stx.isIdent then #[stx]
  -- `.mk`, a constructor of the expected type; `(x := p)`, a named argument; `{ x := p }`, a field.
  else if k == ``Lean.Parser.Term.dotIdent then #[]
  else if k == ``Lean.Parser.Term.namedArgument then patternIdents stx[3]
  else if k == ``Lean.Parser.Term.structInstLVal then #[]
  else stx.getArgs.flatMap patternIdents

/-- `stx` with each name the pattern binds, where `rename` gives one, renamed, as
`patternIdents` finds them. -/
partial def renamePatternIdents (rename : Name → Option Name) (stx : Syntax) : Syntax :=
  let k := stx.getKind
  if stx.isIdent then
    match rename stx.getId with
    | some n => (mkIdentFrom stx n).raw
    | none => stx
  else if k == ``Lean.Parser.Term.dotIdent || k == ``Lean.Parser.Term.structInstLVal then stx
  else if k == ``Lean.Parser.Term.namedArgument then
    stx.setArg 3 (renamePatternIdents rename stx[3])
  else stx.setArgs (stx.getArgs.map (renamePatternIdents rename))

/-- The variables of a computation's `Case p₁, p₂`, as Lean's `match` finds them
(`Term.getPatternsVars`): each atomic name that is not a constructor, nor a function marked
`[match_pattern]` as `+` is, whether or not it names a constant or a variable in scope. Unlike a
`match`, a name may recur, across the patterns or within one, as one variable, since the patterns
are the values a branch makes the arguments, `Case k + 1, (k + 1) :: rest`. -/
def patternVariables (patterns : Array Syntax) : TermElabM (Array Name) := do
  let mut found := #[]
  for pattern in patterns do
    for id in patternIdents (← liftMacroM <| expandMacros pattern) do
      let name := id.getId
      unless name.eraseMacroScopes.isAtomic do continue
      if found.contains name then continue
      let resolved ← try Term.resolveId? id "pattern" catch _ => pure none
      if let some (.const c _) := resolved then
        if ((← getEnv).find? c).any (·.isCtor) || hasMatchPatternAttribute (← getEnv) c then
          continue
      found := found.push name
  return found

/-- The names a computation's `Case p₁, p₂` gives `alt`'s binders, if its patterns are the values
the branch makes the arguments the definition matches on, each new name standing for a binder of
the branch, which it names; `none` if they are not those values. Binders no pattern names keep
their names. A pattern's variables are Lean's (`patternVariables`): each binds afresh, as in a
`match`, even where it names a constant, as `absurd`, or a variable in scope. -/
def computationPatternNames? (patterns : Array Syntax) (alt : Alt) :
    TermElabM (Option (Array Name)) := do
  unless patterns.size == alt.values.size do
    throwErrorAt patterns[0]! m!"the definition matches on {alt.values.size} argument(s), but \
      the case gives {patterns.size} pattern(s)"
  let saved ← saveState
  let types ← alt.values.mapM fun v => inferType v
  let elaborated? ← Unanswered.trial? do
    -- Each pattern variable renamed to a name no constant or variable has, bound afresh.
    let names ← patternVariables patterns
    let fresh ← names.mapM fun n => mkFreshUserName n
    let renamed := patterns.map
      (renamePatternIdents fun n => (names.idxOf? n).map (fresh[·]!))
    withLocalPatterns (fresh.toList.zip names.toList) #[] fun xs => do
      let ps ← (renamed.zip types).mapM fun (p, t) => Term.elabTerm p (some t)
      Term.synthesizeSyntheticMVarsNoPostponing
      return (names, ← ps.mapM fun p => do instantiateMVars (← mkLambdaFVars xs
        (← instantiateMVars p)))
  let some (names, abstracted) := elaborated?
    | saved.restore
      return none
  let mvars ← match abstracted[0]? with
    | some first => do pure (← lambdaMetaTelescope first (some names.size)).1
    | none => pure #[]
  let ps ← abstracted.mapM fun p => instantiateMVars (p.beta mvars)
  let mut matched := true
  for (p, v) in ps.zip alt.values do
    unless ← isDefEq p v do matched := false
  let assigned ← mvars.mapM instantiateMVars
  saved.restore
  unless matched do return none
  let mut result := Array.replicate alt.binders.size Name.anonymous
  for (value, name) in assigned.zip names do
    let some i := alt.binders.findIdx? (· == value) | return none
    result := result.set! i name
  return some result
where
  /-- Bind each pattern variable, under its fresh name, at a type to be found. -/
  withLocalPatterns {α} : List (Name × Name) → Array Expr → (Array Expr → TermElabM α) →
      TermElabM α
    | [], xs, k => k xs
    | (fresh, _) :: rest, xs, k => do
      let type ← mkFreshTypeMVar
      withLocalDeclD fresh type fun x => withLocalPatterns rest (xs.push x) k

/-- The recursor of the inductive type `typeName`, if it is one of mutually inductive types, or a
nested inductive type, whose induction is simultaneous: `T.rec`, with a motive for each type;
`value` is what the induction is on, as a message names it. -/
def simultaneousRecursorOf (typeName : Name) (value : MessageData) : MetaM RecursorVal := do
  let some (.inductInfo info) := (← getEnv).find? typeName
    | throwError "{value} is not of an inductive type, so there is nothing to induct on"
  unless info.all.length > 1 || info.isNested do
    throwError "{typeName} is one inductive type, not one of mutually inductive types: its \
      induction is `We use induction on {value}`"
  let some (.recInfo r) := (← getEnv).find? (mkRecName typeName)
    | throwError "{typeName} has no recursor"
  return r

/-- The recursor of `value`'s type, if the type is one of mutually inductive types, or a nested
inductive type, whose induction is simultaneous: `T.rec`, with a motive for each type. -/
def simultaneousRecursor (value : Expr) : MetaM RecursorVal := do
  let type ← whnfD (← inferType value)
  let some typeName := type.getAppFn.constName?
    | throwError "{value} is not of an inductive type, so there is nothing to induct on"
  simultaneousRecursorOf typeName m!"{value}"

/-- An eliminator with a motive for each of several statements, as a simultaneous induction
applies it, by the order of its binders: parameters, motives, rules, then the values it is on, the
last after `numIndices` others. A recursor of mutually inductive types or of a nested one, `T.rec`,
whose rules are its types' constructors; or a principle the text cites, as a mutual definition's
functional induction, `f.induct`, whose rules are named after its premises (`ruleNames`). -/
structure SimultaneousElim where
  name : Name
  numParams : Nat
  numMotives : Nat
  numMinors : Nat
  numIndices : Nat
  /-- A principle's rules' names; empty for a recursor, whose rules are its constructors. -/
  ruleNames : Array Name := #[]
  deriving Inhabited

/-- A recursor of mutually inductive types or of a nested one, read as a simultaneous eliminator. -/
def SimultaneousElim.ofRecursor (r : RecursorVal) : SimultaneousElim where
  name := r.name
  numParams := r.numParams
  numMotives := r.numMotives
  numMinors := r.numMinors
  numIndices := r.numIndices

instance : Coe RecursorVal SimultaneousElim := ⟨SimultaneousElim.ofRecursor⟩

/-- How many values a simultaneous eliminator is on. -/
def SimultaneousElim.numTargets (r : SimultaneousElim) : Nat := r.numIndices + 1

/-- The principle `name` read as a simultaneous eliminator: its motives the binders that the
conclusion or a rule concludes, contiguous after its parameters; the values it is on its
conclusion's arguments, its last binders; its rules the binders between. -/
def SimultaneousElim.ofPrinciple (name : Name) : MetaM SimultaneousElim := do
  let info ← getConstInfo name
  forallTelescopeReducing info.type fun xs conclusion => do
    let concluded ← xs.mapM fun x => do
      forallTelescopeReducing (← inferType x) fun _ c => pure c.getAppFn
    let isMotive (x : Expr) : Bool := conclusion.getAppFn == x || concluded.contains x
    let some first := xs.findIdx? isMotive
      | throwError "{name} concludes no motive of its own: it is no principle of induction"
    let numMotives := ((xs.extract first xs.size).toList.takeWhile isMotive).length
    let targets := conclusion.getAppArgs
    unless targets.size > 0 && targets.size ≤ xs.size &&
        targets == xs.extract (xs.size - targets.size) xs.size do
      throwError "the values {name} is on are not its last binders, as an induction's are"
    let firstMinor := first + numMotives
    unless firstMinor ≤ xs.size - targets.size do
      throwError "{name}'s motives come after its rules"
    let minors := xs.extract firstMinor (xs.size - targets.size)
    if minors.any isMotive then throwError "{name}'s motives are not together, before its rules"
    let ruleNames ← minors.mapM fun m => return (← m.fvarId!.getUserName).eraseMacroScopes
    return { name, numParams := first, numMotives, numMinors := minors.size,
             numIndices := targets.size - 1, ruleNames }

/-- The recursors of the block of inductive types `r` is a recursor of, one for each of its
motives, in their order: each mutually inductive type's own, `T.rec`, then, for each type a nested
inductive type nests, the auxiliary recursor Lean declares for it, `T.rec_1`, `T.rec_2`, … after
the block's first type. -/
def blockRecursors (r : RecursorVal) : MetaM (Array Name) := do
  let typeName := r.name.getPrefix
  let some (.inductInfo info) := (← getEnv).find? typeName
    | throwError "{r.name} is no inductive type's recursor"
  let some first := info.all.head? | throwError "{typeName} belongs to no block"
  let own := info.all.toArray.map mkRecName
  let auxiliary := (List.range (r.numMotives - own.size)).toArray.map fun i =>
    (mkRecName first).appendIndexAfter (i + 1)
  let all := own ++ auxiliary
  for name in all do
    unless (← getEnv).contains name do
      throwError "{typeName}'s block has no recursor {name}, which ArtaReader expects for a motive"
  return all

/-- `p₁ ∧ (p₂ ∧ … pₖ)`, the statement whose parts are `parts`, nested to the right as ArtaReader's
parts `(a)`, `(b)`, … split it; `True` for none. -/
def conjunctionOf : List Expr → Expr
  | [] => mkConst ``True
  | [part] => part
  | part :: rest => mkApp2 (mkConst ``And) part (conjunctionOf rest)

/-- The parts of `proof`, a proof of a conjunction of `count` statements nested to the right, its
type `type`: each part's statement and its proof, by `And.left` and `And.right`. -/
def splitConjunction (proof type : Expr) : Nat → MetaM (Array (Expr × Expr))
  | 0 => return #[]
  | 1 => return #[(type, proof)]
  | count + 1 => do
    let some (a, b) := (← whnfR type).and?
      | throwError "a statement of {count + 1} parts is not a conjunction:{indentExpr type}"
    return #[(a, mkApp3 (mkConst ``And.left) a b proof)] ++
      (← splitConjunction (mkApp3 (mkConst ``And.right) a b proof) b count)

/-- The recursor's application a part of a simultaneous induction's goal is proved by, `arity` its
arguments, and the projections around it, outermost first, `true` for `And.right`: the
application itself, or `fun xs => (r … xs).1`, its part of what the recursor proves of each value
where several claims concern one type (`Cases.splitConjunction`). `none` if the part's proof is
otherwise. -/
partial def partRecursor? (proof : Expr) (arity : Nat) : Option (Expr × List Bool) :=
  let rec lambdas (e : Expr) (n : Nat) : Expr × Nat :=
    match e.consumeMData with
    | .lam _ _ b _ => lambdas b (n + 1)
    | e => (e, n)
  let rec projections (e : Expr) (path : List Bool) : Expr × List Bool :=
    let e := e.consumeMData
    if e.isAppOfArity ``And.left 3 then projections e.appArg! (path ++ [false])
    else if e.isAppOfArity ``And.right 3 then projections e.appArg! (path ++ [true])
    else (e, path)
  let (body, bound) := lambdas proof 0
  let (core, path) := projections body []
  let args := core.getAppArgs
  if !core.getAppFn.isConst || args.size != arity + bound then none
  else if (List.range bound).any (fun i => args[arity + i]! != .bvar (bound - 1 - i)) then none
  else
    let app := mkAppN core.getAppFn (args.extract 0 arity)
    if app.hasLooseBVars then none else some (app, path)

/-- The projections, outermost first, that give part `place` of a conjunction of `count` parts,
nested to the right (`Cases.splitConjunction`). -/
def partPath (place count : Nat) : List Bool :=
  if count ≤ 1 then []
  else if place + 1 < count then false :: List.replicate place true
  else List.replicate place true

/-- The constant a part's proof applies, under its binders and projections (`partRecursor?`). -/
partial def partRecursorName (proof : Expr) : Name :=
  match proof.consumeMData with
  | .lam _ _ b _ => partRecursorName b
  | e =>
    if e.isAppOfArity ``And.left 3 || e.isAppOfArity ``And.right 3 then partRecursorName e.appArg!
    else e.getAppFn.constName?.getD .anonymous

/-- The proof of `conjunctionOf parts` from a proof of each part, by `And.intro`. -/
def conjunctionProof : List Expr → List Expr → Expr
  | part :: rest@(_ :: _), proof :: proofs =>
    mkApp4 (mkConst ``And.intro) part (conjunctionOf rest) proof (conjunctionProof rest proofs)
  | _, [proof] => proof
  | _, _ => mkConst ``True.intro

/-- The parts of `statement`, as `count` parts nested to the right, `p₁ ∧ (p₂ ∧ … pₖ)` as
ArtaReader's parts `(a)`, `(b)`, … split it, each seen through reducible definitions, if it has that
many. -/
def conjunctsUpTo? (statement : Expr) : Nat → MetaM (Option (List Expr))
  | 0 => return some []
  | 1 => return some [statement]
  | count + 1 => do
    let some (part, rest) := (← whnfR statement).and? | return none
    return (← conjunctsUpTo? rest count).map (part :: ·)

/-- The `count` parts of a result's statement `∀ xs, p₁ ∧ (p₂ ∧ … pₖ)`, each `∀ xs, pᵢ`, under
the parameters `xs` they share, as "Let J. (a) … (b) …" states the parts of one result: the
fewest leading binders after which the statement is a conjunction of `count` parts. -/
partial def partsOf (statement : Expr) (count : Nat) : MetaM (Option (List Expr)) := do
  if let some parts ← conjunctsUpTo? statement count then return some parts
  let .forallE name domain body info ← whnfR statement | return none
  withLocalDecl name info domain fun x => do
    let some parts ← partsOf (body.instantiate1 x) count | return none
    return some (← parts.mapM (mkForallFVars #[x] ·))

/-- The constructor rule `j` of the recursor `r` is for, of whichever of the types: the head of the
value its conclusion states, as a mutual recursor's rules list only its own type's. -/
def recursorRuleCtor (r : SimultaneousElim) (j : Nat) : MetaM Name := do
  if let some rule := r.ruleNames[j]? then return rule
  forallTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels r.name)) fun xs _ => do
    let some minor := xs[r.numParams + r.numMotives + j]?
      | throwError "the recursor {r.name} has no rule {j}"
    forallTelescopeReducing (← inferType minor) fun _ conclusion => do
      let some value := conclusion.getAppArgs.back?
        | throwError "rule {j} of the recursor states no value"
      let some ctor := value.getAppFn.constName?
        | throwError "rule {j} of the recursor builds no constructor's value"
      return ctor

/-- Rule `j` of the recursor `r` applied in `recApp`, with `binders`, the case's variables for
the rule's fields and induction hypotheses, the claims of each motive labelled as `labels` says:
the value the case is for, which binders are induction hypotheses, for which field, and of which
claim; read off the recursor's type with the motives variables. Where several claims concern one
type, its motive their conjunction, a hypothesis of that motive is the conjunction, named for its
field alone, and after the rule's binders come its parts, one for each claim, in order, each a
hypothesis for the field and of its claim, `(h) for e` and `(i) for e` (`splitHypotheses`). -/
partial def simultaneousAltOf (recApp : Expr) (r : SimultaneousElim) (j : Nat) (binders : Array Expr)
    (labels : Array (Array Char)) : MetaM Alt := do
  let args := recApp.getAppArgs
  let firstMinor := r.numParams + r.numMotives
  let rec go (i : Nat) (type : Expr) (motives : Array Expr) : MetaM Alt := do
    let .forallE _ domain body _ ← whnfD type
      | throwError "the recursor's type has no rule {j}"
    if i < r.numParams then
      let some arg := args[i]? | throwError "the recursor is not applied to its parameters"
      return ← go (i + 1) (body.instantiate1 arg) motives
    if i < firstMinor then
      return ← withLocalDeclD `motive domain fun m => go (i + 1) (body.instantiate1 m) (motives.push m)
    if i < firstMinor + j then
      let some arg := args[i]? | throwError "the recursor is not applied to its rules"
      return ← go (i + 1) (body.instantiate1 arg) motives
    let ruleCount ← forallTelescopeReducing domain fun ys _ => pure ys.size
    let own := binders.extract 0 ruleCount
    let conclusion ← whnfR (← instantiateForall domain own)
    -- The rule's constructor, of whichever type it builds: the head of the value it concludes
    -- the motive of, as a recursor's rules list only its own type's; a principle's rule, its name.
    let some value := conclusion.getAppArgs.back?
      | throwError "rule {j} of the recursor states no value"
    let some ctor := r.ruleNames[j]? <|> value.getAppFn.constName?
      | throwError "rule {j} of the recursor builds no constructor's value"
    -- A principle's hypotheses are for no single field: its recursive calls' arguments are not
    -- the case's fields.
    let fieldsOf := r.ruleNames.isEmpty
    let mut hypothesisFor := #[]
    let mut isHypothesis := #[]
    let mut isExplicit := #[]
    let mut hypothesisClaim := #[]
    let mut rest := domain
    -- The parts of the hypotheses of motives several claims share, after the rule's binders.
    let mut parts : Array (Option Nat × Char) := #[]
    for b in own do
      let .forallE _ declared next bi ← whnfD rest
        | throwError "rule {ctor} of the recursor binds less than the case"
      let (claim?, field?) ← forallTelescopeReducing declared fun _ c => do
        let c ← whnfR c
        let some k := motives.findIdx? (· == c.getAppFn) | return (none, none)
        let some target := c.getAppArgs.back? | return (some k, none)
        unless fieldsOf do return (some k, none)
        return (some k, own.findIdx? fun x => x == target || x == target.getAppFn)
      let group := (claim?.bind (labels[·]?)).getD #[]
      isHypothesis := isHypothesis.push claim?.isSome
      hypothesisFor := hypothesisFor.push field?
      hypothesisClaim := hypothesisClaim.push (if group.size == 1 then group[0]? else none)
      isExplicit := isExplicit.push bi.isExplicit
      if group.size > 1 then parts := parts ++ group.map (field?, ·)
      rest := next.instantiate1 b
    for i in [own.size:binders.size] do
      let (field?, label?) := match parts[i - own.size]? with
        | some (field?, label) => (field?, some label)
        | none => (none, none)
      isHypothesis := isHypothesis.push label?.isSome
      hypothesisFor := hypothesisFor.push field?
      hypothesisClaim := hypothesisClaim.push label?
      isExplicit := isExplicit.push false
    return { name := ctor, value, binders, hypothesisFor, isHypothesis, isExplicit,
             hypothesisClaim }
  go 0 (← inferType recApp.getAppFn) #[]

/-- The disjuncts of `p`: `a ∨ b ∨ c` is `a`, `b`, `c`. -/
partial def disjunctsOf (p : Expr) : Array Expr :=
  match p.consumeMData.app2? ``Or with
  | some (a, b) => #[a] ++ disjunctsOf b
  | none => #[p]

/-- The disjuncts of `p` as `count` cases, the last of them the rest: `a ∨ b ∨ c` in two is `a`
and `b ∨ c`, as `We consider the cases a and b ∨ c` lists them. -/
partial def disjunctsUpTo (p : Expr) (count : Nat) : Array Expr :=
  if count ≤ 1 then #[p] else
  match p.consumeMData.app2? ``Or with
  | some (a, b) => #[a] ++ disjunctsUpTo b (count - 1)
  | none => #[p]

/-- The conjuncts of `p`: `a ∧ b ∧ c` is `a`, `b`, `c`. -/
partial def conjunctsOf (p : Expr) : Array Expr :=
  match p.consumeMData.and? with
  | some (a, b) => #[a] ++ conjunctsOf b
  | none => #[p]

/-- Whether the constant `c` names no value of its own: every argument implicit and its value one
of them, as Mathlib's `hidden : {α : Sort u} → {a : α} → α`. Written alone, it stands for
whatever unification makes it. -/
def namesNoValue (c : Name) : MetaM Bool := do
  let some info := (← getEnv).find? c | return false
  forallTelescope info.type fun xs body => do
    let implicit ← xs.allM fun x => do
      return (← x.fvarId!.getBinderInfo) matches .implicit | .strictImplicit
    return !xs.isEmpty && implicit && xs.contains body

/-- The names `items` write that are new although constants have them: no local's, and every
constant they could name naming no value of its own (`namesNoValue`). Read as that constant, a
premise's `some (name, hidden)` would match the case's value without naming it, and a later
reading of the premise alone would leave it open; the text means a new name, as Lean's own
`match` binds `hidden` afresh in a pattern. Auto-bound implicits bind only names nothing has,
so `premiseNames` binds these first. -/
def newNamesOverConstants (items : Array Syntax) : TermElabM (Array Name) := do
  let mut names := #[]
  for item in items do
    for stx in item.topDown do
      let .ident _ _ n _ := stx | continue
      if !n.isAtomic || names.contains n || ((← getLCtx).findFromUserName? n).isSome then continue
      let constants := (← resolveGlobalName n).filter (·.2.isEmpty)
      if !constants.isEmpty && (← constants.allM (namesNoValue ·.1)) then names := names.push n
  return names

/-- What `Case …, where p and q` states of an inversion's case: premises of its rule, `p` and
`q` (a premise that is a conjunction counting as its conjuncts), each matched with one of
`known` (the case's hypotheses, in any order, each at most once) once the names they use that
are not in scope are bound to values the case knows, as `σ`. Returns the names to give those
values, or an error if the case does not know a stated premise. A book states the premises it
uses; which binders of a rule are premises rather than data is not decidable from their types,
a derivation in `Type` being typed as data is. With `whole`, as for a computation's case, each
premise is matched whole, a condition as its definition tests it, `xs = [] ∧ G' = G` one; and an
equality the branch tests that Lean's principle has substituted away, `written = stored`, is known
if its two sides are one value of the case once the other premises have named them. -/
def premiseNames (statedItems : Array Syntax) (known : Array Expr)
    (labels : Array (Option Name) := #[]) (whole := false) : TermElabM (Array (FVarId × Name)) := do
  let some stated := statedItems[0]? | return #[]
  let saved ← saveState
  -- A new name a constant also has, as Mathlib's `hidden`, is bound before the others.
  let overConstants ← newNamesOverConstants statedItems
  -- The premises elaborated together, so that a name new in one is the same in the others.
  let (names, abstracted) ← Unanswered.thrown <| withOptions (fun o => (o.setBool `autoImplicit true).setBool
      `relaxedAutoImplicit true) do
    withLocalDeclsD (overConstants.map fun n => (n, fun _ => mkFreshTypeMVar)) fun bound =>
    Term.withAutoBoundImplicit do
      -- Matching restores its speculative state. Never recover a malformed premise as a
      -- synthetic sorry: restoring that state would erase its original diagnostic, while
      -- Lean suppresses a later error mentioning the synthetic sorry as a duplicate.
      let ps ← statedItems.mapM fun item => Term.elabType item
      -- What the premises leave open, as a family's implicit parameters and its instances when a
      -- premise is about values the case introduces, waits for the match with the case's
      -- hypotheses, which determines it.
      Term.synthesizeSyntheticMVars (postpone := .yes)
      let xs := bound ++
        ((← read).autoBoundImplicitContext.map (·.boundVariables.toArray)).getD #[]
      let names ← xs.mapM fun x => x.fvarId!.getUserName
      return (names, ← ps.mapM fun p => do
        instantiateMVars (← mkLambdaFVars xs (← instantiateMVars p)))
  let mvars ← match abstracted[0]? with
    | some first => do
      let (mvars, _, _) ← lambdaMetaTelescope first (some names.size)
      pure mvars
    | none => pure #[]
  let premises ← abstracted.mapM fun p => instantiateMVars (p.beta mvars)
  -- Each conjunct with the label of its premise, if the premise is labeled and is that one
  -- conjunct: the label names the hypothesis it is.
  let conjuncts := premises.zipIdx.flatMap fun (p, i) =>
    -- A computation's conditions are stated whole, as its definition tests them.
    let cs := if whole then #[p] else conjunctsOf p
    cs.map (·, if cs.size == 1 then (labels[i]?).join else none)
  let mut labelled : Array (FVarId × Name) := #[]
  -- Each stated premise is one of the case's hypotheses, the latest that matches with every
  -- new name standing for a value the case introduces: in the proof term, the case also holds
  -- the inverted derivation itself, its statement unified, as `EnvTy (v :: ρ) (τ :: Γ)`, which
  -- `EnvTy ρ' Γ'` would match with ρ' standing for `v :: ρ`.
  let namesValues : TermElabM Bool := mvars.allM fun m => do
    let m ← instantiateMVars m
    return m.isMVar || m.isFVar
  -- A premise shown with its new names, not the metavariables they stand for here.
  let shown (c : Expr) : TermElabM Expr := do
    let c ← instantiateMVars c
    return c.replace fun e => (mvars.idxOf? e).map fun (i : Nat) => mkConst names[i]!
  -- Whether an equality's two sides are now one value, with no new name left open.
  let isUnified (c : Expr) : TermElabM Bool := do
    let c ← instantiateMVars c
    let some (_, lhs, rhs) := c.consumeMData.eq? | return false
    return lhs == rhs && !c.hasExprMVar
  let mut unused := known
  -- A computation's equality between two of its values that its principle has made one, as
  -- `written = stored` in the branch of `if written = stored`, where Lean's principle
  -- substitutes `stored` for `written`: the case knows it once the other premises and the
  -- patterns have named its values, if the two sides are then the same value. Its sides must
  -- differ as written, so that only the computation's unification makes them one.
  let mut unified := #[]
  for (c, label?) in conjuncts do
    let mut found := false
    for h in unused.reverse do
      let s ← saveState
      if (← isDefEq c (← inferType h)) && (← namesValues) then
        unused := unused.erase h
        found := true
        if let some label := label? then
          if h.isFVar then labelled := labelled.push (h.fvarId!, label)
        break
      s.restore
    if !found && whole && label?.isNone && (c.consumeMData.eq?.any fun (_, l, r) => l != r) then
      unified := unified.push c
      found := true
    unless found do
      -- The first premise the case does not know: an earlier equality, if it is not one value.
      let c ← match ← unified.findM? fun e => return !(← isUnified e) with
        | some earlier => shown earlier
        | none => shown c
      saved.restore
      throwErrorAt stated m!"the case does not know{indentExpr c}\nwhich the text states as a \
        premise of the rule"
  for c in unified do
    unless ← isUnified c do
      let c ← shown c
      saved.restore
      throwErrorAt stated m!"the case does not know{indentExpr c}\nwhich the text states as a \
        premise of the rule"
  try Term.synthesizeSyntheticMVarsNoPostponing
  catch e =>
    saved.restore
    throw e
  let values ← mvars.mapM instantiateMVars
  saved.restore
  let mut renames := #[]
  for (value, name) in values.zip names do
    unless value.isFVar do
      throwErrorAt stated m!"{name} stands for{indentExpr value}\nwhich is not a value the \
        case introduces; write it out"
    renames := renames.push (value.fvarId!, name)
  return renames ++ labelled

/-- The names an induction case gives its binders where it states its constructor's hypothesis
fields: `Case Ev.succ, where Od m, and call this ho`. Each
premise is one of the case's hypotheses, in the context where its binders have `names`, the
pattern's; a name new in a premise names the value it stands for (`premiseNames`), as `m` the
rule's index; a premise's clause names the hypothesis; and an induction hypothesis for a field so
named is named after it, `(b) for ho` or `ihho`. -/
def fieldPremiseNames (stated : Array Syntax) (labels : Array (Option Name)) (alt : Alt)
    (names : Array Name) : TermElabM (Array Name) := do
  let lctx := (alt.binders.zip names).foldl (init := ← getLCtx) fun l (b, n) =>
    if n.isAnonymous || !b.isFVar then l else l.setUserName b.fvarId! n
  withLCtx lctx (← getLocalInstances) do
    let known ← alt.binders.filterM fun b => return (← isProp (← inferType b))
    let renames ← premiseNames stated known labels
    let mut result := names
    for (fvarId, name) in renames do
      if let some i := alt.binders.findIdx? (·.fvarId! == fvarId) then
        result := result.set! i name
    for i in [:alt.binders.size] do
      if let some j := (alt.hypothesisFor[i]?).join then
        if renames.any (·.1 == alt.binders[j]!.fvarId!) then
          result := result.set! i (alt.hypothesisNameFor i result[j]!)
    return result

/-- The induction hypotheses in scope: `ih`, of strong induction; `ihx`, the hypothesis of a
structural case for its field `x`; and `a_ih✝`, Lean's name for the hypothesis of a field the
text has not named. -/
def inductionHypotheses : MetaM (Array LocalDecl) := do
  -- Under hygiene, the record's: a local the text calls `ih` is no induction's.
  if ← Hygiene.enabled then return ← Hygiene.allHypotheses
  let lctx ← getLCtx
  return lctx.foldl (init := #[]) fun found d =>
    if d.isImplementationDetail then found else
    match d.userName.eraseMacroScopes with
    | .str .anonymous s =>
      if d.userName.hasMacroScopes then
        if s.endsWith "_ih" then found.push d else found
      else if s == "ih" || isClaimHypothesisName d.userName then found.push d
      else if s.startsWith "ih" &&
          (lctx.findFromUserName? (.mkSimple (String.ofList (s.toList.drop 2)))).isSome then
        found.push d
      else found
    | _ => found

/-- The induction hypothesis a text cites: `the induction hypothesis for g` is `ihg`; `the
induction hypothesis` is `ih`, or the one hypothesis of the case. -/
def citedHypothesis? (field? : Option Name) : MetaM (Option LocalDecl) := do
  -- Under hygiene, the record's: the innermost induction owns "the induction hypothesis".
  if ← Hygiene.enabled then
    return match ← Hygiene.citedHypothesis field? with
      | .ok d => some d
      | .error _ => none
  let hypotheses ← inductionHypotheses
  match field? with
  | some field => return hypotheses.find? (·.userName == hypothesisName field)
  | none =>
    if let some ih := hypotheses.find? (·.userName == `ih) then return some ih
    if hypotheses.size == 1 then return hypotheses[0]? else return none

end Arta.Cases

namespace Arta

open Lean

/-- The names `In each case` gives a case's binders where the text names none, from the names
`binderNames` the case gives them: a field its rule's own name, if no other field of the case
has that name and no fact in scope (`inScope`), as `n` of ℕ's `n + 1`, but neither `a` of
`mul a✝ a✝¹`; each induction hypothesis after its named field, `ihn`, and one for no field `ih`,
as a `Case` names it (`patternNames?`); anonymous otherwise. -/
def defaultCaseNames (alt : Cases.Alt) (binderNames : Array Name) (inScope : Name → Bool) :
    Array Name :=
  let base := binderNames.map (·.eraseMacroScopes)
  let isHypothesis (i : Nat) := alt.isHypothesis[i]?.getD false || (alt.hypothesisFor[i]?.join).isSome
  let fieldName (i : Nat) : Name :=
    let n := base[i]!
    let alike := (List.range base.size).filter fun j => !isHypothesis j && base[j]! == n
    if n.isAnonymous || isHypothesis i || alike.length > 1 || inScope n then .anonymous else n
  (List.range binderNames.size).toArray.map fun i =>
    match alt.hypothesisFor[i]?.join with
    | some j =>
      let field := fieldName j
      if field.isAnonymous then .anonymous else alt.hypothesisNameFor i field
    | none => if alt.isHypothesis[i]?.getD false then `ih else fieldName i

end Arta
