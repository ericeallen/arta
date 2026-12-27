import ArtaReader.Budget
import ArtaReader.Oracle
import ArtaReader.Vocabulary
import ArtaReader.Cases
import ArtaReader.DefinitionUse

/-!
# What sentences assert

The definitions of the rhetorical layer of the semantics: what it means for a justification to use a hypothesis or a result,
which facts belong to the argument so far, the latest fact, a hypothesis stating a claim,
and a claim that holds by definition. The sentences check their assertions with these as
they elaborate, and the validator decides the same assertions from the finished proof
term, so that the two cannot disagree about what a word means.

Two assertions run the stock oracle: that a step closes by inspection ("Clearly"), and
that a `Since` reason that is not a hypothesis is evident. They are the one exception to
these definitions being free of search, and they depend on the pinned toolchain.
-/

namespace Arta

open Lean Meta Elab Tactic

/--
`proof` without the bindings it never uses: `have := X; omega` mentions `X` whether or not
`omega` needs it, and a check that a proof uses `X` must not count the mention. Both
`let` and `have` forms are pruned, innermost first.
-/
def withoutUnusedBindings (proof : Expr) : MetaM Expr :=
  Meta.transform proof (post := fun e => do
    match e with
    | .letE _ _ _ body _ =>
      if body.hasLooseBVar 0 then return .done e else return .done (body.lowerLooseBVars 1 1)
    | _ =>
      if e.isAppOfArity ``letFun 4 then
        if let .lam _ _ body _ := e.appArg! then
          unless body.hasLooseBVar 0 do return .done (body.lowerLooseBVars 1 1)
      return .done e)

/-- The identifier at the head of a cited term, as in `X` or `X a b`. -/
partial def headIdent (stx : Syntax) : Option Syntax :=
  if stx.isIdent then some stx
  else if stx.getKind == ``Lean.Parser.Term.app then headIdent stx[0]
  else if stx.getKind == ``Lean.Parser.Term.paren then headIdent stx[1]
  else none

/-- The constants `proof` uses, looking inside the auxiliary lemmas that tactics such as
`grind` wrap their proofs in, whose uses would otherwise be invisible. -/
partial def usedConstants (proof : Expr) : MetaM NameSet := do
  let rec visit (pending : List Name) (seen : NameSet) : MetaM NameSet := do
    match pending with
    | [] => return seen
    | c :: rest =>
      if seen.contains c then visit rest seen else
      let seen := seen.insert c
      if !c.isInternalDetail then visit rest seen else
      let inner := match (← getEnv).find? c with
        | some info => (info.value? (allowOpaque := true)).map fun (e : Expr) => e.getUsedConstants.toList
        | none => none
      visit ((inner.getD []) ++ rest) seen
  visit proof.getUsedConstants.toList {}

/--
The variables `Let x` and `Let x : τ` introduced alone, as the elaborator and the validator
bind them. The local context cannot tell a fact introduced with a variable (`Let x ∈ S`'s
`hx`) from a later claim about it (`Note x = x`), so the sentence that introduces a variable
alone records it here, and `recentFacts` reads it. Free variables are unique within a file,
so an entry a discarded attempt left names a variable no context has.
-/
initialize aloneVariables : IO.Ref (Std.HashSet FVarId) ← IO.mkRef {}

/-- Record that `x` was introduced alone, and so ends the argument so far. -/
def markAlone (x : FVarId) : IO Unit := aloneVariables.modify (·.insert x)

/--
The equations `x_def : x = t` that definitions record (`Rule.definedAs`), as the elaborator and the
validator bind them, implementation details that the text cites by name and automation does not
see: facts of the argument so far, which a consequence of the definition uses, but never the
latest fact or the latest equation, which `This implies`, `That is`, and `This
contradicts` speak of.
-/
initialize definitionEquations : IO.Ref (Std.HashSet FVarId) ← IO.mkRef {}

/-- Record that `h` is a definition's equation. -/
def markDefinition (h : FVarId) : IO Unit := definitionEquations.modify (·.insert h)

/-- Whether `decl` is a hypothesis the text knows: not an implementation detail, unless it is a
definition's equation, which is hidden only from automation. -/
def isKnownDecl (decl : LocalDecl) : IO Bool := do
  return !decl.isImplementationDetail || (← definitionEquations.get).contains decl.fvarId

/--
The facts of the argument so far: every fact introduced since the last variable `Let`
introduced alone (`aloneVariables`), as an ε-argument's facts are not carried across `Let n ∈
ℕ`. "Hence p" says `p` follows from what precedes, so its justification must use one of these.
No other variable ends the argument: not one introduced with facts about it
(`Let x, y ∈ S`, the witnesses of a `Choose`), and not a case's or the statement's own, since a
case continues the argument it splits.
-/
def recentFacts : MetaM (Array LocalDecl) := do
  -- A definition's equation is an implementation detail, hidden from automation, but a fact.
  let definitions ← definitionEquations.get
  let decls := (← getLCtx).decls.toArray.filterMap id |>.filter fun d =>
    !d.isImplementationDetail || definitions.contains d.fvarId
  let alone ← aloneVariables.get
  let mut facts := #[]
  for decl in decls do
    -- `Let h : p`, for a goal `p → q`, introduces a fact, not a variable.
    if ← isProp decl.type then facts := facts.push decl
    else if alone.contains decl.fvarId then facts := #[]
  return facts

/-- The most recent fact in the local context: what a restatement restates. -/
def lastFact : MetaM (Option LocalDecl) := do
  let definitions ← definitionEquations.get
  let mut found := none
  for decl in ← getLCtx do
    if decl.isImplementationDetail || definitions.contains decl.fvarId then continue
    if ← isProp decl.type then found := some decl
  return found

/-- The continuation of a cut whose introduced fact is not consumed. Shared by the reader's
claim pruning and the reference view, after each child has already been pruned. -/
def unusedCutRest? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Rule.note 4 || e.isAppOfArity ``Rule.because 4 ||
      e.isAppOfArity ``letFun 4 then
    match e.appArg!.consumeMData with
    | .lam _ _ body _ => if body.hasLooseBVar 0 then none else some (body.lowerLooseBVars 1 1)
    | _ => none
  else none

/-- The minor positions and constructor-binder counts of an actual kernel eliminator. The
same declaration-derived schema is independently checked for the finite certificate data. -/
def reboundCitationSchema? (head : Expr) (declared : NameSet := {}) :
    MetaM (Option (Nat × Array (Nat × Nat))) := do
  let some name := head.constName? | return none
  let env ← getEnv
  let primitive := env.find? name matches some (.recInfo _)
  let generated := isCasesOnRecursor env name && name == mkCasesOnName name.getPrefix &&
    (env.find? name.getPrefix matches some (.inductInfo _))
  let equalityTransport := #[``Eq.ndrec, ``Eq.ndrec_symm, ``Eq.ndrecOn].contains name
  unless primitive || generated || equalityTransport || declared.contains name do return none
  forallTelescope (← inferType head) fun xs result => do
    let motive := result.getAppFn
    let mut fields := #[]
    for i in [:xs.size] do
      let (count, concludes) := altArity motive 0 (← inferType xs[i]!)
      if concludes then fields := fields.push (i, count)
    return some (xs.size, fields)

/-- A reference view for dependency checks: discard generalized arguments when none of the
actual minor premises consumes the binder they feed. The kernel declaration supplies the
eliminator arity; full application spines are visited together, never partial prefixes.
The returned expression is only a reference view, never a proof submitted to the kernel. -/
def dependencyView (proof : Expr) (declared : NameSet := {}) : MetaM Expr := do
  -- A generalized branch may retain a local definition between its arguments.
  -- Reduce through that `let` before counting references in the actual application;
  -- otherwise an argument to an unused binder appears to be a dependency.
  let proof ← Core.transform proof (pre := fun e => do
    if e.isHeadBetaTarget (useZeta := true) then
      return .visit (e.getAppFn.betaRev e.getAppRevArgs (useZeta := true))
    return .continue)
  let mut unusedName ← mkFreshUserName `_artaUnusedCitation
  while (← getEnv).contains unusedName do unusedName ← mkFreshUserName `_artaUnusedCitation
  -- This unbound constant is inspection-only and cannot occur in an elaborated citation.
  let unused := mkConst unusedName
  Core.transform proof (post := fun e => do
    if let some rest := unusedCutRest? e then return .done rest
    if let .letE _ _ _ body _ := e then
      unless body.hasLooseBVar 0 do return .done (body.lowerLooseBVars 1 1)
    let head := e.getAppFn
    unless head.isConst do return .done e
    let args := e.getAppArgs
    if let some (arity, minors) ← reboundCitationSchema? head declared then
      if args.size ≤ arity || minors.isEmpty then return .done e
      let extra := args.size - arity
      let mut bodies := #[]
      for (position, fields) in minors do
        let some branch := args[position]? | return .done e
        let mut body := branch.consumeMData
        let mut peeled := 0
        while peeled < fields + extra do
          body := body.consumeMData
          if let .letE _ _ value rest _ := body then
            body := rest.instantiate1 value
          else if let .lam _ _ rest _ := body then
            peeled := peeled + 1
            body := rest
          else break
        unless peeled == fields + extra do return .done e
        bodies := bodies.push body
      let mut args := args
      for j in [:extra] do
        unless bodies.any (·.hasLooseBVar (extra - 1 - j)) do
          args := args.set! (arity + j) unused
      return .done (mkAppN head args)
    let branches := args.filter fun arg =>
      (arg.find? (fun x => x.isAppOfArity ``Rule.case 3)).isSome
    if branches.isEmpty then return .done e
    try discard <| getElimExprInfo head
    catch _ => return .done e
    let arity ← forallTelescope (← inferType head) fun xs _ => pure xs.size
    if args.size ≤ arity then return .done e
    let extra := args.size - arity
    let leading (body : Expr) : Nat × Expr := Id.run do
      let mut count := 0
      let mut body := body.consumeMData
      while body.isLambda do
        count := count + 1
        body := body.bindingBody!.consumeMData
      return (count, body)
    let bodies := branches.map leading
    unless bodies.all (fun b => extra ≤ b.1) do return .done e
    let mut args := args
    for j in [:extra] do
      unless bodies.any (fun b => b.2.hasLooseBVar (extra - 1 - j)) do
        args := args.set! (arity + j) unused
    return .done (mkAppN head args))

/-- Whether `proof` uses a hypothesis stating one of `facts`: a fact, whichever copy of it.
A binding the proof never uses does not count. -/
def usesFact (proof : Expr) (facts : Array LocalDecl) : MetaM Bool := do
  let proof ← dependencyView (← withoutUnusedBindings (← instantiateMVars proof))
  for decl in ← getLCtx do
    if !proof.containsFVar decl.fvarId then continue
    for fact in facts do
      if ← withReducible (isDefEq decl.type fact.type) then return true
  return false

/-- The justifications written in `stx`, a sentence: its `:= j` parts, not its citations. -/
def justificationsIn (stx : Syntax) : Array Syntax := Id.run do
  let mut found := #[]
  for x in stx.topDown do
    if x.getKind == `Arta.justification then found := found.push x
  return found

/-- A citation reference: expand actual local definitions, retain the exact parent and field
of conjunction projections, and ignore metadata. The fixed kernel projection names determine
the field; environment projection metadata is not trusted. This view never uses proof
irrelevance or identifies two proofs merely because they prove the same proposition. -/
def citationValue (value : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars value) (pre := fun e => do
    match e with
    | .mdata _ body => return .visit body
    | .fvar id =>
      if let some value := (← id.getDecl).value? then return .visit (← instantiateMVars value)
      return .done e
    | _ => return .continue) (post := fun e => do
      let some name := e.getAppFn.constName? | return .done e
      let field ← if name == ``And.left then pure 0
        else if name == ``And.right then pure 1
        else return .done e
      let args := e.getAppArgs
      let some subject := args[2]? | return .done e
      return .done (mkAppN (.proj ``And field subject) (args.extract 3 args.size)))


/-- Actual generalized arguments applied to a kernel recursor or its generated case/equality
eliminator, substituted into
its minor premises for reference inspection only. Constructor binders keep their positions.
The returned expressions are dependency views, never proofs submitted to the kernel. -/
def reboundCitationViews (proof : Expr) : MetaM (Array Expr) := do
  let (_, views) ← (do
    discard <| Core.transform proof (post := fun e => do
      let head := e.getAppFn
      let some schema ← reboundCitationSchema? head | return .done e
      let args := e.getAppArgs
      unless schema.1 < args.size do return .done e
      let supplied := args.extract schema.1 args.size
      for (position, fields) in schema.2 do
        let some branch := args[position]? | continue
        let mut body := branch
        let mut peeled := 0
        while peeled < fields do
          body := body.consumeMData
          if let .letE _ _ value rest _ := body then
            body := rest.instantiate1 value
          else if let .lam _ _ rest _ := body then
            peeled := peeled + 1
            body := rest
          else break
        unless peeled == fields do continue
        let applied := mkAppN body (supplied.map (·.liftLooseBVars 0 fields))
        let view ← Core.transform applied (pre := fun part => do
          if let .letE _ _ value rest _ := part then return .visit (rest.instantiate1 value)
          if part.isHeadBetaTarget then return .visit part.headBeta
          return .continue)
        modify (·.push view)
      return .done e)
    : StateRefT (Array Expr) MetaM Unit).run #[]
  return views

/-- Actual calls to internal helpers, retaining their complete argument spines. A partial
prefix of the same call is not a second use: a later argument may erase an earlier one. -/
partial def helperCitationViews (proof : Expr) : MetaM (Array Expr) := do
  let rec visit (e : Expr) : StateRefT (ExprSet × Array Expr) MetaM Unit := do
    if (← get).1.contains e then return
    modify fun (seen, views) => (seen.insert e, views)
    let head := e.getAppFn
    let args := e.getAppArgs
    if let .const name levels := head then
      if name.isInternalDetail then
        if let some info := (← getEnv).find? name then
          if let some body := info.value? (allowOpaque := true) then
            let applied := mkAppN (body.instantiateLevelParams info.levelParams levels) args
            modify fun (seen, views) => (seen, views.push applied)
    if e.isApp then
      unless head.isConst do visit head
      for arg in args do visit arg
    else
      match e with
      | .lam _ type body _ | .forallE _ type body _ => visit type; visit body
      | .letE _ type value body _ => visit type; visit value; visit body
      | .mdata _ body | .proj _ _ body => visit body
      | _ => pure ()
  return (← (visit proof).run ({}, #[])).2.2

/-- Exact whole-value use, including internal helper bodies at their actual call arguments.
A projection's parent alone is insufficient: `h.2` does not use a name defined as `h.1`. -/
partial def usesLocalValue (proof value : Expr) : MetaM Bool := do
  let value ← citationValue value
  let normalize (proof : Expr) : MetaM Expr := do
    citationValue (← dependencyView (← withoutUnusedBindings proof))
  let root ← normalize proof
  if (root.find? (· == value)).isSome then return true
  let helperFuel := ((← usedConstants root).toList.filter (·.isInternalDetail)).length
  let rec visit (pending : List (Expr × Nat)) (seen : Std.HashMap Expr Nat) : MetaM Bool := do
    match pending with
    | [] => return false
    | (next, fuel) :: rest =>
      let next ← normalize next
      if (seen[next]?).any (fuel ≤ ·) then return ← visit rest seen
      if (next.find? (· == value)).isSome then return true
      let cases ← reboundCitationViews next
      let helpers ← if fuel == 0 then pure #[] else helperCitationViews next
      visit ((cases.toList.map (·, fuel)) ++ (helpers.toList.map (·, fuel - 1)) ++ rest)
        (seen.insert next fuel)
  visit [(root, helperFuel)] {}

/-- Whether `proof`, whose constants are `constants`, uses the cited head reference, or the
whole value of a non-name citation. -/
def usesTerm (proof : Expr) (constants : NameSet) (c : Syntax) : TermElabM Bool := do
  let saved ← saveState
  let elaborated? ← try
      let e ← Term.withoutErrToSorry do
        let e ← Term.elabTerm c none
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      pure (some e)
    catch _ => pure none
  saved.restore
  let some e := elaborated? | return false
  match e.consumeMData with
  | .fvar id =>
    if proof.containsFVar id then return true
    let decl ← id.getDecl
    if let some value := decl.value? then return ← usesLocalValue proof value
    isProp decl.type <&&> usesFact proof #[decl]
  | .const name _ => return constants.contains name
  | _ =>
    return (!e.getUsedConstants.isEmpty || !(collectFVars {} e).fvarIds.isEmpty) &&
      (← usesLocalValue proof e)

/-- Whether `proof` actually uses a cited local fact/value or global declaration. Written
justification syntax alone establishes no use, including a lemma whose proof is `rfl`. -/
def usesCitation (proof : Expr) (cited : Array Syntax) (_written : Array Syntax := #[]) :
    TermElabM Bool := do
  let proof ← dependencyView (← withoutUnusedBindings (← instantiateMVars proof))
  let constants ← usedConstants proof
  for c in cited do
    -- `the induction hypotheses`, cited together as a reason, is used if any of them is, as
    -- `The desired result follows from the induction hypotheses` reads it (`citedHypotheses`):
    -- the phrase names no term to look for.
    if c.getKind == `Arta.inductionHypotheses ||
        (c.getNumArgs == 1 && c[0].getKind == `Arta.inductionHypotheses) then
      let hypotheses ← Cases.inductionHypotheses
      if !hypotheses.isEmpty && (← usesFact proof hypotheses) then return true
      continue
    -- A compound term denotes its whole value, including a projection that elaborates as an
    -- application of And.left. Head-only use would confuse h.1 with h.2.1.
    unless c.isIdent do
      if ← usesTerm proof constants c then return true else continue
    let some head := headIdent c | do
      if ← usesTerm proof constants c then return true else continue
    if let some decl := (← getLCtx).findFromUserName? head.getId then
      -- A hypothesis cited is used if the proof uses it or another copy of it, as a
      -- numbered display is a second name for the fact `this`.
      if proof.containsFVar decl.fvarId then return true
      if let some value := decl.value? then
        if ← usesLocalValue proof value then return true
      else if ← isProp decl.type then
        if ← usesFact proof #[decl] then return true
    else
      -- A name that is neither a hypothesis nor a result in scope is not used.
      try
        let constant ← realizeGlobalConstNoOverload head
        -- A definition is used directly or through its actual compiler equations.
        if (← getEnv).find? constant matches some (.defnInfo _) then
          if constants.contains constant ||
              (← definitionEquationsFor constant).any constants.contains then
            return true
          continue
        if constants.contains constant then return true
      catch _ => pure ()
  return false

/-- The first of `cited` that `proof` does not use, if there is one: a sentence that cites
several results says that its proof uses each, as `By X and Y` always has.
`written` is the justification as written, as for `usesCitation`. -/
def unusedCitation? (proof : Expr) (cited : Array Syntax) (written : Array Syntax := #[]) :
    TermElabM (Option Syntax) :=
  cited.findM? fun c => return !(← usesCitation proof #[c] written)

/-- What a justification that does not use `c`, one of `cited`, fails to do: the result cited,
or, of several, which one. -/
def unusedCitationMessage (c : Syntax) (cited : Array Syntax) : MessageData :=
  if cited.size == 1 then m!"the justification does not use the result cited for this claim"
  else m!"the justification does not use {c}, one of the results cited for this claim"

/--
Whether `claim` holds by unfolding definitions: it is a known fact with definitions
unfolded, unfolds to `True`, relates two sides that are equal by definition, or is a
conjunction or a claim for every value of such claims.
-/
partial def isDefinitional (claim : Expr) : MetaM Bool := withNewMCtxDepth do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if ← isProp decl.type <&&> isDefEq decl.type claim then return true
  -- A claim that unfolds to `True`, as a property of the empty environment does.
  if ← isDefEq claim (mkConst ``True) then return true
  let claim ← whnfR claim
  if let some (_, a, b) := claim.eq? then return ← isDefEq a b
  if let some (a, b) := claim.iff? then return ← isDefEq a b
  -- A conjunction holds by definition if each part does, and a claim for every value if it
  -- holds by definition for any one.
  if let some (a, b) := claim.and? then return ← isDefinitional a <&&> isDefinitional b
  if claim.isForall then
    return ← forallTelescopeReducing claim fun _ body => isDefinitional body
  return false

/-- Whether a hypothesis states `claim`, up to reducible unfolding: what `Recall` and `By
assumption` assert. -/
def isHypothesis (claim : Expr) : MetaM Bool := do
  for decl in ← getLCtx do
    unless ← isKnownDecl decl do continue
    if ← withReducible (isDefEq decl.type claim) then return true
  return false

/-- Whether `claim` restates `fact`: the same statement up to definitional unfolding. -/
def restates (fact claim : Expr) : MetaM Bool := do
  if ← isDefEq fact claim then return true
  -- An equation states the same either way round: "0 = T′(φ). In other words, φ ∈ null T′".
  let some (_, a, b) := (← instantiateMVars fact).consumeMData.eq? | return false
  isDefEq (← mkEq b a) claim

/-- Whether `claim` states the goal `target`: up to reducible unfolding for an unmarked
claim, so that a claim is never taken for the goal by surprise, or up to definitional
unfolding for one ending `as desired`, as a reader checks it. -/
def statesGoal (claim target : Expr) (unfold : Bool) : MetaM Bool :=
  if unfold then isDefEq claim target else withReducible (isDefEq claim target)

/-- Which tier resolved a fact lookup (`resolveKnownFact?` / `‹φ›`).
`structural` is the Definition's no-unfolding rule (`ArtaCore.quotedFact?`);
`reducible` unfolds reducible definitions; `assumption` falls back to Lean's
default-transparency `assumption`. -/
inductive QuotedFactTier where
  | structural
  | reducible
  | assumption
  deriving BEq, Repr

def QuotedFactTier.label : QuotedFactTier → String
  | .structural => "structural"
  | .reducible => "reducible"
  | .assumption => "assumption"

/-- The local context restricted to declarations the text knows (`isKnownDecl`), with any
assigned metavariables in their types instantiated so `ArtaCore.quotedFact?` sees the
same known hypotheses in the same newest-first order. -/
private def knownLocalContext : MetaM LocalContext := do
  let lctx ← getLCtx
  let mut known := lctx
  for decl in lctx do
    if !(← isKnownDecl decl) then
      known := known.erase decl.fvarId
    else if decl.type.hasMVar then
      let instType ← instantiateMVars decl.type
      known := known.modifyLocalDecl decl.fvarId (·.setType instType)
  return known

/-- Resolve `p` against known hypotheses in up to three tiers, newest first within each tier:
1. `structural`: the indexed checker's no-unfolding selector (`ArtaCore.quotedFact?`),
   called directly on the known local context;
2. `reducible`: newest-first lookup via `LocalContext.findDeclRevM?` at reducible transparency;
3. `assumption` (when `allowAssumption := true`): Lean's default-transparency `assumption`.

Both elaboration (`‹φ›`, `Claims`, `Structure`) and validation (`Validate`, `Certify`) call
this function (directly or via `knownFact?`). -/
def resolveKnownFact? (p : Expr) (allowAssumption : Bool := false) :
    MetaM (Option (LocalDecl × QuotedFactTier)) := do
  let p ← instantiateMVars p
  let lctx ← getLCtx
  let knownCtx ← knownLocalContext
  if let some decl ← ArtaCore.quotedFact? knownCtx p then
    if p.hasLevelMVar then
      unless ← withTransparency .none (isDefEq decl.type p) do
        discard <| withReducible (isDefEq decl.type p)
    return some (decl, .structural)
  if let some decl ← lctx.findDeclRevM? fun decl => do
      unless ← isKnownDecl decl do return none
      if ← withReducible (isDefEq decl.type p) then return some decl else return none then
    return some (decl, .reducible)
  if allowAssumption then
    if let some fvarId ← findLocalDeclWithType? p then
      if let some decl := lctx.find? fvarId then
        return some (decl, .assumption)
  return none

/-- The latest hypothesis stating `p`: first by the indexed checker's structural selector
(`ArtaCore.quotedFact?`), then up to reducible unfolding. -/
def knownFact? (p : Expr) : MetaM (Option LocalDecl) :=
  return (← resolveKnownFact? p (allowAssumption := false)).map (·.1)

/-- Trace `‹…›` fact lookups that reach Tier 3 (`assumption`). -/
initialize registerTraceClass `arta.quotedFact.fallback

/-- Trace every `‹…›` resolution with its tier (`structural`, `reducible`, `assumption`)
and source byte span, for per-site corpus audits. -/
initialize registerTraceClass `arta.quotedFact.tier

/-- Optional counter for `‹…›` lookups that reach Lean's `assumption` fallback. -/
initialize quotedFactFallbacks : IO.Ref (Option Nat) ← IO.mkRef none

/-- Resolve `‹φ›` in three tiers through `resolveKnownFact?`:
(1) structural selector (`ArtaCore.quotedFact?`, no unfolding),
(2) reducible lookup (`LocalContext.findDeclRevM?`),
(3) Lean's `assumption` fallback. -/
syntax (name := quotedFactTactic) &"arta_quoted_fact" : tactic

@[tactic quotedFactTactic] def evalQuotedFact : Tactic := fun stx =>
  liftMetaFinishingTactic fun mvarId => mvarId.withContext do
    mvarId.checkNotAssigned `assumption
    let target ← instantiateMVars (← mvarId.getType)
    match ← resolveKnownFact? target (allowAssumption := true) with
    | some (decl, tier) =>
      mvarId.assign decl.toExpr
      if ← isTracingEnabledFor `arta.quotedFact.tier then
        let fallbackRef ← getRef
        let ref := if stx.getPos?.isSome then stx else fallbackRef
        let start := (ref.getPos?.map (·.byteIdx)).getD 0
        let stop := (ref.getTailPos?.map (·.byteIdx)).getD 0
        let file ← getFileName
        let fileMap ← getFileMap
        let pos := match ref.getPos? with
          | some p => fileMap.toPosition p
          | none => { line := 0, column := 0 }
        trace[arta.quotedFact.tier] m!"tier={tier.label} file={file} pos={pos.line}:{pos.column} span={start}..{stop} target={← ppExpr target}"
      if tier == .assumption then
        if let some n ← quotedFactFallbacks.get then
          quotedFactFallbacks.set (some (n + 1))
        trace[arta.quotedFact.fallback] m!"`‹…›` fell back to `assumption` for{indentExpr target}"
    | none =>
      throwTacticEx `assumption mvarId ""

macro_rules
  | `(‹$type›) => `(((by arta_quoted_fact) : $type))

/-- The statement `p` and its parts, `a ∧ b ∧ …` read as definitions unfold, each with its
proof from `h : p`. -/
partial def statementParts (p h : Expr) : MetaM (Array (Expr × Expr)) := do
  let some (a, b) := (← whnf p).app2? ``And | return #[(p, h)]
  return #[(p, h)] ++ (← statementParts a (mkApp3 (mkConst ``And.left) a b h)) ++
    (← statementParts b (mkApp3 (mkConst ``And.right) a b h))

/-- A hypothesis stating `p`, or a part of it doing so, up to reducible unfolding: "e₁, …, eₙ
is a basis" when a hypothesis says that it is an orthonormal basis. The hypothesis, and the
proof of `p` from it. -/
def knownPart? (p : Expr) : MetaM (Option (LocalDecl × Expr)) := do
  if let some decl ← knownFact? p then return some (decl, decl.toExpr)
  for decl in ← getLCtx do
    if !(← isKnownDecl decl) || !(← isProp decl.type) then continue
    for (part, proof) in ← statementParts (← instantiateMVars decl.type) decl.toExpr do
      if ← withReducible (isDefEq part p) then return some (decl, proof)
  return none

/-- A proof of `p` that the context gives without a hypothesis stating it: an instance, as
`IsIso e.hom` for an isomorphism `e` or `CharZero ℝ`, or a field of a known variable's or
hypothesis's structure, as a path's continuity. -/
def knownByStructure? (p : Expr) : MetaM (Option Expr) := do
  if let some inst ← (try synthInstance? p catch _ => pure none) then return some inst
  let env ← getEnv
  for decl in ← getLCtx do
    unless ← isKnownDecl decl do continue
    let type ← whnf (← instantiateMVars decl.type)
    let some name := type.getAppFn.constName? | continue
    unless isStructure env name do continue
    for field in getStructureFieldsFlattened env name (includeSubobjectFields := false) do
      let some proj ← (try some <$> mkProjection decl.toExpr field catch _ => pure none)
        | continue
      let fieldType ← inferType proj
      if ← isProp fieldType <&&> withNewMCtxDepth (isDefEq fieldType p) then
        return some proj
  return none

/-- The hypothesis a proof of a part of it projects from (`And.left`, `And.right`), if it is
one. -/
partial def projectedFact? : Expr → Option FVarId
  | .fvar id => some id
  | .mdata _ e => projectedFact? e
  | e => if e.isAppOfArity ``And.left 3 || e.isAppOfArity ``And.right 3 then
      projectedFact? e.appArg! else none

/-- Whether `proof`, a justification given the reason `r`, uses it: `r` itself, a copy of it,
or, for a reason that is part of a hypothesis, its proof from the hypothesis, as `h.1` for
`Because p` with `h : p ∧ q`. -/
def usesReason (proof : Expr) (r : LocalDecl) (reasonProof : Expr) : MetaM Bool := do
  if ← usesFact proof #[r] then return true
  let reasonProof ← instantiateMVars reasonProof
  unless (projectedFact? reasonProof).isSome do return false
  -- The projection fallback must use the same dependency view as the fresh reason:
  -- a source reference in a discarded binding does no work.
  let proof ← dependencyView (← withoutUnusedBindings (← instantiateMVars proof))
  return (proof.find? (· == reasonProof)).isSome

/-- What a consequence word, `Thus`, `Hence`, `So`, asserts of the proof of the step it begins,
which fails unless the proof uses one of `recent`, the facts of the argument so far. The words
assert it before every move that has a proof. -/
def consequenceFailure (proof : Expr) (recent : Array LocalDecl) : MetaM (Option MessageData) := do
  unless ← usesFact proof recent do
    return m!"this sentence presents its claim as a consequence of what precedes it, but its \
      justification uses none of the facts of the argument so far. If the claim does not follow \
      from them, begin the sentence with Also, Note, or Then."
  return none

/-- The variables defined since the latest fact `fact?`, which `This implies` and `That is` skip
(`definitionEquations`), whose equations follow it in the context. -/
def definedSince (fact? : Option LocalDecl) : MetaM (Array Expr) := do
  let definitions ← definitionEquations.get
  let mut defined := #[]
  let mut after := fact?.isNone
  for decl in ← getLCtx do
    if fact?.any (·.fvarId == decl.fvarId) then
      after := true
      continue
    unless after && definitions.contains decl.fvarId do continue
    if let some (_, x, _) := (← instantiateMVars decl.type).eq? then
      if x.isFVar then defined := defined.push x
  return defined

/-- A variable defined since the latest fact that `claim` does not mention. A sentence that
speaks of the latest fact skips the definitions made after it, so each must be one made for its
claim: Axler's "Let d denote the number of indices k such that λₖ = 0. The
conclusion of the previous paragraph implies that dim range T ≥ n − d" (8.31). -/
def unmentionedDefinition? (fact? : Option LocalDecl) (claim : Expr) : MetaM (Option Expr) := do
  let claim ← instantiateMVars claim
  return (← definedSince fact?).find? (!claim.containsFVar ·.fvarId!)

/-- What is reported of a sentence that skips the definition of `x` without mentioning it. -/
def unmentionedDefinitionMessage (x : Expr) : MessageData :=
  m!"this sentence speaks of the fact before the definition of {x}, skipping it, but its claim \
    does not mention {x}: a definition made between a fact and the sentence that speaks of it \
    must be one the claim uses"

/-- Whether a fact counts as an equation for "the equation above": an equation or `≠`, perhaps for
every value of some variables, "p(z) = … for all z". -/
def statesEquation : Expr → Bool
  | .forallE _ _ body _ => statesEquation body
  | .mdata _ e => statesEquation e
  | e => e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3

/-- The fact `the equation above` cites: the latest equation or inequation of the argument,
excluding equations generated by local definitions. Shared by native reason checking and
the strict reader's resolved reason view. -/
def equationAbove? : MetaM (Option LocalDecl) := do
  let definitions ← definitionEquations.get
  let mut found := none
  for decl in ← getLCtx do
    if decl.isImplementationDetail || definitions.contains decl.fvarId then continue
    if statesEquation (← instantiateMVars decl.type) then found := some decl
  return found

/--
Why the word's assertion about a claim and its proof fails, if it does, given the latest
fact and the facts of the argument when the sentence began, and whether the sentence cites
a result. "Clearly", checked per link by the stock oracle, is not decided here.
-/
def wordFailure (word : Word) (fact? : Option LocalDecl) (recent : Array LocalDecl)
    (proof claim : Expr) (cites : Bool) : MetaM (Option MessageData) := do
  match word with
  | .note | .clearly => return none
  | .consequence => consequenceFailure proof recent
  | .latest =>
    let some fact := fact? | return m!"this sentence presents its claim as following from the \
      latest fact, but there is none"
    unless ← usesFact proof #[fact] do
      return m!"this sentence presents its claim as following from the latest \
        fact{indentExpr fact.type}\nbut its justification does not use it"
    if let some x ← unmentionedDefinition? fact? claim then
      return unmentionedDefinitionMessage x
    return none
  | .equation =>
    -- "The equation above": the latest fact that is an equation, whatever followed it. A
    -- displayed chain of equations ending in `≠`, as Axler's "φ(T^{m−j−1}v) = cⱼφ(T^{m−1}u) ≠ 0"
    -- in 8.45, which "The equation above shows" then cites, leaves a fact `a ≠ c`, which counts.
    let some equation ← equationAbove? | return m!"this sentence presents its claim as following from \
      the equation above, but there is none"
    unless ← usesFact proof #[equation] do
      return m!"this sentence presents its claim as following from the equation above{indentExpr equation.type}\nbut its justification does not use it"
    return none
  | .definition =>
    unless ← isDefinitional claim do
      return m!"this sentence says its claim holds by definition, but the claim is \
        neither a known fact with definitions unfolded nor a relation between sides equal by \
        definition"
    return none
  | .recall =>
    unless cites || (← isHypothesis claim) do
      return m!"this sentence presents its claim as a known fact, a hypothesis (`Recall that`, \
        `By hypothesis`), but no hypothesis states it, and it cites no result; a consequence of \
        a hypothesis, as an instance of it, cites it: `By h, q`"
    return none
  | .induction =>
    let hypotheses ← Cases.inductionHypotheses
    if hypotheses.isEmpty then
      return m!"this sentence cites the induction hypothesis, but no induction is in progress"
    unless ← usesFact proof hypotheses do
      return m!"this sentence presents its claim as following from the induction hypothesis\
        {indentExpr hypotheses[0]!.type}\nbut its justification does not use it"
    return none
  | .restatement =>
    let some fact := fact? | return m!"this sentence restates the preceding fact, but there is none"
    unless ← restates fact.type claim do
      return m!"this sentence restates the preceding fact{indentExpr fact.type}\n\
        but the claim is not that statement with definitions unfolded"
    if let some x ← unmentionedDefinition? fact? claim then
      return unmentionedDefinitionMessage x
    return none

/-- Whether the stock oracle, `inspection`, closes `claim`; leaves no trace. For callers
outside a tactic, such as the validator. A limit that stops it is thrown on, as `isEvident` does. -/
def inspects (claim : Expr) : TermElabM Bool := do
  let saved ← saveState
  let goal ← mkFreshExprMVar claim
  -- Within the budget the text's own check had (`withEvidenceBudget`).
  let closed ← tryCatchRuntimeEx
      (withEvidenceBudget do
        let remaining ← Tactic.run goal.mvarId! <| Tactic.withoutRecover <|
          Tactic.evalTactic (← `(tactic| inspection))
        pure remaining.isEmpty)
      fun error => do
        saved.restore
        if let some limit := ResourceLimit.ofException? error then throwError (undecidedStep limit)
        return false
  saved.restore
  return closed

/-! ## The assertions that run the stock oracle -/

/-- Whether the stock oracle closes `claim` (`isEvident`); leaves no trace. -/
def closesByInspection (claim : Expr) : TacticM Bool := do
  let saved ← saveState
  let closed ← isEvident (← mkFreshExprMVar claim).mvarId!
  saved.restore
  return closed

/-- A proof of `p` by inspection, if there is one (`isEvident`). -/
def proofByInspection? (p : Expr) : TacticM (Option Expr) := do
  let goal := (← mkFreshExprMVar p).mvarId!
  unless ← isEvident goal do return none
  return some (← instantiateMVars (mkMVar goal))

end Arta
