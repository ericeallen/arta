import ArtaReader.Preamble
import ArtaReader.Plumbing
import ArtaReader.StandingTable

/-!
# The validator reads a statement

A theorem stated under a heading (`ArtaReader.Theorems`) is declared from ArtaReader's own reading of
its text: which preamble variables are implicit, which suppositions are instances, whether `x ∈ T`
is a type or a set. So the validator checks the statement as it checks a proof, independently of
that reading, in two parts:

1. **The proposition.** The statement's syntax is read again here, with nothing of
   `Preamble`'s functions: each variable a `∀`, each predicate binding a `∀` over a type (`x ∈ T`
   with `T` a type, `x ⊆ T` as `Set T`) or `∀ x, x ∈ S → …`, each supposition a `∀ _ : p`, then the
   conclusion, a formula like any other, its words read by the word formulas' elaborators
   (`ArtaReader/WordFormulas.lean`). The proposition elaborated from it must be the theorem's type up
   to the kinds and names of binders.
2. **The kinds.** Read from the theorem's type alone: among the statement's parameters, a
   variable is implicit exactly when a later parameter's type mentions it, and a hypothesis is an
   instance exactly when its type is a class.
3. **The premises.** Every premise of a theorem comes from text the reader sees. The section variables a theorem takes beyond
   its statement's parameters were introduced by a `Throughout`, by a citation, or are plumbing
   (`ArtaReader.Plumbing`); a hypothesis or a structure from the Lean setup, `variable [Fact (1 =
   2)]` or `variable (h : 2 = 3)` with `include h`, is refused, with what to write instead
   (`setupRefusal`). A theorem with a Lean header is checked so too (`checkSetup`).

What is shared with the elaborator is the grammar: the node kinds of `ArtaReader.Preamble`'s syntax
and the positions of their children, and the meaning of the words in formulas, which every reader
of a formula shares. `satisfies_binder_pred%` reads a binder predicate, before its variable is bound
(`ArtaReader.Bounds`).
-/

namespace Arta.StatementCheck

open Lean Meta Elab Term

/-- A part of a statement's preamble, as the validator reads it. -/
inductive Part where
  | variable (x : Ident) (type? : Option Syntax)
  | predicate (x : Ident) (pred : Syntax)
  /-- A hypothesis, with the name the text gives it, which a noted fact's justification may cite. -/
  | hypothesis (p : Syntax) (name? : Option Name := none)
  /-- A fact the preamble notes, which gives no parameter (`Preamble.notedSentence`). -/
  | noted (fact : Preamble.NotedFact)
  deriving Inhabited

/-- The parts of a binding with `names` and `stated?`. -/
def bindingParts (names : Array Ident) (stated? : Option Syntax) : Array Part :=
  names.map fun x => match stated? with
    | none => .variable x none
    | some stated =>
      if stated.isOfKind ``Preamble.typeBinding then .variable x (some stated[1])
      else .predicate x stated[0]

/-- The parts of a `Let`'s items (`Preamble.Item`), as the validator reads them. -/
def itemParts (items : Array Preamble.Item) : Array Part :=
  items.map fun
    | .typed x type? _ => .variable x (type?.map (·.raw))
    | .predicate x pred _ => .predicate x pred
    | .supposed p name? => .hypothesis p (name?.map (·.getId))
    | .noted fact => .noted fact

/-- The parts of a statement's preamble, `body[0]`, in order. A noun phrase of a `Let`, as `Let V
be a vector space over F`, is read by the one reader of noun phrases, the elaborator's
(`Preamble.groupItems`), as is a sentence another module declares (`@[preamble_items]`): what is
independent here is the reading of `Let`'s names, types and predicates, and of `Suppose`. -/
def partsOf (body : Syntax) : TermElabM (Array Part) :=
  body[0].getArgs.flatMapM fun sentence => do
    if sentence.isOfKind ``Preamble.letSentence then
      let binders := sentence[1]
      let groups ← (Binders.groupsOf binders).flatMapM fun g => do
        match g.domain with
        | .noun .. => return itemParts (← Preamble.groupItems binders g)
        | _ =>
          let (names, stated?) := Preamble.bindingParts g.ref
          return bindingParts names stated?
      return groups ++ ((Binders.suchThat? binders).map (fun p => Part.hypothesis p.raw)).toArray
    else if sentence.isOfKind ``Preamble.supposeSentence then
      return ← sentence[2][0].getSepArgs.mapM fun item => do
        let name? ← item[1].getOptional?.mapM fun clause => namedHypothesis clause[4]
        return .hypothesis item[0] name?
    else if sentence.isOfKind ``Preamble.notedSentence then
      return #[.noted (← Preamble.notedFactOf sentence)]
    else
      let some items ← Preamble.registeredItems? sentence | return #[]
      return itemParts items

/-- The type `x` ranges over when its predicate is `∈ T` or `⊆ T` with `T` a type: `T`, or
`Set T`. -/
def rangeType? (pred : Syntax) : TermElabM (Option Expr) := do
  unless pred.getNumArgs == 2 && pred[0].isAtom do return none
  let relation := pred[0].getAtomVal.trimAscii.toString
  unless relation == "∈" || relation == "⊆" do return none
  let saved ← saveState
  let type? ← Unanswered.trial? do
      let t ← instantiateMVars (← withSynthesize (elabTerm pred[1] none))
      let type ← whnfR (← inferType t)
      if type.isSort then pure (some t)
      else
        let some carrier ← coerceToSort? t | pure none
        let collection ← withNewMCtxDepth do
          let element ← mkFreshTypeMVar
          let membership := mkApp2 (← mkConstWithFreshMVarLevels ``Membership) element type
          return (← synthInstance? membership).isSome
        pure (if collection then none else some carrier)
  match type?.join with
  | none => saved.restore (restoreInfo := true); return none
  | some t =>
    if relation == "∈" then return some t
    return some (← instantiateMVars (← withSynthesize (elabType (← `($(mkCIdent `Set) $(⟨pred[1]⟩))))))

/-- `p` elaborated as a proposition here. -/
def elabProp (p : Syntax) : TermElabM Expr := do
  instantiateMVars (← withSynthesize (withoutErrToSorry (elabType p)))

/-- `k` under the variable `x` of type `type`, then `∀` over it. -/
def forallOver (x : Name) (type : Expr) (k : TermElabM Expr) : TermElabM Expr := do
  let type ← instantiateMVars type
  withLocalDeclD x type fun v => do
    let body ← instantiateMVars (← k)
    mkForallFVars #[v] body

/-- The proposition a conclusion states, read here: its formula, without `Then`. -/
def conclusionType (conclusion : Syntax) : TermElabM Expr :=
  elabProp (Preamble.conclusionBody conclusion)

/-- The proof of a noted fact `fact`, the proposition `p`, read here: its justification elaborated as
a proof of `p` within what the book permits (`Prerequisites.judgeJustification`), and refused unless
it is one, admits nothing, uses each result and hypothesis `By` cites, and uses nothing the book does
not permit. Where the text writes no justification, an admitted proof, which `arta-lean check` refuses
as an unjustified sentence; since a statement means the same whatever proves its noted facts, the
comparison is unaffected. -/
def notedProof (fact : Preamble.NotedFact) (p : Expr) : TermElabM Expr := do
  let some j := fact.justification? | mkSorry p (synthetic := false)
  let judged ← IO.mkRef (none : Option (Expr × Array Prerequisites.Refusal))
  let goal ← mkFreshExprSyntheticOpaqueMVar p
  try
    discard <| Tactic.run goal.mvarId! do
      judged.set (some (← Prerequisites.judgeJustification j p
        (withSynthesize (withoutErrToSorry (Tactic.elabTermEnsuringType j p)))))
  catch e =>
    throwErrorAt j m!"the justification of the noted fact{indentExpr p}\ndoes not prove it: \
      {e.toMessageData}"
  let some (proof, unpermitted) ← judged.get | throwErrorAt j "the noted fact was not read"
  let proof ← instantiateMVars proof
  if proof.hasSorry || proof.hasExprMVar then
    throwErrorAt j m!"the justification of the noted fact{indentExpr p}\nadmits it"
  unless unpermitted.isEmpty do
    throwErrorAt j (← Prerequisites.unpermittedMessage
      m!"the justification of the noted fact{indentExpr p}\n" unpermitted)
  for c in fact.cited do
    unless ← usesCitation proof #[c] #[j] do
      throwErrorAt c m!"the justification of the noted fact{indentExpr p}\ndoes not use {c}, which \
        its sentence cites"
  return proof

/-- The proposition a statement states, read here, and how many parameters its preamble gives:
a variable one, a predicate binding over a set two (`x` and its hypothesis), a supposition one. -/
def statementType (body : Syntax) : TermElabM (Expr × Nat) := do
  let count ← IO.mkRef 0
  let rec go : List Part → TermElabM Expr
    | [] => conclusionType body[1]
    | .variable x type? :: rest => do
      count.modify (· + 1)
      let t ← match type? with
        | some type => elabType type
        | none => mkFreshTypeMVar
      forallOver x.getId t (go rest)
    | .predicate x pred :: rest => do
      if let some type ← rangeType? pred then
        count.modify (· + 1)
        forallOver x.getId type (go rest)
      else
        count.modify (· + 2)
        forallOver x.getId (← mkFreshTypeMVar) do
          let condition ← elabProp (← `(satisfies_binder_pred% $x $(⟨pred⟩)))
          forallOver (Preamble.hypothesisName x).getId condition (go rest)
    | .hypothesis p name? :: rest => do
      count.modify (· + 1)
      forallOver (← name?.getDM (mkFreshUserName `h)) (← elabProp p) (go rest)
    | .noted fact :: rest => do
      -- A noted fact gives no parameter: its proposition and its justification are read here,
      -- the justification must prove it and use what `By` cites, and the fact is reduced out of
      -- what follows, its proof in place of its local.
      let p ← elabProp fact.formula
      let proof ← notedProof fact p
      let name := (fact.name?.map (·.getId)).getD `this
      withLetDecl name p proof fun x => do
        let body ← instantiateMVars (← go rest)
        match ← mkLetFVars #[x] body with
        | .letE _ _ value body _ => return body.instantiate1 value
        | e => return e
  let e ← go (← partsOf body).toList
  Term.synthesizeSyntheticMVarsNoPostponing
  return (← instantiateMVars e, ← count.get)

/-- `e` without its metadata. -/
def withoutMetadata (e : Expr) : CoreM Expr :=
  Core.transform e (pre := fun
    | .mdata _ e => return .visit e
    | _ => return .continue)

/-- How many `∀`s `e` begins with. -/
def forallDepth : Expr → Nat
  | .forallE _ _ b _ => forallDepth b + 1
  | _ => 0

/-- The binder kind the implicit rule gives the parameter `x` of `params`, the `i`th: a variable is
implicit exactly when a later parameter's type mentions it; a hypothesis is an instance exactly
when its type is a class. -/
def expectedKind (params : Array Expr) (i : Nat) : MetaM BinderInfo := do
  let x := params[i]!
  let type ← inferType x
  -- A supposition that is a class is an instance, a proposition or a structure such as `VectorSpace
  -- V F`, which `Let V be a vector space over F` supposes.
  if (← isClass? type).isSome then return .instImplicit
  if ← isProp type then return .default
  let later ← (params.extract (i + 1) params.size).mapM fun y => do
    instantiateMVars (← inferType y)
  return if later.any (·.containsFVar x.fvarId!) then .implicit else .default

/-! ## The premises: what the Lean setup may give a theorem -/

/-- Whether `type` is a type, or a family of types, `X → Type u`: a variable of it assumes
nothing. -/
def isTypeFamily (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ body => return (← whnf body).isSort

/-- Whether a variable of the type `type` states no fact: with its definitions unfolded, `type` is
a function type whose domain is no proposition and whose parts state none, or a named type, an
inductive or a structure as `ℕ`, `Fin n` or `Tournament k`, none of whose arguments is a proof or a
predicate. `{k : ℕ // k = 0}`, or a definition that unfolds to it, states one. A structure's own
axioms are part of its definition, which the text gives. -/
partial def statesNoFact (type : Expr) : MetaM Bool := do
  let type ← whnfD type
  match type with
  | .forallE n domain body bi =>
    if ← isProp domain then return false
    unless ← statesNoFact domain do return false
    withLocalDecl n bi domain fun x => statesNoFact (body.instantiate1 x)
  | .sort _ => return true
  | _ =>
    if ← isProp type then return false
    match type.getAppFn with
    | .fvar _ => return true
    | .const c _ =>
      if c == ``Subtype then return false
      type.getAppArgs.allM fun arg => do
        let argType ← whnfD (← inferType arg)
        if ← isProp argType then return false
        forallTelescopeReducing argType fun _ result => return !result.isProp
    | _ => return false

/-- Whether instance synthesis finds an instance of `type` without the section variable `x` and
the other variables of the Lean setup, from the global instances, those of `kept` (the standing
and cited ones), and classical logic: a setup instance that the statement does not use then
assumes nothing, as `[DecidableEq ι]` does not. -/
def derivableWithout (x : Expr) (kept : Array Expr) (type : Expr) : MetaM Bool := do
  withLocalDeclD `classical (← inferType (mkConst ``Classical.propDecidable)) fun classical => do
    let locals := (← getLocalInstances).filter fun i => i.fvar != x && kept.contains i.fvar
    let locals := locals.push { className := ``Decidable, fvar := classical }
    withReader (fun ctx => { ctx with localInstances := locals }) do
      return (← synthInstance? type).isSome

/-- Whether reading the statement again by `elaborate`, with the section variable `x` replaced by
a variable of the same name whose type is unknown, gives that variable `x`'s type: then the
statement's own words determine it, as `Matches J …` determines `J`, and the reader sees what `x`
ranges over. -/
def determines (elaborate : TermElabM Unit) (x : Expr) : TermElabM Bool := do
  let saved ← saveState
  try
    let type ← instantiateMVars (← inferType x)
    let unknown ← mkFreshTypeMVar
    withLocalDeclD (← x.fvarId!.getUserName) unknown fun _ => do
      elaborate
      let found ← instantiateMVars unknown
      if found.hasExprMVar then return false
      isDefEq found type
  catch _ => return false
  finally saved.restore (restoreInfo := true)

/-- Why the theorem may not take the section variable `x` of the Lean setup, its premise, or
none if it may: `x` is a type variable, a variable whose type states no fact
(`statesNoFact`) or which `elaborate?`, reading the statement, determines (any, where the
statement cannot be read again), or an instance of a plumbing class, which the statement uses
(`usedByStatement`) or which assumes nothing (`derivableWithout`, given the standing and cited
variables `kept`). A hypothesis, a structure, and a property are premises, which the reader must
see: each is refused with the sentence that states it. -/
def setupRefusal (x : Expr) (usedByStatement : Bool) (kept : Array Expr)
    (elaborate? : Option (TermElabM Unit)) : TermElabM (Option MessageData) := do
  let type ← instantiateMVars (← inferType x)
  let name := (← x.fvarId!.getUserName).eraseMacroScopes
  -- Shown on one line, in this context, as the text would write it.
  let shown := (← ppExpr type).pretty 1000
  if (← Cited.citedClass? type).isSome then
    return some m!"the theorem assumes `{shown}`, which only the Lean setup states (`variable` \
      and `include`): introduce it with a `(cited: …)` heading in this section so the reader \
      sees the cited result"
  if let some cls ← isClass? type then
    if usedByStatement then
      if Plumbing.isPlumbingClass (← getEnv) cls then return none
      return some m!"the theorem assumes `{shown}`, which only the Lean setup states (a \
        `variable`), so the reader never sees it: state it with a phrase, in the statement or \
        in a standing assumption, `Throughout, let …`. A setup `variable` holds plumbing only, \
        an instance of a class registered with `plumbing_class`"
    if ← derivableWithout x kept type then return none
    return some m!"the theorem assumes `{shown}`, which only the Lean setup states (a \
      `variable`) and its statement never uses, so it is a premise the reader never sees: state \
      it, `Suppose …` in the statement or `Throughout, suppose …`, or remove it from the setup"
  if ← isProp type then
    return some m!"the theorem assumes `{name} : {shown}`, which only the Lean setup states \
      (`variable` and `include`), so the reader never sees it: state it, `Suppose {shown}` in \
      the statement or `Throughout, suppose {shown}`"
  if ← isTypeFamily type then return none
  if ← statesNoFact type then return none
  let some elaborate := elaborate? | return none
  if ← determines elaborate x then return none
  return some m!"the theorem's variable `{name}` has the type `{shown}`, which only the Lean \
    setup gives and its statement does not determine: introduce it in the text, `Let {name} : \
    {shown}` in the statement or `Throughout, let {name} : {shown}`"

/-- The refusals of the Lean setup's variables among `included`, the section variables a theorem
takes, in order, whose unique ids are `uids` (`setupRefusal`): `rest` is the theorem's type after
them, whose mentions are its statement's uses, and `elaborate?` reads the statement again. -/
def setupRefusals (env : Environment) (included : Array (Expr × Name)) (rest : Expr)
    (elaborate? : Option (TermElabM Unit)) : TermElabM (Array MessageData) := do
  let kept := included.filterMap fun (x, uid) =>
    if Standing.isStandingVariable env uid || Cited.isCitedVariable env uid then
      some x else none
  let mut found := #[]
  for (x, uid) in included do
    if Standing.isStandingVariable env uid || Cited.isCitedVariable env uid then continue
    let others ← included.filterMapM fun (y, _) => do
      if y == x then return none
      return some (← instantiateMVars (← inferType y))
    let used := rest.containsFVar x.fvarId! || others.any (·.containsFVar x.fvarId!)
    if let some why ← setupRefusal x used kept elaborate? then found := found.push why
  return found

/-- The words for a binder kind. -/
def kindWords : BinderInfo → String
  | .implicit => "implicit, `{x}`"
  | .instImplicit => "an instance, `[x]`"
  | .strictImplicit => "strict implicit, `⦃x⦄`"
  | .default => "explicit, `(x)`"

/-- A book may take a cited result itself as a premise, but may not package it in another
premise, nor suppose it inside the statement's conclusion: the report's class hypotheses must be
the hypotheses the statement actually takes (`Cited.packagedPremises`). Standing and heading
parameters are checked by the same walk. -/
def citedPremiseRefusals (type : Expr) : MetaM (Array MessageData) := do
  unless ← Prerequisites.inBook do return #[]
  return (← Cited.packagedPremises type).map fun reason => m!"{reason}"

/-- A statement as the validator reads it. -/
structure Reading where
  /-- The proposition that the text states. -/
  statement : Expr
  /-- How many parameters its preamble gives (`statementType`). -/
  count : Nat
  /-- The section's variables that the theorem takes besides, each with its unique id. -/
  included : Array (Expr × Name)
  /-- The proposition over those variables too: the theorem's type, as the text writes it. -/
  stated : Expr

/-- The proposition that the header of a `theorem`, `binders : type`, states, elaborated here as Lean does. -/
def headerType (signature : Syntax) : TermElabM Expr :=
  elabBinders signature[0].getArgs fun xs => do
    let type ← elabType signature[1][1]
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars (← mkForallFVars xs type)

/-- The proposition `stated` over the section's variables that the theorem of the type `type`, which it declares, takes
besides, and these, each with its unique id; or why that is not the theorem's type. The context holds the section's
variables `sections` (as the validator's `runTermElabM` gives them), whose unique ids are `uids`. -/
def overSections (stated type : Expr) (sections : Array Expr) (uids : Array Name) :
    TermElabM (Except MessageData (Expr × Array (Expr × Name))) := do
  -- The theorem's leading parameters beyond the statement's are the section variables it
  -- includes, by name, in the section's order: anonymous instance variables, `[Field F]
  -- [AddCommGroup V]`, all have the name `inst`, so each is the next variable of its name.
  let extra := forallDepth type - forallDepth stated
  let names := (Id.run do
    let mut names := #[]
    let mut e := type
    for _ in [0:extra] do
      let .forallE n _ b _ := e | break
      names := names.push n
      e := b
    return names)
  let mut included := #[]
  let mut next := 0
  for n in names do
    -- In the section's order, by the exact name first: hygienic section variables, as a cited
    -- result's, share their name without macro scopes.
    let mut found := none
    for i in [next:sections.size] do
      if found.isNone && (← sections[i]!.fvarId!.getUserName) == n then
        found := some i
    if found.isNone then
      for i in [next:sections.size] do
        if found.isNone &&
            (← sections[i]!.fvarId!.getUserName).eraseMacroScopes == n.eraseMacroScopes then
          found := some i
    match found with
    | some i =>
      included := included.push (sections[i]!, uids[i]!)
      next := i + 1
    | none => return .error m!"the statement the text states,{indentExpr stated}\nis not the \
        theorem's,{indentExpr type}"
  let stated ← instantiateMVars (← mkForallFVars (included.map (·.1)) stated)
  -- `==` reads neither the names of binders nor their kinds.
  unless (← withoutMetadata stated) == (← withoutMetadata type) || (← isDefEq stated type) do
    return .error m!"the statement the text states,{indentExpr stated}\nis not the theorem's,\
      {indentExpr type}"
  return .ok (← instantiateMVars stated, included)

/-- Read the statement `body`, which declares a theorem of the type `type`, in a context holding the
section's variables `sections`, whose unique ids are `uids` (`overSections`); or why it does not state that type, and
where. -/
def read (body : Syntax) (type : Expr) (sections : Array Expr) (uids : Array Name) :
    TermElabM (Except (Syntax × MessageData) Reading) := do
  if let some problem := Preamble.openingProblem? (← getFileMap).source body then
    return .error problem
  let (statement, count) ← try statementType body
    catch e =>
      Unanswered.rethrow e
      return .error (body, m!"the validator could not read the statement: {e.toMessageData}")
  match ← overSections statement type sections uids with
  | .error why => return .error (body, why)
  | .ok (stated, included) => return .ok { statement := ← instantiateMVars statement, count, included, stated }

/-- Check the statement `body` against the type of the theorem it declares, `type`, in a context
holding the section's variables `sections` (as the validator's `runTermElabM` gives them): the
proposition, then the kinds of the statement's parameters. Each mismatch, with where it is. -/
def check (body : Syntax) (type : Expr) (sections : Array Expr) (uids : Array Name) :
    TermElabM (Array (Syntax × MessageData)) := do
  let { statement, count, included, .. } ← match ← read body type sections uids with
    | .ok reading => pure reading
    | .error problem => return #[problem]
  -- The premises: what the theorem takes from the Lean setup.
  let premises ← setupRefusals (← getEnv) included statement (some (discard <| statementType body))
  -- The kinds, from the theorem's type alone.
  let extra := included.size
  forallBoundedTelescope type (some (extra + count)) fun xs _ => do
    let params := xs.extract extra xs.size
    let mut found := (premises ++ (← citedPremiseRefusals type)).map (body, ·)
    for x in params, i in [0:params.size] do
      let expected ← expectedKind params i
      let actual ← x.fvarId!.getBinderInfo
      unless expected == actual do
        found := found.push (body, m!"the parameter `{← x.fvarId!.getUserName}` of the theorem \
          is {kindWords actual}, but the statement makes it {kindWords expected}: a variable is \
          implicit exactly when a later parameter's type mentions it, and a supposition is an \
          instance exactly when it is a class")
    return found

/-- The refusals of the Lean setup's variables that a theorem with a Lean header, `theorem name
binders : type`, takes (`setupRefusals`). They are the leading parameters of its type `type`
that are section variables, matched in the section's order by name and type, `sections` the
section variables and `uids` their unique ids; `elaborate?` reads the header again. -/
def checkSetup (type : Expr) (sections : Array Expr) (uids : Array Name)
    (elaborate? : Option (TermElabM Unit)) : TermElabM (Array MessageData) := do
  let mut rest := type
  let mut included := #[]
  let mut next := 0
  repeat
    let .forallE n t b _ := rest | break
    let mut found := none
    for i in [next:sections.size] do
      if found.isNone then
        let name ← sections[i]!.fvarId!.getUserName
        if name.eraseMacroScopes == n.eraseMacroScopes then
          if ← isDefEq t (← inferType sections[i]!) then found := some i
    let some i := found | break
    included := included.push (sections[i]!, uids[i]!)
    next := i + 1
    rest := b.instantiate1 sections[i]!
  return (← setupRefusals (← getEnv) included rest elaborate?) ++
    (← citedPremiseRefusals type)

end Arta.StatementCheck
