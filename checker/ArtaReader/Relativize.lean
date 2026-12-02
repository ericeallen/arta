import Lean

/-!
# Relativization, and building a structure's value

A structure's data and axioms say what a set with operations must satisfy.
Two constructions are read off a structure's declaration rather than
written for each structure:

- **Relativization** (`relativize`). For `U` a set in a carrier `V` that carries the structure,
  "U, with the operations of V, is a …" is the proposition: every operation of `V` is closed on
  `U`, and every axiom holds with its quantifiers over `V` restricted to `U`. The clauses are read
  from the structure's fields in order (`getStructureFieldsFlattened`): a data field gives a
  closure condition, read from its type, and a proposition its restriction.
- **A structure's value** (`build`). A structure is built by walking its constructor, a value
  supplied for each field or each parent structure. An instance on a subtype is built so, its
  operations the carrier's restricted to the subtype (`subtypeOperation`) and its axioms the
  relativized ones carried to the subtype (`toSubtype`).

**What is restricted.** The carrier is abstracted to a variable `X` before anything is read, so
that the carrier's values are told apart from other values by their position in the structure,
never by their type: a structure on `ℚ` over the scalars `ℚ` restricts its vectors, not its
scalars. A value of a type built from the carrier is restricted through its type
(`condition?`): an element of `X` is in `U`; a function into `X` takes its values in `U` where
its arguments are restricted; a pair has both parts restricted; a set of elements of `X` lies in
`U`. A quantifier over such a type is restricted by the condition; an existential gains it as a
conjunct. So relativization reads higher-order signatures too (an operation taking a sequence
`ℕ → X`, an axiom quantifying over subsets); dependent operation types and dependent proof
quantifiers whose domain changes are refused.

**Subtype instances project their proofs**: each operation
and axiom of the instance is built from a projection of the proof of the relativized proposition,
never by destructuring it around the data, which would leave an eliminator between the data and
its uses and block definitional unfolding (`(x + y : U) = x.val + y.val` by `rfl`). The subtype
construction handles first-order operations; a higher-order one is refused with its reason.
-/

namespace Arta.Relativize

open Lean Meta

/-! ## What a value must satisfy -/

/-- Whether `type` is `Set α`, and if so `α`. Read by name, so that ArtaReader, which depends on Lean's
core alone, needs no import of `Set`. -/
def setElement? (type : Expr) : Option Expr :=
  if type.isAppOfArity `Set 1 then some type.appArg! else none

/-- The condition a value of `type` must satisfy to be a value of the relativized structure, as a
predicate `fun v => …`, where `carrier` is the carrier (a variable) and `inSubset` the predicate of
being in the subset; none if every value of `type` is one (see the module's description). -/
partial def condition? (carrier inSubset type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR type
  if ← isDefEq type carrier then return some inSubset
  if let some element := setElement? type then
    let some inner ← condition? carrier inSubset element | return none
    return some (← withLocalDeclD `S type fun s => withLocalDeclD `x element fun x => do
      let body ← mkArrow (← mkAppM ``Membership.mem #[s, x]) (inner.beta #[x])
      mkLambdaFVars #[s] (← mkForallFVars #[x] body))
  match type with
  | .forallE name domain body binderInfo =>
    if body.hasLooseBVar 0 then
      if (← condition? carrier inSubset domain).isSome || body.containsFVar carrier.fvarId! then
        throwError "cannot relativize a value of the dependent type {type}"
      return none
    let some result ← condition? carrier inSubset body | return none
    let argument? ← condition? carrier inSubset domain
    return some (← withLocalDeclD `f type fun f => withLocalDecl name binderInfo domain fun a => do
      let value := result.beta #[mkApp f a]
      let body ← match argument? with
        | some condition => mkArrow (condition.beta #[a]) value
        | none => pure value
      mkLambdaFVars #[f] (← mkForallFVars #[a] body))
  | _ =>
    if type.isAppOfArity ``Prod 2 then
      let first? ← condition? carrier inSubset type.appFn!.appArg!
      let second? ← condition? carrier inSubset type.appArg!
      if first?.isNone && second?.isNone then return none
      return some (← withLocalDeclD `p type fun p => do
        let part (condition? : Option Expr) (projection : Name) : MetaM Expr := do
          match condition? with
          | some condition => pure (condition.beta #[← mkAppM projection #[p]])
          | none => pure (mkConst ``True)
        mkLambdaFVars #[p] (← mkAppM ``And #[← part first? ``Prod.fst, ← part second? ``Prod.snd]))
    if type.containsFVar carrier.fvarId! then
      throwError "cannot relativize a value of the type {type}, which is built from the carrier \
        in a way ArtaReader does not read (an element, a function, a pair or a set of elements)"
    return none

/-- `body` under a quantifier over `x`, restricted by `condition?`: `∀ x, c x → body`. -/
def forallRestricted (x : Expr) (condition? : Option Expr) (body : Expr) : MetaM Expr := do
  let body ← match condition? with
    | some condition => mkArrow (condition.beta #[x]) body
    | none => pure body
  mkForallFVars #[x] body

/-- The proposition `proposition` with every quantifier over a value of the carrier restricted
(`condition?`): `∀ x, c x → …`, `∃ x, c x ∧ …`; through `∧`, `∨`, `↔`, `¬` and `→`. Atomic
propositions are kept; a definition is not unfolded, so a defined predicate is read as it is. -/
partial def restrictProp (carrier inSubset proposition : Expr) : MetaM Expr := do
  let proposition ← whnfR proposition
  match proposition with
  | .forallE name domain body binderInfo =>
    if ← isProp domain then
      let restricted ← restrictProp carrier inSubset domain
      if body.hasLooseBVar 0 then
        unless ← isDefEq restricted domain do
          throwError "cannot relativize the dependent proof quantifier ∀ {name} : {domain}, …: its \
            domain changes when restricted"
        return ← withLocalDecl name binderInfo domain fun h => do
          mkForallFVars #[h] (← restrictProp carrier inSubset (body.instantiate1 h))
      return ← mkArrow restricted (← restrictProp carrier inSubset body)
    withLocalDecl name binderInfo domain fun x => do
      let body ← restrictProp carrier inSubset (body.instantiate1 x)
      forallRestricted x (← condition? carrier inSubset domain) body
  | _ =>
    if proposition.isAppOfArity ``Exists 2 then
      let domain := proposition.appFn!.appArg!
      let predicate := proposition.appArg!
      let name := match predicate with
        | .lam n .. => n
        | _ => `w
      return ← withLocalDeclD name domain fun x => do
        let body ← restrictProp carrier inSubset (predicate.beta #[x])
        let body ← match ← condition? carrier inSubset domain with
          | some condition => mkAppM ``And #[condition.beta #[x], body]
          | none => pure body
        mkAppM ``Exists #[← mkLambdaFVars #[x] body]
    if proposition.isAppOfArity ``And 2 || proposition.isAppOfArity ``Or 2 ||
        proposition.isAppOfArity ``Iff 2 then
      let args := proposition.getAppArgs
      return ← mkAppM proposition.getAppFn.constName!
        #[← restrictProp carrier inSubset args[0]!, ← restrictProp carrier inSubset args[1]!]
    if proposition.isAppOfArity ``Not 1 then
      return mkNot (← restrictProp carrier inSubset proposition.appArg!)
    return proposition

/-- How an operation applied to arguments is written in a proposition: by default its
application; a caller may write it with its notation (`u + v` rather than `Add.add u v`), and name
its arguments as the notation's holes are named. -/
structure Presenter where
  write : Expr → Array Expr → Elab.TermElabM (Option Expr) := fun _ _ => pure none
  names : Array Name := #[]

instance : Inhabited Presenter := ⟨{}⟩

/-- That `operation`, of type `operationType`, is closed on the subset: for all arguments that
satisfy their conditions, its value satisfies the result's (`condition?`); `True` when nothing is
required of its value. Read from the operation's type, never from its name; its value is written
as `present` writes it. -/
partial def closure (carrier inSubset operation operationType : Expr)
    (present : Presenter := {}) (args : Array Expr := #[]) :
    Elab.TermElabM Expr := do
  let operationType ← whnfR operationType
  match operationType with
  | .forallE name domain body binderInfo =>
    if ← isProp domain then
      throwError "cannot relativize an operation that takes a proof, {operationType}"
    if body.hasLooseBVar 0 then
      throwError "cannot relativize an operation of the dependent type {operationType}"
    withLocalDecl (present.names[args.size]?.getD name) binderInfo domain fun x => do
      let body ← closure carrier inSubset operation (body.instantiate1 x) present (args.push x)
      if body.isConstOf ``True then return body
      forallRestricted x (← condition? carrier inSubset domain) body
  | _ =>
    match ← condition? carrier inSubset operationType with
    | some condition =>
      let value := (← present.write operation args).getD (mkAppN operation args)
      return condition.beta #[value]
    | none => return mkConst ``True

/-- What a clause of a relativization is about: a data field's closure, or an axiom's
restriction. -/
inductive ClauseKind where
  | closure
  | axiom
  deriving DecidableEq, Repr, Inhabited

/-- A clause of a relativization: the field it comes from, its kind, and its proposition. -/
structure Clause where
  field : Name
  kind : ClauseKind
  proposition : Expr
  deriving Inhabited

/-- The conjunction of `props`, right-nested; `True` if there are none. -/
def conjunction (props : Array Expr) : MetaM Expr := do
  let some last := props.back? | return mkConst ``True
  props.pop.foldrM (init := last) fun p acc => mkAppM ``And #[p, acc]

/-- The proof of the `i`th of `n` conjuncts from `h`, a proof of their right-nested conjunction
(`conjunction`): a projection, never a destructuring. -/
def conjunct (h : Expr) (n i : Nat) : MetaM Expr := do
  if n ≤ 1 then return h
  if i == 0 then mkAppM ``And.left #[h]
  else conjunct (← mkAppM ``And.right #[h]) (n - 1) (i - 1)

/-- The arguments of a structure `structName` applied to `args` with the carrier, the argument at
`carrierIndex`, replaced by `carrier`; refused if the result does not typecheck (another argument's
type depends on the carrier). -/
def withCarrier (structName : Name) (levels : List Level) (args : Array Expr) (carrierIndex : Nat)
    (carrier : Expr) : MetaM Expr := do
  let type := mkAppN (mkConst structName levels) (args.set! carrierIndex carrier)
  unless ← isTypeCorrect type do
    throwError "cannot abstract the carrier of {mkAppN (mkConst structName levels) args}: another \
      of its arguments depends on it"
  return type

/-- The clauses of the relativization of the structure instance `inst`, of the class
`structName` applied to `args` (`levels` its universes), to the subset whose membership predicate
is `inSubset`, the carrier being the argument at `carrierIndex`: for each field, in order, a data
field's closure (omitted when it is `True`) or an axiom's restriction. The carrier and the instance
are abstracted while the clauses are read (see the module's description). -/
def clauses (structName : Name) (levels : List Level) (args : Array Expr) (carrierIndex : Nat)
    (inst inSubset : Expr) (present : Name → Presenter := fun _ => {}) :
    Elab.TermElabM (Array Clause) := do
  let env ← getEnv
  unless isStructure env structName do throwError "{structName} is not a structure"
  let some carrierValue := args[carrierIndex]? | throwError "no carrier among the arguments"
  let carrierType ← inferType carrierValue
  withLocalDeclD `X carrierType fun carrier => do
    let classType ← withCarrier structName levels args carrierIndex carrier
    withLocalDeclD `s classType fun s => do
      withLocalDeclD `inU (← mkArrow carrier (mkSort .zero)) fun inU => do
        let fields := getStructureFieldsFlattened env structName (includeSubobjectFields := false)
        let mut found : Array Clause := #[]
        for field in fields do
          let projection ← mkProjection s field
          let type ← inferType projection
          if ← isProp type then
            found := found.push ⟨field, .axiom, ← restrictProp carrier inU type⟩
          else
            let condition ← closure carrier inU projection type (present field)
            unless condition.isConstOf ``True do
              found := found.push ⟨field, .closure, condition⟩
        -- The abstracted carrier, instance and subset are replaced by the actual ones.
        found.mapM fun clause => do
          let p := clause.proposition.replaceFVars #[carrier, s, inU]
            #[carrierValue, inst, inSubset]
          return { clause with proposition := (← Core.betaReduce (← instantiateMVars p)) }

/-- The relativization of `inst` to the subset (`clauses`), as one proposition. -/
def relativize (structName : Name) (levels : List Level) (args : Array Expr) (carrierIndex : Nat)
    (inst inSubset : Expr) (present : Name → Presenter := fun _ => {}) :
    Elab.TermElabM Expr := do
  conjunction ((← clauses structName levels args carrierIndex inst inSubset present).map
    (·.proposition))

/-! ## Building a structure's value -/

/-- Build a value of the structure `structName` applied to `params`, by its constructor, each field
in order: `supply field parent? type` gives a field's value, or none, for a field that is a parent
structure (`parent?`), to build that parent the same way. `type` is the field's type with the
fields before it in place. -/
partial def build (structName : Name) (params : Array Expr)
    (supply : Name → Option Name → Expr → Elab.TermElabM (Option Expr)) :
    Elab.TermElabM Expr := do
  let env ← getEnv
  let ctor := getStructureCtor env structName
  let ctorConst ← mkConstWithFreshMVarLevels ctor.name
  let mut type ← inferType ctorConst
  let mut args : Array Expr := #[]
  for p in params do
    let .forallE _ domain body _ ← whnf type
      | throwError "{ctor.name} takes fewer parameters than {params.size}"
    unless ← isDefEq (← inferType p) domain do
      throwError "the parameter {p} of {structName} is not of type {domain}"
    args := args.push p
    type := body.instantiate1 p
  for field in getStructureFields env structName do
    let .forallE _ domain body _ ← whnf type
      | throwError "{ctor.name} takes fewer fields than {structName} has"
    let domain ← instantiateMVars domain
    let parent? := isSubobjectField? env structName field
    let value ← match ← supply field parent? domain with
      | some value => pure value
      | none =>
        match parent? with
        | some parent => build parent (← whnfR domain).getAppArgs supply
        | none => throwError "no value is given for the field {field} of {structName}"
    unless ← isDefEq (← inferType value) domain do
      throwError "the value given for the field {field} of {structName} has type \
        {← inferType value}, not {domain}"
    args := args.push value
    type := body.instantiate1 value
  instantiateMVars (mkAppN ctorConst args)

/-- The types of the axioms (the fields whose values are proofs) of the structure `structName`
applied to `params`, in the order `build` meets them, when its data are supplied by `data` (a
value for a data field or a whole parent, or none to build the parent from its fields): the
propositions an instance with those data must prove. -/
def axiomTypes (structName : Name) (params : Array Expr)
    (data : Name → Option Name → Expr → Elab.TermElabM (Option Expr)) :
    Elab.TermElabM (Array (Name × Expr)) := do
  let found ← IO.mkRef (#[] : Array (Name × Expr))
  discard <| build structName params fun field parent? type => do
    if parent?.isNone && (← isProp type) then
      found.modify (·.push (field, type))
      return some (← mkFreshExprMVar type)
    data field parent? type
  -- A later axiom's type mentions a parent built from its fields, the earlier axioms' proofs
  -- among them, inside the instances its notation elaborates through: `+` of a ring is the
  -- addition of the additive group it extends, `AdditiveGroup.mk add … ?proof`. The proof is
  -- irrelevant to what the axiom states, and projecting the datum out of the constructor removes
  -- it (`projectData`), so that the axioms are stated about the operations alone.
  (← found.get).mapM fun (field, type) => do
    let type ← closeProofs (← projectData (← instantiateMVars type))
    if type.hasExprMVar then
      throwError "the axiom {field} of {structName} depends on the proof of an earlier axiom, not \
        only on the operations:{indentExpr type}"
    return (field, type)
where
  /-- `e` with every projection of a structure's constructor application reduced to the field it
  projects, innermost first; and every instance applied to a proof that still holds a placeholder
  unfolded, when its value does not need that proof: the scalar action of a vector space that an
  extension's notation goes through is B5's `numeralScalars [Scalars V F] [SMul F V]`, which is
  `instHSMul` and keeps its `Scalars` proof, built from the parent, only as an argument. -/
  projectData (e : Expr) : MetaM Expr :=
    Meta.transform e (post := fun e => do
      if let some e' ← projectionOfConstructor? e then return .visit e'
      if let some e' ← unfoldedOverProof? e then return .visit e'
      return .continue)
  /-- The field a projection of a constructor application projects. -/
  projectionOfConstructor? (e : Expr) : MetaM (Option Expr) := do
    let some fn := e.getAppFn.constName? | return none
    let some info ← getProjectionFnInfo? fn | return none
    let args := e.getAppArgs
    let some struct := args[info.numParams]? | return none
    let struct ← whnfCore (← instantiateMVars struct)
    unless struct.getAppFn.isConstOf info.ctorName do return none
    let ctor ← getConstInfoCtor info.ctorName
    let some value := struct.getAppArgs[ctor.numParams + info.i]? | return none
    return some (mkAppN value (args.extract (info.numParams + 1) args.size)).headBeta
  /-- `e`, an instance applied to a proof that holds a placeholder, unfolded one step: its value
  is read again, and a proof it still needs stays, to be refused. -/
  unfoldedOverProof? (e : Expr) : MetaM (Option Expr) := do
    unless e.hasExprMVar do return none
    let some c := e.getAppFn.constName? | return none
    unless ← Meta.isInstance c do return none
    unless ← e.getAppArgs.anyM fun a => return a.hasExprMVar && (← Meta.isProof a) do return none
    let some unfolded ← Meta.unfoldDefinition? e | return none
    return some unfolded.headBeta
  /-- `e` with every proof that still holds a placeholder replaced by a proof of the same
  proposition built from nothing but what is in scope: an instance search finds it, or it is a
  class with no fields, whose constructor proves it. A proof is irrelevant to what an axiom states,
  so this changes nothing the axiom says. One that needs an earlier axiom's proof stays, and the
  axiom is refused. -/
  closeProofs (e : Expr) : MetaM Expr :=
    Meta.transform e (pre := fun e => do
      unless e.hasExprMVar do return .done e
      unless ← Meta.isProof e do return .continue
      let type ← projectData (← instantiateMVars (← inferType e))
      if type.hasExprMVar then return .continue
      if let some proof ← closedProof? type then return .done proof
      return .continue)
  /-- A proof of the closed proposition `type` from what is in scope (`closeProofs`). -/
  closedProof? (type : Expr) : MetaM (Option Expr) := do
    if let some proof ← (try Meta.synthInstance? type catch _ => pure none) then
      return some proof
    let some name := type.getAppFn.constName? | return none
    let .inductInfo info ← getConstInfo name | return none
    let [ctorName] := info.ctors | return none
    let ctor ← getConstInfoCtor ctorName
    unless ctor.numFields == 0 && type.getAppNumArgs == info.numParams do return none
    return some (mkAppN (mkConst ctorName type.getAppFn.constLevels!) type.getAppArgs)

/-! ## Instances on a subtype -/

/-- The subtype of the carrier's elements satisfying `inSubset`: `↥U` (`Set.Elem U`) for a set, as
Mathlib writes it, where `inSubset` is membership in a set and `Set.Elem` is declared; otherwise
`{x // inSubset x}`. -/
def subtypeOf (inSubset : Expr) : MetaM Expr := do
  if let .lam _ _ body _ := inSubset then
    if body.isAppOfArity ``Membership.mem 5 && !body.appFn!.appArg!.hasLooseBVars then
      let set := body.appFn!.appArg!
      if (← getEnv).contains `Set.Elem && (setElement? (← whnfR (← inferType set))).isSome then
        return ← mkAppM `Set.Elem #[set]
  mkAppM ``Subtype #[inSubset]

/-- The operation of the subtype `sub` (of type `subType`, whose domains are `sub` where the
carrier's are the carrier) that `operation` of the carrier restricts to, with `closed` the proof
that it is closed: its arguments' values, then the value with its proof of membership. First
order only. -/
partial def subtypeOperation (sub inSubset subType operation closed : Expr) : MetaM Expr := do
  let subType ← whnfR subType
  match subType with
  | .forallE name domain body binderInfo =>
    if body.hasLooseBVar 0 then
      throwError "cannot restrict an operation of the dependent type {subType} to a subtype"
    let isSub ← isDefEq domain sub
    unless isSub do
      if (← whnfR domain).isForall then
        throwError "ArtaReader builds an instance on a subtype for first-order operations; the \
          operation of type {subType} takes a function"
    withLocalDecl name binderInfo domain fun y => do
      let (value, closed) ← if isSub then do
          let value ← mkAppM ``Subtype.val #[y]
          let property ← mkAppM ``Subtype.property #[y]
          pure (value, mkApp2 closed value property)
        else pure (y, mkApp closed y)
      let inner ← subtypeOperation sub inSubset (body.instantiate1 y) (mkApp operation value) closed
      mkLambdaFVars #[y] inner
  | _ =>
    if ← isDefEq subType sub then
      mkAppOptM ``Subtype.mk #[none, some inSubset, some operation, some closed]
    else if (← whnfR subType).isForall then
      throwError "ArtaReader builds an instance on a subtype for first-order operations; this one \
        returns a function"
    else return operation

mutual
  /-- A proof of `goal`, a proposition about the subtype `sub`, from `h`, a proof of its
  relativization to the carrier (see the module's description): quantifiers over `sub` are the
  carrier's restricted to the subset, an equation between elements of `sub` an equation of their
  values, and any other atomic proposition is its relativization by definition. -/
  partial def toSubtype (sub inSubset goal h : Expr) : MetaM Expr := do
    let goal ← whnfR goal
    let known ← whnfR (← inferType h)
    match goal with
    | .forallE name domain body binderInfo =>
      if ← isProp domain then
        let .forallE _ knownDomain _ _ := known
          | throwError "cannot carry {known} to {goal}"
        if body.hasLooseBVar 0 then
          throwError "cannot carry the dependent implication {goal} to a subtype"
        return ← withLocalDecl name binderInfo domain fun g => do
          let premise ← fromSubtype sub inSubset domain knownDomain g
          mkLambdaFVars #[g] (← toSubtype sub inSubset body (mkApp h premise))
      withLocalDecl name binderInfo domain fun x => do
        let applied ← if ← isDefEq domain sub then
            pure (mkApp2 h (← mkAppM ``Subtype.val #[x]) (← mkAppM ``Subtype.property #[x]))
          else pure (mkApp h x)
        mkLambdaFVars #[x] (← toSubtype sub inSubset (body.instantiate1 x) applied)
    | _ =>
      if goal.isAppOfArity ``Exists 2 then
        let domain := goal.appFn!.appArg!
        let predicate := goal.appArg!
        let known := known
        unless known.isAppOfArity ``Exists 2 do throwError "cannot carry {known} to {goal}"
        let knownDomain := known.appFn!.appArg!
        let knownPredicate := known.appArg!
        let isSub ← isDefEq domain sub
        return ← withLocalDeclD `w knownDomain fun w => do
          withLocalDeclD `hw (knownPredicate.beta #[w]) fun hw => do
            let (witness, fact) ← if isSub then do
                let inU ← mkAppM ``And.left #[hw]
                let witness ← mkAppOptM ``Subtype.mk #[none, some inSubset, some w, some inU]
                pure (witness, ← mkAppM ``And.right #[hw])
              else pure (w, hw)
            let proof ← toSubtype sub inSubset (predicate.beta #[witness]) fact
            let intro ← mkAppOptM ``Exists.intro #[none, some predicate, some witness, some proof]
            let elim ← mkLambdaFVars #[w, hw] intro
            mkAppOptM ``Exists.elim #[none, none, some goal, some h, some elim]
      if goal.isAppOfArity ``And 2 then
        let a := goal.appFn!.appArg!
        let b := goal.appArg!
        return ← mkAppM ``And.intro #[← toSubtype sub inSubset a (← mkAppM ``And.left #[h]),
          ← toSubtype sub inSubset b (← mkAppM ``And.right #[h])]
      if goal.isAppOfArity ``Or 2 then
        let a := goal.appFn!.appArg!
        let b := goal.appArg!
        let knownA := known.appFn!.appArg!
        let knownB := known.appArg!
        let left ← withLocalDeclD `ha knownA fun ha => do
          mkLambdaFVars #[ha] (← mkAppOptM ``Or.inl #[none, some b,
            some (← toSubtype sub inSubset a ha)])
        let right ← withLocalDeclD `hb knownB fun hb => do
          mkLambdaFVars #[hb] (← mkAppOptM ``Or.inr #[some a, none,
            some (← toSubtype sub inSubset b hb)])
        return ← mkAppOptM ``Or.elim #[none, none, some goal, some h, some left, some right]
      if goal.isAppOfArity ``Iff 2 then
        let a := goal.appFn!.appArg!
        let b := goal.appArg!
        let knownA := known.appFn!.appArg!
        let knownB := known.appArg!
        let forward ← withLocalDeclD `ga a fun ga => do
          let ka ← fromSubtype sub inSubset a knownA ga
          mkLambdaFVars #[ga] (← toSubtype sub inSubset b (← mkAppM ``Iff.mp #[h, ka]))
        let backward ← withLocalDeclD `gb b fun gb => do
          let kb ← fromSubtype sub inSubset b knownB gb
          mkLambdaFVars #[gb] (← toSubtype sub inSubset a (← mkAppM ``Iff.mpr #[h, kb]))
        return ← mkAppM ``Iff.intro #[forward, backward]
      if goal.isAppOfArity ``Not 1 then
        let a := goal.appArg!
        let knownA := known.appArg!
        return ← withLocalDeclD `ga a fun ga => do
          mkLambdaFVars #[ga] (mkApp h (← fromSubtype sub inSubset a knownA ga))
      if goal.isAppOfArity ``Eq 3 && (← isDefEq goal.appFn!.appFn!.appArg! sub) then
        let lhs := goal.appFn!.appArg!
        let rhs := goal.appArg!
        return ← mkAppOptM ``Subtype.eq #[none, none, some lhs, some rhs, some h]
      unless ← isDefEq goal known do
        throwError "cannot carry {known} to the subtype's {goal}"
      return h

  /-- A proof of `known`, the relativization to the carrier of `goal`, a proposition about the
  subtype `sub`, from `g`, a proof of `goal`: the converse of `toSubtype`, which implications and
  equivalences need for their premises. -/
  partial def fromSubtype (sub inSubset goal known g : Expr) : MetaM Expr := do
    let goal ← whnfR goal
    let known ← whnfR known
    match goal with
    | .forallE name domain body _ =>
      if ← isProp domain then
        let .forallE _ knownDomain knownBody _ := known
          | throwError "cannot carry {goal} to {known}"
        if body.hasLooseBVar 0 then
          throwError "cannot carry the dependent implication {goal} to the carrier"
        return ← withLocalDeclD name knownDomain fun k => do
          let premise ← toSubtype sub inSubset domain k
          mkLambdaFVars #[k] (← fromSubtype sub inSubset body (knownBody.instantiate1 k)
            (mkApp g premise))
      if ← isDefEq domain sub then
        let .forallE _ carrierDomain knownBody _ := known
          | throwError "cannot carry {goal} to {known}"
        withLocalDeclD name carrierDomain fun x => do
          let knownBody ← whnfR (knownBody.instantiate1 x)
          let .forallE _ inU rest _ := knownBody
            | throwError "cannot carry {goal} to {known}"
          withLocalDeclD `hx inU fun hx => do
            let element ← mkAppOptM ``Subtype.mk #[none, some inSubset, some x, some hx]
            let inner ← fromSubtype sub inSubset (body.instantiate1 element) (rest.instantiate1 hx)
              (mkApp g element)
            mkLambdaFVars #[x, hx] inner
      else
        let .forallE _ _ knownBody _ := known
          | throwError "cannot carry {goal} to {known}"
        withLocalDeclD name domain fun x => do
          mkLambdaFVars #[x] (← fromSubtype sub inSubset (body.instantiate1 x)
            (knownBody.instantiate1 x) (mkApp g x))
    | _ =>
      if goal.isAppOfArity ``Exists 2 then
        let domain := goal.appFn!.appArg!
        let predicate := goal.appArg!
        unless known.isAppOfArity ``Exists 2 do throwError "cannot carry {goal} to {known}"
        let knownPredicate := known.appArg!
        let isSub ← isDefEq domain sub
        return ← withLocalDeclD `w domain fun w => do
          withLocalDeclD `hw (predicate.beta #[w]) fun hw => do
            let (witness, statement) ← if isSub then do
                let value ← mkAppM ``Subtype.val #[w]
                pure (value, knownPredicate.beta #[value])
              else pure (w, knownPredicate.beta #[w])
            let statement ← whnfR statement
            let proof ← if isSub then do
                let inner := statement.appArg!
                let fact ← fromSubtype sub inSubset (predicate.beta #[w]) inner hw
                mkAppM ``And.intro #[← mkAppM ``Subtype.property #[w], fact]
              else fromSubtype sub inSubset (predicate.beta #[w]) statement hw
            let intro ← mkAppOptM ``Exists.intro #[none, some knownPredicate, some witness,
              some proof]
            let elim ← mkLambdaFVars #[w, hw] intro
            mkAppOptM ``Exists.elim #[none, none, some known, some g, some elim]
      if goal.isAppOfArity ``And 2 then
        return ← mkAppM ``And.intro #[
          ← fromSubtype sub inSubset goal.appFn!.appArg! known.appFn!.appArg!
            (← mkAppM ``And.left #[g]),
          ← fromSubtype sub inSubset goal.appArg! known.appArg! (← mkAppM ``And.right #[g])]
      if goal.isAppOfArity ``Or 2 then
        let a := goal.appFn!.appArg!
        let b := goal.appArg!
        let knownA := known.appFn!.appArg!
        let knownB := known.appArg!
        let left ← withLocalDeclD `ga a fun ga => do
          mkLambdaFVars #[ga] (← mkAppOptM ``Or.inl #[none, some knownB,
            some (← fromSubtype sub inSubset a knownA ga)])
        let right ← withLocalDeclD `gb b fun gb => do
          mkLambdaFVars #[gb] (← mkAppOptM ``Or.inr #[some knownA, none,
            some (← fromSubtype sub inSubset b knownB gb)])
        return ← mkAppOptM ``Or.elim #[none, none, some known, some g, some left, some right]
      if goal.isAppOfArity ``Iff 2 then
        let a := goal.appFn!.appArg!
        let b := goal.appArg!
        let knownA := known.appFn!.appArg!
        let knownB := known.appArg!
        let forward ← withLocalDeclD `ka knownA fun ka => do
          let ga ← toSubtype sub inSubset a ka
          mkLambdaFVars #[ka] (← fromSubtype sub inSubset b knownB (← mkAppM ``Iff.mp #[g, ga]))
        let backward ← withLocalDeclD `kb knownB fun kb => do
          let gb ← toSubtype sub inSubset b kb
          mkLambdaFVars #[kb] (← fromSubtype sub inSubset a knownA (← mkAppM ``Iff.mpr #[g, gb]))
        return ← mkAppM ``Iff.intro #[forward, backward]
      if goal.isAppOfArity ``Not 1 then
        let a := goal.appArg!
        let knownA := known.appArg!
        return ← withLocalDeclD `ka knownA fun ka => do
          mkLambdaFVars #[ka] (mkApp g (← toSubtype sub inSubset a ka))
      if goal.isAppOfArity ``Eq 3 && (← isDefEq goal.appFn!.appFn!.appArg! sub) then
        let value ← withLocalDeclD `x sub fun x => do mkLambdaFVars #[x] (← mkAppM ``Subtype.val #[x])
        return ← mkAppM ``congrArg #[value, g]
      unless ← isDefEq goal known do
        throwError "cannot carry the subtype's {goal} to {known}"
      return g
end

end Arta.Relativize
