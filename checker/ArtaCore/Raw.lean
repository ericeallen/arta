import ArtaCore.ReadIdentifiers
import ArtaCore.NativeOracle

/-! The pilot's source-tree raw check. Imports supply the node-kind allowlist;
the checker never learns permission from the source being checked. Unsupported
binding patterns fail before term elaboration. -/
namespace ArtaCore
open Lean Meta Elab Term

/-- A native reading may refer to an open level of the surrounding telescope
during surface parsing. It carries no permission to seal that level. -/
private structure NativeElaboration where
  term : Expr
  noExprMVars : term.hasExprMVar = false
  previous : MetavarContext
  source : String
  telescope : Telescope
  expected : Option Expr
  independent : Option (Except String NativeObservation)

/-- A recorded occurrence can assign only levels created by its own read. -/
private structure ReadingCandidate extends NativeElaboration where
  openLevelsOnly : ((collectLevelMVars {} term).result.all fun id => (previous.findLevelDepth? id).isNone) = true

private def NativeElaboration.candidate (e : NativeElaboration) : ReadM ReadingCandidate := do
  if h : ((collectLevelMVars {} e.term).result.all fun id => (e.previous.findLevelDepth? id).isNone) = true then
    return {toNativeElaboration := e, openLevelsOnly := h}
  throwError "unresolved recorded universe instance from outside this written reading"

namespace NativeReading

/-- Reuse kernel infrastructure without importing any derivation inputs into
ReadM. Only these concrete host operations cross this private bridge. -/
private def kernel {α : Type} (action : CheckM α) : ReadM α := do
  let state ← get
  let (value, checked) ← action.run {
    environments := state.environments, kernelCalls := state.kernelCalls,
    replayMillis := state.replayMillis, readInstances := state.readInstances }
  modify fun state => {state with
    environments := checked.environments, kernelCalls := checked.kernelCalls,
    replayMillis := checked.replayMillis, readInstances := checked.readInstances}
  return value

private def infer (env : Environment) (sig : Signature) (ctx : Telescope) (e : Expr) : ReadM Expr :=
  kernel (ArtaCore.infer env sig ctx e)
private def typed (env : Environment) (sig : Signature) (ctx : Telescope) (e ty : Expr) : ReadM Unit :=
  kernel (ArtaCore.typed env sig ctx e ty)
private def proposition (env : Environment) (sig : Signature) (ctx : Telescope) (e : Expr) : ReadM Bool :=
  kernel (ArtaCore.proposition env sig ctx e)
private def kernelEnv (env : Environment) (sig : Signature) : ReadM Environment :=
  kernel (ArtaCore.kernelEnv env sig)

/-- Built-in expression syntax only. Imported notation kinds are interface data. -/
def rootRawKinds : NameSet :=
  ([`null, `group, `ident, `num, `fieldIdx, `hygieneInfo,
    `Lean.Parser.Term.app, `Lean.Parser.Term.paren, `Lean.Parser.Term.hygienicLParen,
    `Lean.Parser.Term.namedArgument, `Lean.Parser.Term.hole,
    `Lean.Parser.Term.typeAscription, `Lean.Parser.Term.explicit,
    `Lean.Parser.Term.explicitUniv, `Lean.Parser.Term.explicitUnivSuffix,
    `Lean.Parser.Level.paren, `Lean.Parser.Level.max, `Lean.Parser.Level.imax,
    `Lean.Parser.Level.hole, `Lean.Parser.Level.num, `Lean.Parser.Level.ident,
    `Lean.Parser.Level.addLit,
    `Lean.Parser.Term.num, `Lean.Parser.Term.type, `Lean.Parser.Term.sort,
    `Lean.Parser.Term.arrow, `Lean.Parser.Term.depArrow,
    `Lean.Parser.Term.forall, `Lean.Parser.Term.fun, `Lean.Parser.Term.basicFun,
    `Lean.Parser.Term.explicitBinder, `Lean.Parser.Term.implicitBinder,
    `Lean.Parser.Term.strictImplicitBinder, `Lean.Parser.Term.typeSpec,
    `Lean.Parser.Term.proj, `Lean.Parser.Term.tuple, `Lean.Parser.Term.anonymousCtor,
    `Lean.binderIdent,
    `Lean.explicitBinders, `Lean.unbracketedExplicitBinders,
    `Lean.bracketedExplicitBinders] : List Name).foldl (·.insert ·) {}

/-- A written identifier, including the receiver of a dotted name, must be accessible.
Both the book parser and the standalone raw reader admit names through this check. -/
def checkUserName {m : Type → Type} [Monad m] [MonadError m] (n : Name) : m Unit := do
  if n.hasMacroScopes || n.components.any Name.isInaccessibleUserName then
    throwError "raw: generated or internal identifier {n}"

private def emptyHygieneMarker (args : Array Syntax) : Bool :=
  if args.size != 1 then false
  else
    match args[0]! with
    | Syntax.ident _ rawValue name pre =>
      name.isAnonymous && rawValue.toString.isEmpty && pre.isEmpty
    | _ => false

/-- Check the node before recursing. Lean's empty hygiene marker is atomic in this
grammar and is validated together with its otherwise inaccessible child. -/
def checkKindChildren (i : Interface) : Syntax → ReadM (Array Syntax)
  | .missing => throwError "raw: missing syntax"
  | .atom .. => return #[]
  | .ident _ _ n _ => do
    unless i.rawKinds.contains identKind do throwError "raw: identifier kind not declared"
    checkUserName n
    return #[]
  | .node _ k args => do
    if k == `Lean.Parser.Term.byTactic || k == `Lean.Parser.Term.byTactic' then
      throwError "raw: tactic blocks are forbidden"
    unless i.rawKinds.contains k do throwError "raw: syntax kind not declared: {k}"
    if k == hygieneInfoKind then
      unless emptyHygieneMarker args && i.rawKinds.contains identKind do
        throwError "raw: unsupported hygiene marker"
      return #[]
    return args

partial def checkKinds (i : Interface) (s : Syntax) : ReadM Unit := do
  for child in ← checkKindChildren i s do checkKinds i child

private def isQuotation (s : Syntax) : Bool :=
  s.getArgs[0]?.any (·.getAtomVal == "‹")

private partial def localProjectionBase? (ctx : Telescope) (bound : NameSet)
    (n : Name) (references : Bool := true) : Option Name :=
  match n with
  | .str receiverName _ =>
    if bound.contains receiverName || ctx.any (·.userName == receiverName) ||
        (references && receiverName == `this) then
      some receiverName
    else localProjectionBase? ctx bound receiverName references
  | _ => none

private def checkIdentifier (i : Interface) (sig : Signature) (ctx : Telescope)
    (bound : NameSet) (n : Name) (stated : Bool) : ReadM Unit := do
  if bound.contains n then return
  -- Lean resolves a dotted name to the longest local that spells a prefix of it, the whole
  -- name first: `x.y` is the fact labeled `x.y` where there is one, not a projection of `x`.
  let localName := if ctx.any (·.userName == n) then n else (localProjectionBase? ctx bound n).getD n
  if localName == `this then
    if stated then throwError "stated: references are forbidden"
    return
  if bound.contains localName then return
  if let some d := ctx.findFromUserName? localName then
    if stated && !d.isLet then
      if ← withEnv i.ambient <| withLCtx ctx #[] <| Meta.isProp d.type then
        throwError "stated: identifier names a fact: {localName}"
    return
  if n.isInternal then throwError "raw: generated or internal identifier {n}"
  let candidates := ResolveName.resolveGlobalName i.ambient (← getOptions)
    (← getCurrNamespace) (← getOpenDecls) n
  if candidates.isEmpty then throwError "raw: unresolved identifier {n}"
  let allowed := candidates.filter fun (c, _) => sig.contains c
  if allowed.isEmpty then throwError "raw: identifier outside current signature: {n}"
  if allowed.length == 1 then
    let (name, _) := allowed[0]!
    if i.eliminators.any (·.name == name) then
      throwError "raw: declared eliminator {name} cannot occur in a term"
    if stated then
      let some ci := i.ambient.toKernelEnv.find? name | throwError "raw: unknown constant {name}"
      if ← proposition i.ambient sig {} ci.type then
        throwError "stated: identifier names a result: {name}"
  for (_, fields) in allowed do
    for field in fields do checkUserName (Name.mkSimple field)

private partial def unwrapBinder (s : Syntax) : Syntax :=
  if (s.getKind == nullKind || s.getKind == `Lean.binderIdent) && s.getArgs.size == 1 then
    unwrapBinder s[0]
  else s

private def addBinder (bound : NameSet) (s : Syntax) : ReadM NameSet := do
  let s := unwrapBinder s
  if s.getKind == `Lean.Parser.Term.hole then return bound
  unless s.isIdent do throwError "raw: unsupported binder pattern"
  let n := s.getId
  checkUserName n
  if n == `this then throwError "raw: binder named this is unsupported"
  pure (bound.insert n)

/-- A surface grammar may bind names around its component formulas. Ordinary Lean
binders and these forms share the same recursive walk and the same lexical scope. -/
abbrev ScopedFormulaParts := NameSet → Syntax → ReadM (Option (Array (NameSet × Syntax)))

mutual
partial def checkTermNamesWith (parts : ScopedFormulaParts) (i : Interface) (sig : Signature) (ctx : Telescope)
    (bound : NameSet) (stated : Bool) (s : Syntax) : ReadM Unit := do
  if let some children ← parts bound s then
    for (names, child) in children do checkTermNamesWith parts i sig ctx names stated child
  else if s.getKind == hygieneInfoKind then
    return
  else if s.getKind == `Lean.Parser.Term.namedArgument then
    unless s.getArgs.size == 5 && s[1].isIdent do
      throwError "raw: unsupported named argument shape"
    checkTermNamesWith parts i sig ctx bound stated s[3]
  else if s.getKind == `Lean.Parser.Term.explicitUniv then
    -- Level names inhabit Lean's universe namespace, not the term signature.
    checkTermNamesWith parts i sig ctx bound stated s[0]
  else if s.isIdent then
    checkIdentifier i sig ctx bound s.getId stated
  else if isQuotation s then
    if stated then throwError "stated: references are forbidden"
    unless s.getArgs.size == 3 do throwError "raw: unsupported quotation shape"
    checkTermNamesWith parts i sig ctx {} stated s[1]
  else if s.getKind == `Lean.«term∀__,_» || s.getKind == `Lean.«term∃__,_» then
    let bs ← addBinder bound s[1]
    checkTermNamesWith parts i sig ctx bs stated s[2]
    checkTermNamesWith parts i sig ctx bs stated s[4]
  else if s.getKind == `Lean.Parser.Term.forall then
    unless s.getArgs.size == 5 do throwError "raw: unsupported universal binder shape"
    checkTermNamesWith parts i sig ctx bound stated s[2]
    let bs ← checkBinderSequence parts i sig ctx bound stated s[1]
    checkTermNamesWith parts i sig ctx bs stated s[4]
  else if s.getKind == `Lean.Parser.Term.fun then
    let b := s[1]
    unless b.getKind == `Lean.Parser.Term.basicFun && b.getArgs.size == 4 do
      throwError "raw: pattern-matching lambdas are unsupported"
    checkTermNamesWith parts i sig ctx bound stated b[1]
    let bs ← checkBinderSequence parts i sig ctx bound stated b[0]
    checkTermNamesWith parts i sig ctx bs stated b[3]
  else if s.getKind == `Lean.Parser.Term.depArrow then
    unless s.getArgs.size == 3 do throwError "raw: unsupported dependent arrow shape"
    let bs ← checkBinder parts i sig ctx bound stated s[0]
    checkTermNamesWith parts i sig ctx bs stated s[2]
  else if s.getArgs[0]?.any (fun a => ["∃", "∃!", "exists"].contains a.getAtomVal) then
    unless s.getArgs.size == 4 && s[1].getKind == `Lean.explicitBinders do
      throwError "raw: predicate existential binders are unsupported"
    let bs ← checkBinder parts i sig ctx bound stated s[1]
    checkTermNamesWith parts i sig ctx bs stated s[3]
  else if s.getArgs[0]?.any (·.getAtomVal == "∑") then
    unless s.getArgs.size == 5 && s[2].getArgs.isEmpty do
      throwError "raw: sum filters are unsupported"
    let bs ← checkBigBinder parts i sig ctx bound stated s[1]
    checkTermNamesWith parts i sig ctx bs stated s[4]
  else if s.getKind == `Lean.Parser.Term.proj then
    unless s.getArgs.size == 3 && (s[2].getKind == fieldIdxKind || s[2].isIdent) do
      throwError "raw: unsupported projection shape"
    checkTermNamesWith parts i sig ctx bound stated s[0]
  else
    for child in s.getArgs do checkTermNamesWith parts i sig ctx bound stated child

private partial def checkBinderSequence (parts : ScopedFormulaParts) (i : Interface) (sig : Signature) (ctx : Telescope)
    (bound : NameSet) (stated : Bool) (s : Syntax) : ReadM NameSet := do
  let mut bs := bound
  for b in s.getArgs do bs ← checkBinder parts i sig ctx bs stated b
  pure bs

private partial def checkBinder (parts : ScopedFormulaParts) (i : Interface) (sig : Signature) (ctx : Telescope)
    (bound : NameSet) (stated : Bool) (s : Syntax) : ReadM NameSet := do
  let s := unwrapBinder s
  if s.isIdent then return ← addBinder bound s
  if s.getKind == `Lean.Parser.Term.hole then return bound
  if s.getKind == `Lean.explicitBinders then
    return ← checkBinder parts i sig ctx bound stated s[0]
  if s.getKind == nullKind then
    return ← checkBinderSequence parts i sig ctx bound stated s
  if s.getKind == `Lean.unbracketedExplicitBinders then
    checkTermNamesWith parts i sig ctx bound stated s[1]
    let mut bs := bound
    for id in s[0].getArgs do bs ← addBinder bs id
    return bs
  if s.getKind == `Lean.bracketedExplicitBinders then
    checkTermNamesWith parts i sig ctx bound stated s[3]
    let mut bs := bound
    for id in s[1].getArgs do bs ← addBinder bs id
    return bs
  if s.getKind == `Lean.Parser.Term.explicitBinder ||
      s.getKind == `Lean.Parser.Term.implicitBinder ||
      s.getKind == `Lean.Parser.Term.strictImplicitBinder then
    unless s.getArgs.size ≥ 4 do throwError "raw: unsupported bracketed binder"
    checkTermNamesWith parts i sig ctx bound stated s[2]
    if s.getKind == `Lean.Parser.Term.explicitBinder then
      unless s[3].getArgs.isEmpty do throwError "raw: default binder values are unsupported"
    let mut bs := bound
    for id in s[1].getArgs do bs ← addBinder bs id
    return bs
  if s.getKind == `Lean.Parser.Term.typeAscription then
    checkTermNamesWith parts i sig ctx bound stated s[3]
    if s[1].getKind == `Lean.Parser.Term.app then
      let mut bs ← addBinder bound s[1][0]
      for id in s[1][1].getArgs do bs ← addBinder bs id
      return bs
    return ← addBinder bound s[1]
  if s.getKind == `Lean.Parser.Term.paren then
    return ← addBinder bound s[1]
  throwError "raw: unsupported binder syntax kind {s.getKind}"

private partial def checkBigBinder (parts : ScopedFormulaParts) (i : Interface) (sig : Signature) (ctx : Telescope)
    (bound : NameSet) (stated : Bool) (s : Syntax) : ReadM NameSet := do
  if s.getKind == `BigOperators.bigOpBinder then
    unless s.getArgs.size == 2 do throwError "raw: unsupported sum binder shape"
    checkTermNamesWith parts i sig ctx bound stated s[1]
    return ← addBinder bound s[0]
  if s.getKind == `BigOperators.bigOpBinderParenthesized then
    return ← checkBigBinder parts i sig ctx bound stated s[1]
  if s.getKind == `BigOperators.bigOpBinders || s.getKind == `BigOperators.bigOpBinderCollection ||
      s.getKind == nullKind then
    let mut bs := bound
    for b in s.getArgs do bs ← checkBigBinder parts i sig ctx bs stated b
    return bs
  throwError "raw: unsupported sum binder syntax kind {s.getKind}"
end

def checkTermNames (i : Interface) (sig : Signature) (ctx : Telescope) (bound : NameSet)
    (stated : Bool) (s : Syntax) : ReadM Unit :=
  checkTermNamesWith (fun _ _ => pure none) i sig ctx bound stated s

/-- Preserve the sentence's free-variable identities while abstracting the
term-local binders whose fresh ids change when traversing a completed lambda. -/
private def instancePattern (outer ctx : Telescope) (term : Expr) : Expr := Id.run do
  let needed := restrictTelescope ctx (freeVars term) (.sort .zero)
  let locals := needed.foldl (init := #[]) fun xs d =>
    if outer.contains d.fvarId then xs else xs.push d.toExpr
  return ctx.mkLambda locals term false

/-- Keep provenance from native typeclass requests even when binder construction
has instantiated away their metavariable nodes. Imported terms' inferred
implicit data also carry dictionaries; they are not fresh synthesis requests. -/
private def nativeInstancePatterns (outer : Telescope) (ids : Array MVarId) : ReadM (Array Expr) := do
  let mut patterns := #[]
  for id in ids do
    let declaration ← id.getDecl
    let .synthetic := declaration.kind | continue
    if let some value ← getExprMVarAssignment? id then
      let isClass ← withLCtx declaration.lctx declaration.localInstances do
        return (← isClass? (← instantiateMVars declaration.type)).isSome
      if isClass then
        patterns := patterns.push (instancePattern outer declaration.lctx (← instantiateMVars value))
  return patterns

/-- Only arguments that Lean inserted implicitly get the inherited-data
exemption. Explicitly written implicit arguments are still traversed. -/
private def inferredArgumentPatterns (outer : Telescope) (ids : Array MVarId) : ReadM (Array Expr) := do
  let mut patterns := #[]
  for entry in (← getThe Term.State).mvarErrorInfos do
    unless ids.contains entry.mvarId do continue
    if let .implicitArg _ _ := entry.kind then
      let declaration ← entry.mvarId.getDecl
      let .natural := declaration.kind | continue
      if let some value ← getExprMVarAssignment? entry.mvarId then
        patterns := patterns.push (instancePattern outer declaration.lctx (← instantiateMVars value))
  return patterns

private partial def checkNativeInstances (outer : Telescope) (native inherited : Array Expr)
    (e : Expr) (coercions : Array Expr := #[]) : ReadM Unit := do
  -- The occurrence audit has checked the written function separately and
  -- reproduced this generated prefix with native coercion resolution.
  if coercions.any (sameTerm (instancePattern outer (← getLCtx) (← instantiateMVars e))) then return
  match e with
  | .app f a =>
    let .forallE _ domain _ binder ← Meta.whnf (← inferType f)
      | throwError "reading: application head is not a function"
    if binder.isInstImplicit then
      let actual ← instantiateMVars a
      let pattern := instancePattern outer (← getLCtx) actual
      unless native.any (sameTerm pattern) do
        let resolved ← instantiateMVars (← synthInstance domain)
        unless sameTerm actual resolved do
          throwError "stated: instance argument differs from native instance resolution"
    else
      let actual ← instantiateMVars a
      let isInherited := !binder.isExplicit &&
        inherited.any (sameTerm (instancePattern outer (← getLCtx) actual))
      unless isInherited do checkNativeInstances outer native inherited a coercions
    checkNativeInstances outer native inherited f coercions
  | .lam name type body info | .forallE name type body info =>
    checkNativeInstances outer native inherited type coercions
    withLocalDecl name info type fun x => withNewLocalInstances #[x] 0 <|
      checkNativeInstances outer native inherited (body.instantiate1 x) coercions
  | .letE name type value body _ =>
    checkNativeInstances outer native inherited type coercions
    checkNativeInstances outer native inherited value coercions
    withLetDecl name type value fun x => checkNativeInstances outer native inherited (body.instantiate1 x) coercions
  | .mdata _ value | .proj _ _ value => checkNativeInstances outer native inherited value coercions
  | .mvar id =>
    if let some value ← getExprMVarAssignment? id then checkNativeInstances outer native inherited value coercions
  | _ => pure ()

/-- Audit each source occurrence before binder construction erases the inserted
argument's metavariable identity. Equal values elsewhere in the reading do not
authenticate a written instance or an explicitly supplied implicit argument. -/
private partial def checkNativeInstanceOccurrences (outer : Telescope)
    (ids : Array MVarId) (trees : PersistentArray InfoTree) : ReadM (Array Expr) := do
  let mut coercions := #[]
  for tree in trees do coercions := coercions ++ (← visit tree)
  return coercions
where
  insertedImplicit (id : MVarId) : ReadM Bool := do
    unless ids.contains id do return false
    return (← getThe Term.State).mvarErrorInfos.any fun entry =>
      entry.mvarId == id && match entry.kind with
        | .implicitArg _ _ => true
        | _ => false
  nativeInstance (id : MVarId) : ReadM Bool := do
    unless ids.contains id do return false
    let declaration ← id.getDecl
    let .synthetic := declaration.kind | return false
    withLCtx declaration.lctx declaration.localInstances do
      return (← isClass? (← instantiateMVars declaration.type)).isSome
  sourceIdentity : Syntax → Syntax
    -- Native name resolution drops preresolution metadata; source positions,
    -- written identifiers, and all other syntax remain part of the identity.
    | .ident info raw name _ => .ident info raw name []
    | .node info kind args =>
      if kind == Parser.Term.identProjKind && args.size == 1 then sourceIdentity args[0]!
      else .node info kind (args.map sourceIdentity)
    | other => other
  sourceTerms (source : Syntax) (tree : InfoTree) : ReadM (Array TermInfo) := do
    match tree with
    | .context _ tree => sourceTerms source tree
    | .node info children =>
      let mut terms := match info with
        | .ofTermInfo term =>
          if !term.isBinder && (sourceIdentity term.stx).eqWithInfo (sourceIdentity source) then #[term] else #[]
        | _ => #[]
      for child in children do terms := terms ++ (← sourceTerms source child)
      return terms
    | .hole id =>
      if let some tree ← getInfoHoleIdAssignment? id then return ← sourceTerms source tree
      return #[]
  nativeExtension (base value : Expr) : ReadM Bool := do
    -- The function TermInfo precedes implicit insertion. Recover only those
    -- native inserted arguments, retaining their original metavariable ids.
    if sameTerm base value then return true
    let .app f a := value.consumeMData | return false
    unless ← nativeExtension base f do return false
    let .forallE _ _ _ binder ← Meta.whnf (← inferType f) | return false
    if binder.isExplicit then return false
    let .mvar id := a.consumeMData | return false
    if binder.isInstImplicit then nativeInstance id else insertedImplicit id
  nativeFunctionPrefixes (base value : Expr) : ReadM (Array Expr) := do
    let mut prefixes := #[]
    if ← nativeExtension base value then
      let value ← instantiateMVars value
      unless (← Meta.whnf (← inferType value)).isForall do
        if let some coerced ← coerceToFunction? value then
          prefixes := prefixes.push (← instantiateMVars coerced)
    match value.consumeMData with
    | .app f a =>
      return prefixes ++ (← nativeFunctionPrefixes base f) ++ (← nativeFunctionPrefixes base a)
    | _ => return prefixes
  spine (coercions : Array Expr) (e : Expr) : ReadM (Array Expr) := do
    -- Function coercions insert concrete type arguments from the source
    -- function's type. Authenticate this prefix by native recomputation for
    -- that exact function occurrence, whose own source is audited separately.
    let completed ← instantiateMVars e
    if coercions.any (sameTerm completed) then return #[completed]
    match e.consumeMData with
    | .app f a =>
      let .forallE _ domain _ binder ← Meta.whnf (← inferType f)
        | throwError "reading: application head is not a function"
      if binder.isInstImplicit then
        let inserted ← match a.consumeMData with
          | .mvar id => nativeInstance id
          | _ => pure false
        unless inserted do
          let actual ← instantiateMVars a
          let resolved ← instantiateMVars (← synthInstance domain)
          unless sameTerm actual resolved do
            throwError "stated: instance argument differs from native instance resolution"
      else if !binder.isExplicit then
        let inserted ← match a.consumeMData with
          | .mvar id => insertedImplicit id
          | _ => pure false
        unless inserted do checkNativeInstances outer #[] #[] a
      spine coercions f
    | _ => return #[]
  visit (tree : InfoTree) : ReadM (Array Expr) := do
    match tree with
    | .context _ tree => visit tree
    | .node info children =>
      let mut authenticated := #[]
      if let .ofTermInfo term := info then
        let decls := term.lctx.foldl (init := []) fun decls declaration => declaration :: decls
        authenticated ← withLCtx term.lctx #[] <| withLocalInstances decls.reverse do
          let mut coercions := #[]
          if term.stx.getKind == `Lean.Parser.Term.app && !term.stx.getArgs.isEmpty then
            for child in children do
              for function in (← sourceTerms term.stx[0] child) do
                coercions := coercions ++ (← nativeFunctionPrefixes function.expr term.expr)
          let matched ← spine coercions term.expr
          return matched.map (instancePattern outer term.lctx)
      for child in children do authenticated := authenticated ++ (← visit child)
      return authenticated
    | .hole id =>
      if let some tree ← getInfoHoleIdAssignment? id then return ← visit tree
      return #[]

/-- H6 makes `read` partial: a problem that Lean's elaborator leaves stuck at
the end of a reading means the string has no reading, even when the term no
longer mentions the problem. Only this reading's problems are pending here. -/
private def requireNoPendingProblems : TermElabM Unit := do
  if let some id := (← getThe Term.State).pendingMVars.head? then
    -- Lean's own report: a stuck instance problem or a failed coercion.
    if let some decl ← getSyntheticMVarDecl? id then reportStuckSyntheticMVar id decl
    throwError "reading: elaboration problem is stuck{indentExpr (← instantiateMVars (← id.getType))}"

private def elaborateReading (s : Syntax) (expected : Option Expr) : TermElabM Expr := do
  let e ← withSynthesizeLight <| elabTerm s expected
  let e ← if expected.any Expr.isSort then withSynthesizeLight (ensureType e) else pure e
  -- Unify with the expected type before default instances can choose a different one.
  let expression ← withSynthesizeLight <| ensureHasType expected e
  synthesizeSyntheticMVars (postpone := .partial)
  requireNoPendingProblems
  return expression

/-- Only a token used as a binder by the author can label a witness. The probe
marks the lambda itself. A new lambda built by application elaboration therefore
has no mark, even when its type mentions a written binder with the same name. -/
private def writtenBinderName (tree id : Syntax) : Name := Id.run do
  unless id.isIdent && (id.getHeadInfo matches .original ..) && !id.getId.hasMacroScopes &&
      id.getId != `_ && (tree.find? (Syntax.structRangeEq id ·)).isSome do return .anonymous
  return id.getId

/-- Once Lean has expanded a lambda's binders, bracketed groups put their
identifiers in slot one. A bare identifier or hole occupies one position. -/
private def binderIds (binder : Syntax) : Array Syntax :=
  if binder.isIdent || binder.isOfKind ``Lean.Parser.Term.hole then #[binder]
  else if binder.isOfKind ``Lean.Parser.Term.instBinder then #[binder[1][0]]
  else binder[1].getArgs

private def markBinders (tree : Syntax) (key : Name) : List Syntax → Expr → Expr
  | id :: ids, e =>
    let next := markBinders tree key ids
    let e := match e with
      | .lam n d b bi => Expr.lam n d (next b) bi
      | .forallE n d b bi => Expr.forallE n d (next b) bi
      | other => other
    let name := writtenBinderName tree id
    if name.isAnonymous || !e.isBinding then e else .mdata (KVMap.empty.setName key name) e
  | [], e => e

/-- Read the marks into a separate copy for name lookup. All unmarked
binders, including any binders imported inside types, have no source name. -/
private partial def binderSourceCopy (key : Name) (e : Expr) (written := Name.anonymous) : Expr := Id.run do
  match e with
  | .mdata md inner =>
    if md.contains key then return binderSourceCopy key inner (md.getName key)
    return .mdata md (binderSourceCopy key inner written)
  | .lam _ d b bi => return .lam written (binderSourceCopy key d) (binderSourceCopy key b) bi
  | .forallE _ d b bi => return .forallE written (binderSourceCopy key d) (binderSourceCopy key b) bi
  | .letE _ t v b dep => return .letE .anonymous (binderSourceCopy key t) (binderSourceCopy key v) (binderSourceCopy key b) dep
  | other => return ← other.traverseChildren (fun child => pure (binderSourceCopy key child))

/-- A possible named witness anywhere in this formula. -/
def hasWitnessBinder (formula : Expr) : Bool :=
  (formula.find? fun e => (e.isAppOfArity ``Exists 2 || e.isAppOfArity `ExistsUnique 2) &&
    e.appArg!.consumeMData.isLambda).isSome

/-- Reading binder origins must not advance the fresh identifiers printed in
proof records. Only source names or a renamed copy of an existing term escape. -/
def inspectingBinders {α : Type} (action : TermElabM α) : TermElabM α := do
  let saved ← Term.saveState
  try action finally
    set saved.elab
    set saved.meta.meta
    set saved.meta.core.toState

/-- Inspect the same screened syntax in its original telescope. Neither the
probe's annotations nor its elaborator state enter a proof or a reading record. -/
def writtenBinderSource (i : Interface) (ctx : Telescope) (syntaxTree : TermElabM Syntax) (formula : Expr)
    (expected : Option Expr := some (.sort .zero)) : TermElabM Expr := do
  unless (formula.find? (·.isBinding)).isSome do return formula
  inspectingBinders do
    let tree ← syntaxTree
    setPostponed {}
    modifyThe Term.State fun state => {state with pendingMVars := []}
    let key ← mkFreshUserName `artaWrittenBinder
    let mark (bs : Array Syntax) := markBinders tree key (bs.flatMap binderIds).toList
    let markedFun : TermElab := fun stx expected => do
      let `(fun $bs* => $body) := stx | throwUnsupportedSyntax
      let (binders, _, _) ← liftMacroM (expandFunBinders bs body)
      return mark binders (← elabFun stx expected)
    let markedForall : TermElab := fun stx expected => do
      let `(forall $bs*, $_) := stx | throwUnsupportedSyntax
      return mark bs (← elabForall stx expected)
    let markedArrow : TermElab := fun stx expected => do
      return mark #[stx[0]] (← elabDepArrow stx expected)
    let env := [(``Lean.Parser.Term.fun, markedFun), (``Lean.Parser.Term.forall, markedForall),
        (``Lean.Parser.Term.depArrow, markedArrow)].foldl (init := i.ambient) fun env (kind, reader) =>
      termElabAttribute.ext.addLocalEntry env {key := kind, declName := key, isBuiltin := true, value := reader}
    let decls := (ctx.foldl (init := []) fun ds d => d :: ds).reverse
    let copy ← withEnv env <| withLCtx ctx #[] <| withLocalInstances decls do
      let tagged ← withoutErrToSorry (elaborateReading tree expected)
      let copy := binderSourceCopy key (← instantiateMVars tagged)
      unless ← isDefEq copy formula do throwError "binder source differs from the stated formula"
      return ← instantiateMVars copy
    unless sameTerm copy (← instantiateMVars formula) do throwError "binder source differs from the stated formula"
    return ← IO.ofExcept (withWrittenBinderNames formula (binderNames copy))

/-- Only the reading of this one syntax tree is in flight. Native synthesis and
the audits finish before its term can become another string's input. -/
private def elaborateSyntax (i : Interface) (sig : Signature) (ctx : Telescope) (s : Syntax)
    (expected : Option Expr) (stated : Bool := false) (authored : Option String := none)
    (reference : Option Telescope := none) (marked : FVarIdSet := {})
    (pointwise : Option NativeOracle.PointwiseSource := none) (formulaRoot : Option Bool := none)
    (hypotheses : Array Syntax := #[]) : ReadM NativeElaboration := do
  let source := (pointwise.map (·.formula)).getD (s.reprint.getD (toString s))
  let independent ← NativeOracle.observe i.ambient sig ctx (reference.getD ctx) marked
    (authored.getD source) expected pointwise
  let decls := (ctx.foldl (init := []) fun ds d => d :: ds).reverse
  withEnv i.ambient <| withLCtx ctx #[] <| withLocalInstances decls <| withEnableInfoTree true do
    let precedingTrees ← getResetInfoTrees
    -- `read` is a function of its arguments alone (H6): problems pending before
    -- this reading are not its input, and none of its own survives it.
    let outerPending := (← getThe Term.State).pendingMVars
    modifyThe Term.State fun state => {state with pendingMVars := []}
    try
      let previous ← getMCtx
      let expression ← elaborateReading s expected
      let trees := (← getInfoState).trees
      let telescope ← instantiateReadingTelescope ctx
      let expected ← expected.mapM instantiateMVars
      let term ← instantiateMVars expression
      auditReadIdentifiers i.ambient (i.eliminators.map (·.name)) sig s stated trees
      if stated then
        -- The core rule supplies the position. A binder, for example, can state
        -- a proposition even when elaboration received no expected type.
        let proposition := formulaRoot.getD true && (← isProp term)
        i.checkStatedText s proposition hypotheses trees term
          (elaborateReading s expected)
        let fresh := (← getMCtx).decls.toList.filterMap fun (id, _) =>
          if previous.decls.contains id then none else some id
        let ids := fresh.toArray ++ (← readInfoMVars trees)
        let coercions ← checkNativeInstanceOccurrences telescope ids trees
        checkNativeInstances telescope (← nativeInstancePatterns telescope ids)
          (← inferredArgumentPatterns telescope ids) expression coercions
      if expected.any Expr.hasExprMVar then throwError "unresolved written expected type"
      if clean : term.hasExprMVar = false then
        return {term, noExprMVars := clean, previous, source, telescope, expected, independent}
      else throwError "unresolved written term"
    finally
      modifyThe Term.State fun state => {state with pendingMVars := outerPending}
      let trees ← getResetInfoTrees
      modifyInfoState fun state => {state with trees := precedingTrees ++ trees}

private def checkCarriedFact (facts ctx : Telescope) (argument domain : Expr) : ReadM Unit :=
  withLCtx ctx #[] do
    let .fvar id := argument.consumeMData
      | throwError "stated: carried proof argument is not a telescope fact; argument {argument}; domain {domain}; argument expression {repr argument}; domain expression {repr domain}"
    let some d := facts.find? id
      | throwError "stated: carried proof argument is not a telescope fact; argument {argument}; domain {domain}; argument expression {repr argument}; domain expression {repr domain}"
    if d.isLet then throwError "stated: carried proof argument is a definition, not a telescope fact: {argument}"
    unless sameTerm d.type domain.consumeTypeAnnotations do
      throwError "stated: carried fact formula is not the argument's exact type; argument {argument}; fact formula {d.type}; domain {domain}; fact expression {repr d.type}; domain expression {repr domain}"


/-- Audit the callee's binder, not the argument's class name. Instance resolution
belongs to reading; its proof terms are recorded, not treated as author-supplied
proof identifiers. All other carried proofs obey the exact-fact clause of H6.
Raw justifications also record their Prop-valued instances, without imposing
the stated-term restrictions on their explicit proof arguments. -/
private partial def auditReading (i : Interface) (sig : Signature)
    (facts ctx : Telescope) (source : String) (stated : Bool) (e : Expr)
    (inInstance : Bool := false) (headingParameters : Nat := 0) : ReadM Unit := do
  match e with
  | .app f a =>
    let fnType ← infer i.ambient sig ctx f
    let env ← kernelEnv i.ambient sig
    modify fun st => { st with kernelCalls := st.kernelCalls + 1 }
    let fnType ← match Kernel.whnf env ctx fnType with
      | .ok ty => pure ty
      | .error ex => Arta.throwKernelError ex
    let .forallE _ domain _ binder := fnType | throwError "reading: application head is not a function"
    if ← proposition i.ambient sig ctx domain then
      if binder.isInstImplicit then
        modify fun st => { st with readInstances := st.readInstances.push {
          source, telescope := ctx, callee := f, argument := a, domain } }
      else if stated && !inInstance then checkCarriedFact facts ctx a domain
    auditReading i sig facts ctx source stated f inInstance
    auditReading i sig facts ctx source stated a (inInstance || binder.isInstImplicit)
  | .lam n type body info | .forallE n type body info =>
    auditReading i sig facts ctx source stated type inInstance
    withLCtx ctx #[] <| withLocalDecl n info type fun x => do
      let inside := if headingParameters > 0 then facts.mkLocalDecl x.fvarId! n type info else facts
      auditReading i sig inside (← getLCtx) source stated (body.instantiate1 x) inInstance (headingParameters - 1)
  | .letE n type value body _ =>
    auditReading i sig facts ctx source stated type inInstance
    auditReading i sig facts ctx source stated value inInstance
    withLCtx ctx #[] <| withLetDecl n type value fun x => do
      auditReading i sig facts (← getLCtx) source stated (body.instantiate1 x) inInstance
  | .proj _ _ value =>
    let domain ← infer i.ambient sig ctx value
    if stated && !inInstance && (← proposition i.ambient sig ctx domain) then checkCarriedFact facts ctx value domain
    auditReading i sig facts ctx source stated value inInstance
  | .mdata _ value => auditReading i sig facts ctx source stated value inInstance
  | .const name _ =>
    if stated && !inInstance then
      let some ci := i.ambient.toKernelEnv.find? name | throwError "raw: unknown constant {name}"
      if ← proposition i.ambient sig {} ci.type then
        throwError "stated: resolved term names a result: {name}"
  | _ => pure ()

def checkStatedReading (i : Interface) (sig : Signature) (ctx : Telescope)
    (e : Expr) (source : String := "") (headingParameters : Nat := 0) : ReadM Unit :=
  auditReading i sig ctx ctx source true e false headingParameters

private def lastFact (i : Interface) (ctx : Telescope)
    (equationFacts : FVarIdSet) : ReadM LocalDecl := do
  let mut last : Option LocalDecl := none
  for d in ctx do
    if !d.isLet && !equationFacts.contains d.fvarId &&
        (← proposition i.ambient i.signature ctx d.type) then last := some d
  match last with
  | some d => pure d
  | none => throwError "raw: this has no preceding fact"

/-- Resolution uses the original telescope; surviving labels are checked by identity. -/
private def referenceSyntax (ctx : Telescope) (d : LocalDecl) : ReadM Syntax := do
  unless (ctx.find? d.fvarId).isSome do
    throwError "raw: referenced fact {d.userName} is absent after restriction"
  withLCtx ctx #[] do return (← Term.exprToSyntax d.toExpr).raw

private partial def referenceProjection (base : Syntax) : Name → ReadM Syntax
  | .str .anonymous "this" => pure base
  | .str receiverName field => do
    let receiver ← referenceProjection base receiverName
    pure (mkNode `Lean.Parser.Term.proj #[receiver, mkAtom ".", mkIdent (Name.mkSimple field)])
  | _ => throwError "raw: unsupported projection reference"

/-- A removed local name must not fall through to an identically named global.
Rebinding a removed label inside a raw term is outside this pilot's binder subset. -/
private partial def rejectRemovedLabels (removed : NameSet) (s : Syntax) : ReadM Unit := do
  if s.getKind == hygieneInfoKind then return
  if s.getKind == `Lean.Parser.Term.namedArgument then
    rejectRemovedLabels removed s[3]
    return
  if s.isIdent && (removed.contains s.getId ||
      (localProjectionBase? {} removed s.getId false).isSome) then
    throwError "raw: original local {s.getId} is absent after restriction"
  for child in s.getArgs do rejectRemovedLabels removed child

/-- Resolve global overloads in Σ while retaining Lean's local-first lookup.
Preresolution metadata does not change the source text or binder names. -/
partial def restrictIdentifiers (i : Interface) (sig : Signature) : Syntax → ReadM Syntax
  | .ident info raw name _ => do
    let candidates := ResolveName.resolveGlobalName i.ambient (← getOptions)
      (← getCurrNamespace) (← getOpenDecls) name
    let allowed := candidates.filter (fun (candidate, _) => sig.contains candidate)
    return .ident info raw name (allowed.map fun (candidate, fields) => .decl candidate fields)
  | .node info kind args => return .node info kind (← args.mapM (restrictIdentifiers i sig))
  | other => pure other

def parseRaw (i : Interface) (sig : Signature) (ctx : Telescope) (text : String)
    (originalCtx : Option Telescope := none) (stated : Bool := false) : ReadM Syntax := do
  let s ← match Parser.runParserCategory i.ambient `term text with
    | .ok s => pure s
    | .error e => throwError "raw parse failed: {e}"
  checkKinds i s
  checkTermNames i sig (originalCtx.getD ctx) {} stated s
  let removed := (originalCtx.getD ctx).foldl (init := {}) fun ns d =>
    if (ctx.find? d.fvarId).isSome then ns else ns.insert d.userName
  rejectRemovedLabels removed s
  restrictIdentifiers i sig s

/-- Check the exact reading, including its raw-term proof-argument audit. -/
def checkRawReading (i : Interface) (sig : Signature) (ctx : Telescope) (text : String)
    (e : Expr) (expectedType : Option Expr := none) : ReadM Unit := do
  let e ← instantiateMVars e
  if let some ty := expectedType then
    typed i.ambient sig ctx e (← instantiateMVars ty)
  else
    let _ ← infer i.ambient sig ctx e
    pure ()
  auditReading i sig ctx ctx text false e

end NativeReading

abbrev rootRawKinds := NativeReading.rootRawKinds

/-- Native code receives only the kernel infrastructure, never a derivation. -/
private def runNative {α : Type} (action : ReadM α) : CheckM α := do
  let cache ← get
  let (value, state) ← (Term.withoutErrToSorry action).run {
    environments := cache.environments, kernelCalls := cache.kernelCalls,
    replayMillis := cache.replayMillis, readInstances := cache.readInstances }
  modify fun cache => {cache with
    environments := state.environments, kernelCalls := state.kernelCalls,
    replayMillis := state.replayMillis, readInstances := state.readInstances}
  return value

private def withReadingRollback {α : Type} (action : CheckM α) : CheckM α := do
  let cache ← get
  let saved ← Term.saveState
  try action
  catch error =>
    saved.restore
    set cache
    throw error

/-- Neither a postponed equation brought in by the caller nor an assignment
left over from this read may determine a different string's result. -/
private def withReadingScope {α : Type} (action : CheckM α) : CheckM α := do
  let saved ← Term.saveState
  try
    setPostponed {}
    action
  finally saved.restore (restoreInfo := true)

private def sealExpression (value : Expr) : CheckM ClosedExpression := do
  unless ← processPostponed (mayPostpone := false) do throwError "unresolved written universe constraints"
  let term ← instantiateMVars value
  if clean : term.hasMVar = false then return {term, noMVars := clean}
  if term.hasExprMVar then throwError "unresolved native phase result"
  throwError "unresolved or loose variable in {term}: unresolved recorded universe instance"

/-- A computed result has no written constant vectors to match. -/
def readExpressionPhase (action : ReadM Expr) : CheckM ClosedExpression :=
  withReadingRollback <| withReadingScope do sealExpression (← runNative action)

private def sealRecordedReading (ambient : Environment) (record : RecordedReading)
    (index : Nat) (reading : ReadingCandidate) (quotedFact : Option LocalDecl) :
    CheckM ClosedExpression := do
  let source := reading.source
  let mismatch := if quotedFact.isSome then m!"recorded levels do not match the quoted fact at {index}: {source}"
    else m!"wrong recorded reading at {index}: {source}"
  unless record.source == source do throwError "recorded reading source differs at {index}: {source}"
  let parameters := (← get).universeParams ++ universeParameters reading.telescope (.sort .zero)
  let occurrences := constantUniverseOccurrences reading.term
  for occurrence in [:occurrences.size] do
    let (name, levels) := occurrences[occurrence]!
    let some recorded := record.levels[occurrence]? |
      throwError "missing recorded constant occurrence at {index}:{occurrence}: {source}"
    checkRecordedUniverses ambient parameters (Lean.mkConst name recorded)
    for (native, fixed) in levels.zip recorded do
      unless ← isLevelDefEq (← instantiateLevelMVars native) fixed.normalize do
        throwError mismatch
  unless occurrences.size == record.levels.size do
    throwError "unused recorded constant occurrences at {index}: {source}"
  let closed ← sealExpression reading.term
  unless constantUniverseVectors closed.term == record.levels.map (List.map Level.normalize) do
    throwError mismatch
  if let some fact := quotedFact then
    unless sameQuotedFormula closed.term fact.type do throwError mismatch
  return closed

/-- Seal one source before its term can become another source's input. When producing
a quotation record, its already selected fact supplies the proposed constant vectors. -/
private def sealReading (ambient : Environment) (candidate : ReadingCandidate) (stated : Bool)
    (quotedFact : Option LocalDecl := none) : CheckM Reading := do
  let cache ← get
  let record ← match cache.readingInstances with
    | some records =>
      let some record := records[cache.readingCursor]? |
        throwError "missing recorded reading at {cache.readingCursor}: {candidate.source}"
      pure (some record)
    | none => pure <| quotedFact.map fun fact =>
        {source := candidate.source, levels := constantUniverseVectors fact.type : RecordedReading}
  let closed ← match record with
    | some record => sealRecordedReading ambient record cache.readingCursor candidate quotedFact
    | none =>
      let term ← if cache.generalizeOpenLevels && candidate.term.hasLevelMVar then do
          let names := (← Term.getLevelNames) ++ universeParameters candidate.telescope candidate.term
          Term.withLevelNames names (Term.levelMVarToParam candidate.term)
        else pure candidate.term
      sealExpression term
  let telescope ← instantiateReadingTelescope candidate.telescope
  let fixed ← candidate.expected.mapM instantiateMVars
  if hc : telescopeHasMVars telescope = false then
    if he : fixed.any Expr.hasMVar = false then
      let reading : Reading := {
        toClosedExpression := closed, ambient, source := candidate.source,
        telescope, expected := fixed, stated, independent := candidate.independent,
        noTelescopeMVars := hc, noExpectedMVars := he}
      modify fun cache => {cache with
        completedReadings := cache.completedReadings.push reading,
        readingCursor := if cache.readingInstances.isSome then cache.readingCursor + 1 else cache.readingCursor}
      return reading
    else throwError "unresolved recorded universe instance in written expected type"
  else throwError "unresolved recorded universe instance in written telescope"

/-- Only this module can choose between book text and a Lean term from a justification
or the setup. A caller reading book text enters at `readStated` or `readStatedSyntax`. -/
private inductive ReadingInput where
  | stated (tree : Syntax)
  | leanTerm (tree : Syntax)

/-- The same native elaboration that reads a link reads its operands. In particular,
a notation may reverse them in the resulting expression. -/
private partial def writtenOperand (operand : Syntax) (trees : PersistentArray InfoTree) :
    TermElabM Expr := do
  for tree in trees do
    if let some e ← visit tree then return ← instantiateMVars e
  -- Lean can remove grouping parentheses before recording a term node.
  if operand.isOfKind ``Lean.Parser.Term.paren then return ← writtenOperand operand[1] trees
  throwError "surface: missing reading for the written chain operand {operand}"
where
  visit : InfoTree → TermElabM (Option Expr)
    | .context _ child => visit child
    | .hole id => do
      if let some filled ← getInfoHoleIdAssignment? id then visit filled else pure none
    | .node info children => do
      if let .ofTermInfo ti := info then
        if ti.stx == operand then return some ti.expr
      for child in children do
        if let some e ← visit child then return some e
      return none

private def readSyntaxWithOperands (i : Interface) (sig : Signature) (ctx : Telescope) (input : ReadingInput)
    (expected : Option Expr) (authored : Option String := none)
    (reference : Option Telescope := none) (marked : FVarIdSet := {})
    (pointwise : Option NativeOracle.PointwiseSource := none) (formulaRoot : Option Bool := none)
    (hypotheses : Array Syntax := #[]) (operands : Option (Syntax × Syntax) := none) :
    CheckM (Reading × Option (ClosedExpression × ClosedExpression)) := do
  let (s, stated) := match input with
    | .stated tree => (tree, true)
    | .leanTerm tree => (tree, false)
  let (reading, endpoints) ← withReadingScope do
    if operands.isSome then discard getResetInfoTrees
    let candidate ← runNative do
      let native ← NativeReading.elaborateSyntax i sig ctx s expected stated authored reference marked pointwise formulaRoot hypotheses
      native.candidate
    let reading ← sealReading i.ambient candidate stated
    let endpoints ← operands.mapM fun (left, right) => do
      let trees := (← getInfoState).trees
      return (← sealExpression (← writtenOperand left trees), ← sealExpression (← writtenOperand right trees))
    return (reading, endpoints)
  -- Some callers give Lean an unknown expected sort or function codomain.
  -- Export only its checked specialization, never the reader's entire MCtx.
  if let some input := expected then
    if input.hasMVar then
      withEnv i.ambient <| withLCtx ctx #[] do
        unless ← isDefEq input reading.expected.get! do throwError "inconsistent written expected type"
  return (reading, endpoints)

private def readSyntax (i : Interface) (sig : Signature) (ctx : Telescope) (input : ReadingInput)
    (expected : Option Expr) (authored : Option String := none)
    (reference : Option Telescope := none) (marked : FVarIdSet := {})
    (pointwise : Option NativeOracle.PointwiseSource := none) (formulaRoot : Option Bool := none)
    (hypotheses : Array Syntax := #[]) : CheckM Reading := do
  return (← readSyntaxWithOperands i sig ctx input expected authored reference marked pointwise formulaRoot hypotheses).1

def parseRaw (i : Interface) (sig : Signature) (ctx : Telescope) (text : String)
    (originalCtx : Option Telescope := none) (stated : Bool := false) : CheckM Syntax :=
  runNative (NativeReading.parseRaw i sig ctx text originalCtx stated)

/-- Preliminary syntax readings retain native level metavariables. Only the
later occurrence reading has a record and can cross the kernel boundary. -/
def previewStatedSyntax (i : Interface) (sig : Signature) (ctx : Telescope) (tree : Syntax)
    (expected : Option Expr) (source : String) (reference : Option Telescope := none)
    (pointwise : Option NativeOracle.PointwiseSource := none) (formulaRoot : Option Bool := none) :
    TermElabM Expr := do
  let reading ← (NativeReading.elaborateSyntax i sig ctx tree expected true (some source) reference
    (pointwise := pointwise) (formulaRoot := formulaRoot)).run' {}
  return reading.term

def previewStated (i : Interface) (sig : Signature) (ctx : Telescope) (text : String)
    (expected : Option Expr := none) (originalCtx : Option Telescope := none)
    (formulaRoot : Option Bool := none) : TermElabM Expr := do
  let tree ← (NativeReading.parseRaw i sig ctx text originalCtx true).run' {}
  previewStatedSyntax i sig ctx tree expected text originalCtx (formulaRoot := formulaRoot)

def previewStatedOperands (i : Interface) (sig : Signature) (ctx : Telescope) (tree : Syntax)
    (source : String) (left right : Syntax) : TermElabM (Expr × Expr × Expr) := do
  let previous ← getResetInfoTrees
  try
    let formula ← previewStatedSyntax i sig ctx tree (some (.sort .zero)) source
    let trees := (← getInfoState).trees
    return (formula, ← writtenOperand left trees, ← writtenOperand right trees)
  finally
    modifyInfoState fun st => {st with trees := previous ++ st.trees}

def checkReadingPhase (action : ReadM Unit) : CheckM Unit :=
  withReadingRollback <| withReadingScope <| runNative action

def checkStatedReading (i : Interface) (sig : Signature) (ctx : Telescope)
    (e : Expr) (source : String := "") (headingParameters : Nat := 0) : CheckM Unit :=
  runNative (NativeReading.checkStatedReading i sig ctx e source headingParameters)

private def auditStatedTerm (i : Interface) (sig : Signature) (reading : Reading)
    (authored : Option String) (headingParameters : Nat := 0) : CheckM Unit := do
  if let some ty := reading.expected then typed i.ambient sig reading.telescope reading.term ty
  else discard <| infer i.ambient sig reading.telescope reading.term
  checkStatedReading i sig reading.telescope reading.term (authored.getD reading.source) headingParameters

def readStatedSyntax (i : Interface) (sig : Signature) (ctx : Telescope) (s : Syntax)
    (expected : Option Expr) (authored : Option String := none)
    (reference : Option Telescope := none) (headingParameters : Nat := 0)
    (pointwise : Option NativeOracle.PointwiseSource := none) (formulaRoot : Option Bool := none)
    (hypotheses : Array Syntax := #[]) : CheckM Expr := withReadingRollback do
  let reading ← readSyntax i sig ctx (.stated s) expected authored reference
    (pointwise := pointwise) (formulaRoot := formulaRoot) (hypotheses := hypotheses)
  auditStatedTerm i sig reading authored headingParameters
  return reading.term

/-- Read the proposition and both authored operands, under its single occurrence record. -/
def readStatedOperands (i : Interface) (sig : Signature) (ctx : Telescope) (tree : Syntax)
    (authored : String) (left right : Syntax) : CheckM (Expr × Expr × Expr) := withReadingRollback do
  let (reading, some (a, b)) ← readSyntaxWithOperands i sig ctx (.stated tree) (some (.sort .zero))
      (some authored) (operands := some (left, right)) | throwError "surface: missing chain operands"
  auditStatedTerm i sig reading (some authored)
  return (reading.term, a.term, b.term)

/-- Native reading fixes the identity from the text and the telescope. Sealing checks
the recorded instance against that declaration before either kind of citation can use it. -/
def readQuotedFact? (i : Interface) (sig : Signature) (ctx : Telescope) (s : Syntax)
    (authored : Option String := none) : CheckM (Option LocalDecl) :=
  withReadingRollback <| withReadingScope do
    let (candidate, denotation) ← runNative do
      let native ← NativeReading.elaborateSyntax i sig ctx s (some (.sort .zero)) true authored
      let candidate ← native.candidate
      return (candidate, ← quotedFact? candidate.telescope candidate.term)
    let some fact := denotation | return none
    let reading ← sealReading i.ambient candidate true (some fact)
    auditStatedTerm i sig reading authored
    return some fact

private partial def resolveReferences (i : Interface) (sig : Signature) (ctx original : Telescope)
    (equationFacts : FVarIdSet) (s : Syntax) : CheckM Syntax := do
  if s.isIdent && s.getId == `this then
    let fact ← runNative (NativeReading.lastFact i original equationFacts)
    modify fun st => {st with references := st.references.push ⟨s, fact.fvarId⟩}
    runNative (NativeReading.referenceSyntax ctx fact)
  else if s.isIdent && NativeReading.localProjectionBase? original {} s.getId == some `this then
    let fact ← runNative (NativeReading.lastFact i original equationFacts)
    modify fun st => {st with references := st.references.push ⟨s, fact.fvarId⟩}
    runNative do
      NativeReading.referenceProjection (← NativeReading.referenceSyntax ctx fact) s.getId
  else if NativeReading.isQuotation s then
    runNative (NativeReading.checkTermNames i sig original {} true s[1])
    let some fact ← readQuotedFact? {i with checkStatedText := fun _ _ _ _ _ _ => pure ()} sig original s[1]
      | throwError "raw: no fact matches the quoted formula structurally"
    modify fun st => {st with references := st.references.push ⟨s, fact.fvarId⟩}
    runNative (NativeReading.referenceSyntax ctx fact)
  else if s.getKind == `Lean.Parser.Term.namedArgument then
    match s with
    | .node info kind args =>
      return .node info kind (args.set! 3 (← resolveReferences i sig ctx original equationFacts s[3]))
    | _ => throwError "raw: unsupported named argument shape"
  else
    match s with
    | .node info kind args =>
      return .node info kind (← args.mapM (resolveReferences i sig ctx original equationFacts))
    | _ => pure s

/-- Read Lean text in a justification or the setup. Every book formula and data term uses the stated reader. -/
def readLeanTerm (i : Interface) (sig : Signature) (ctx : Telescope) (text : String)
    (expectedType : Option Expr := none) (originalCtx : Option Telescope := none)
    (equationFacts : FVarIdSet := {}) (recordAt : Option (Array Nat) := none) : CheckM Expr :=
    withReadingRollback do
  let start := (← get).references.size
  let s ← parseRaw i sig ctx text originalCtx
  let s ← resolveReferences i sig ctx (originalCtx.getD ctx) equationFacts s
  let reading ← readSyntax i sig ctx (.leanTerm s) expectedType (some text) originalCtx equationFacts
  runNative (NativeReading.checkRawReading i sig reading.telescope text reading.term reading.expected)
  if let some path := recordAt then
    modify fun st => {st with rawArguments := st.rawArguments.push ⟨path, reading, st.references.extract start⟩}
  return reading.term

/-- Report the written formula when the reader rejects its syntax, type or record. -/
def withStatedSource {α : Type} (text : String) (action : CheckM α) : CheckM α := withReadingRollback do
  try action catch error => throwError "stated read `{text}` failed: {error.toMessageData}"

def readStated (i : Interface) (sig : Signature) (ctx : Telescope) (text : String)
    (expectedType : Option Expr := none) (originalCtx : Option Telescope := none)
    (_equationFacts : FVarIdSet := {}) (formulaRoot : Option Bool := none) : CheckM Expr := withStatedSource text do
  let s ← parseRaw i sig ctx text originalCtx true
  readStatedSyntax i sig ctx s expectedType (some text) originalCtx (formulaRoot := formulaRoot)

end ArtaCore
