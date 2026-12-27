import ArtaReader.StandingTable
import ArtaReader.IdentSlot
import ArtaReader.ReadBack
import ArtaReader.Theorems
import ArtaReader.Phrases
import ArtaReader.Plumbing

/-!
# Standing assumptions and fixed parameters

A text fixes variables and assumptions for a stretch of text:

    Throughout, let d ∈ ℕ and ε, L ∈ ℝ, and suppose 0 ≤ ε, 0 ≤ L, and ε ≤ 2 / 3 ^ (d + 1)
    Throughout, let F be a field, and let V be a vector space over F

`Throughout,` is followed by a statement preamble's `let` and `suppose` clauses, joined by
`, and`, and ends by layout (`ArtaReader.Preamble`). It declares Lean `variable`s:

- **Variables**, with the preamble's readings (`x ∈ T` with `T` a type is `x : T`, `x ⊆ T` is
  `x : Set T`). A variable is implicit exactly when it is a type, or a later variable's type or a
  later class supposition mentions it, as Mathlib writes `{X : Type*}` and `{V : Type*}
  [AddCommGroup V]`; a supposition that is not a class does not count, since it is not a parameter
  of every declaration. A variable whose type the text leaves to be inferred and which is a type
  gets a universe of its own, `Type _`. `let V be a <phrase>` is the variable `V` and the
  supposition the phrase `V is a <phrase>` states (`ArtaReader.Phrases`), or `V` alone where the
  phrase supposes nothing, as `let X be a set` does.
- **Class suppositions** are instance variables, which Lean includes in a declaration exactly
  when all their variables are.
- **Other suppositions** are hypotheses, `variable (h : p)`, registered as conditional binders
  (`Theorems.addConditionalBinder`) that a theorem includes when its statement uses every
  variable the supposition mentions, as Lean includes an instance; an unnamed one is inaccessible,
  for automation. A definition takes only what its body uses, by Lean's own rule.

**One name, one meaning.** A `Throughout` lasts to the `end` of the section or namespace it is
written in, as `variable` does, and until then nothing binds one of its names again, a variable's or
a fact's (`Names.meaning?`): what was said of the first would go without a word. That holds in a proof
too whose statement does not use the name, and whose Lean context therefore lacks it (`introducedIn`).
A text that wants the letter for something else ends the section.

**Fixed names (P2).** After a definition made under standing variables, `suppressFixed` lets the
text write it without them inside the file, `U ℓ` for `Useq ε L ℓ`; outside, it takes them. A
fixed name is read in Lean's identifier slot by ArtaReader's one reader there (`IdentSlot.reader`),
not by a token, so it never becomes a keyword; it applies the standing variables by their unique ids, as hygiene makes
`local notation` do. A name that stands for a standing definition has a meaning, so it is not bound
again (`Names.meaning?`).

**Adaptors.** Where a `Throughout` makes a variable a structure, the Almanac's
adaptors registered for that structure (`@[standing_adaptor]`) become local instances, their
field taken from the structure instance in context (`registerStructureInstance`).
-/

namespace Arta.Standing

open Lean Parser Elab Command

-- This empty marker records scalar inference and carries no mathematical premise.
attribute [plumbing_class] Scalars

/-! ## Fixed names -/

/-- The identifier `arg`'s unique id stands for, resolved to that section variable and to no
local of the same name, as an identifier from `local notation` is. -/
def argumentIdent (ref : Syntax) (arg : FixedArgument) : Term :=
  match (mkIdentFrom ref arg.uid).raw with
  | .ident info raw val _ => ⟨.ident info raw val [.decl arg.uid []]⟩
  | other => ⟨other⟩

open Term in
/-- A fixed name means its constant applied to the section variables it was fixed with, by their
unique ids (`argumentIdent`). Read as a pattern, which would bind it, it is refused: it stands for
the standing definition. Where a local of the same name is bound, the binding is refused
(`Names.meaning?`), and the name means the local, so that the refusal is reported once. -/
@[term_elab Arta.IdentSlot.fixedName] def elabFixedName : TermElab := fun stx expected? => do
  let id := stx[0]
  let name := id.getId
  let some fixed := (fixedIn (← getEnv)).find? name |
    elabTerm (mkIdentFrom id name) expected?
  if (← read).inPattern then
    throwErrorAt id (← Names.refusal name (.standing fixed))
  if ((← getLCtx).findFromUserName? name).isSome then
    return ← elabTerm (mkIdentFrom id name) expected?
  -- While the section's own variables are read, as a later `variable`'s type is, they are locals
  -- under their own names.
  let inSection := !(← read).sectionFVars.isEmpty
  let args : Array Term := fixed.arguments.map fun arg =>
    if inSection then argumentIdent id arg else ⟨mkIdentFrom id arg.userName⟩
  let term ← `(@$(mkCIdentFrom id fixed.constant (canonical := false)) $args*)
  withMacroExpansion stx term do
    let value ← elabTerm term none
    -- `@` fixes the section variables by position. Any later implicit parameters still
    -- belong to ordinary application inference, including a structure's determined scalars.
    ensureHasType expected? (← elabAppArgs value #[] #[] expected? false false)

/-- The section variables of the current scope, each with the name its binder gives it and its
unique id, in order. -/
def sectionVariables : CommandElabM (Array (Name × Name)) := do
  let scope ← getScope
  let ids ← scope.varDecls.flatMapM getBracketedBinderIds
  return ids.zip scope.varUIds

/-- Let the text write `decl`, a definition made under standing variables, as `fixed` without them
inside the current scope (P2): `fixed` stands for `decl` applied to the section variables that are
its leading parameters. Outside the scope, and in other files, `decl` takes them. `fixed` must not
already name a variable here. -/
def suppressFixed (decl : Name) (fixed : Name) : CommandElabM Unit := do
  let variables ← sectionVariables
  if variables.any (·.1 == fixed) then
    throwError "{fixed} is a standing variable here, so it cannot also stand for {decl}"
  if (getTokenTable (← getEnv)).find? fixed.toString |>.isSome then
    throwError "{fixed} is notation here, a token Lean reads before any name, so it cannot \
      stand for {decl}; choose another name"
  let info ← getConstInfo decl
  -- The leading parameters of `decl` that are section variables, matched in order: by name, and
  -- an anonymous instance variable by an instance parameter.
  let mut arguments := #[]
  let mut next := 0
  let mut type := info.type
  repeat
    let .forallE binder _ body bi := type | break
    let found := (variables.extract next variables.size).findIdx? fun (id, _) =>
      id == binder || (id.isAnonymous && bi == .instImplicit)
    let some offset := found | break
    let (id, uid) := variables[next + offset]!
    let userName := if id.isAnonymous then binder else id
    arguments := arguments.push ({ uid, userName, explicit := bi.isExplicit } : FixedArgument)
    next := next + offset + 1
    type := body
  if arguments.isEmpty then
    throwError "{decl} takes no standing variable, so there is nothing to leave out of it"
  -- The match must be the section's own variables: `decl` applied to them type-checks.
  runTermElabM fun _ => do
    let ctx ← read
    let fvars := arguments.filterMap (ctx.sectionFVars.find? ·.uid)
    let applied := mkAppN (← mkConstWithLevelParams decl) fvars
    try Meta.check applied
    catch _ => throwError "the leading parameters of {decl} are not the standing variables \
      {arguments.map (·.userName)}"
  modifyEnv (fixedExtension.addLocalEntry · { name := fixed, constant := decl, arguments })

/-! ## The grammar of `Throughout` -/

/-- The word that begins a standing assumption, not reserved. -/
@[run_parser_attribute_hooks] def throughoutWord : Parser :=
  nonReservedSymbol "Throughout" (includeIdent := true)

/-- `let <bindings>`: a standing assumption's variables, read by the one grammar of every `Let`
(`Arta.Binders.letBinders`), as `let V be a vector space over F and W be a vector space over F`,
`let T and S be linear maps from V to W`, `let n ∈ ℕ`. -/
syntax standingLet := (&"let" <|> &"Let") Arta.Binders.letBinders

/-- What separates a standing assumption's `let` clauses: a list separator before `let` again, as
in `let F be a field, and let V be a vector space over F`. -/
syntax standingLetSep := atomic(Preamble.listSep lookahead(&"let" <|> &"Let"))

/-- `suppose <suppositions>`: a standing assumption's suppositions. -/
syntax standingSuppose := (&"suppose" <|> &"Suppose") (&"that")? Preamble.suppositions

/-- `Throughout, let … , and suppose …`: standing variables and suppositions, to the end of the
file or of the section or namespace it is written in; a theorem takes a supposition when it uses
all its variables. -/
syntax (name := throughout) throughoutBoundary(throughoutWord ", "
  ((sepBy1(standingLet, ", ", standingLetSep) (Preamble.listSep standingSuppose)?) <|>
    standingSuppose)) :
  command

/-- A standing assumption's binders are section variables, which the declarations after it use,
as `variable`'s are: the unused-variables linter, which reads one command at a time, ignores
them. -/
@[unused_variables_ignore_fn]
def ignoreStandingBinders : Linter.IgnoreFunction := fun _ stack _ =>
  stack.any (·.1.isOfKind ``throughout)

/-! ## Reading a standing assumption -/

/-- The nodes of the kind `kind` in `stx`, in order. -/
partial def nodesOf (kind : SyntaxNodeKind) (stx : Syntax) : Array Syntax :=
  let inner := stx.getArgs.flatMap (nodesOf kind)
  if stx.isOfKind kind then #[stx] ++ inner else inner

/-- The prose spelling of a phrase-named standing fact follows the unique section
variable Lean introduced for it. -/
structure StandingPhrase where
  uid : Name
  binder : Name
  words : List String
  deriving Inhabited

initialize standingPhrases : SimpleScopedEnvExtension StandingPhrase (NameMap StandingPhrase) ←
  registerSimpleScopedEnvExtension {addEntry := fun table phrase => table.insert phrase.uid phrase, initial := {}}

private def standingItems (stx : Syntax) : MetaM (Array Preamble.Item × NameMap (List String)) := do
  let mut phrases := {}
  let mut items := #[]
  for clause in nodesOf ``standingLet stx do
    items := items ++ (← Preamble.letItems clause[1])
  for clause in nodesOf ``standingSuppose stx do
    for item in clause[2][0].getSepArgs do
      match item[1].getOptional? with
      | none => items := items.push (.supposed ⟨item[0]⟩ none)
      | some naming =>
        checkNamingWord naming
        let name ← namedHypothesis naming[4]
        items := items.push (.supposed ⟨item[0]⟩ (some (mkIdentFrom naming[4] name)))
        if naming[4].isOfKind ``hypothesisPhrase then
          phrases := phrases.insert name (phraseWordsOf naming[4])
  return (items, phrases)

/-- The items of a standing assumption, in the order of the text. -/
def itemsOf (stx : Syntax) : MetaM (Array Preamble.Item) := Prod.fst <$> standingItems stx

/-! ## Declaring a standing assumption -/

/-- Whether `type` is the hole `_`, a type the text leaves to be inferred. -/
def isHole (type : Term) : Bool :=
  type.raw.isOfKind ``Lean.Parser.Term.hole

/-- The parameters of a standing assumption's items, decided as a statement's are
(`Preamble.decide`), then each variable's kind by the standing rule: implicit exactly when it
denotes a type, directly or through `CoeSort`, or a later variable's type or a later class
supposition mentions it, since the parameters of a declaration, which mention a standing type,
are not known here. A variable whose type is
left to be inferred and is a universe gets `Type _` (or `Sort _`), a universe of its own. -/
def standingParameters (items : Array Preamble.Item) : TermElabM (Array Preamble.Parameter) := do
  let params ← Preamble.decide items
  let saved ← saveState
  try
    Term.withoutErrToSorry do
      let binders ← params.mapM fun p => liftMacroM p.binder
      Term.elabBinders binders fun xs => do
        Term.synthesizeSyntheticMVarsNoPostponing
        let types ← xs.mapM fun x => do instantiateMVars (← Meta.inferType x)
        let mut out := #[]
        for p in params, x in xs, i in [0:xs.size] do
          unless p.isVariable do
            out := out.push p
            continue
          let later := (params.zip types).extract (i + 1) params.size
          let mentioned := later.any fun (q, t) =>
            (q.isVariable || q.kind == .inst) && t.containsFVar x.fvarId!
          let type ← match types[i]! with
            | .sort level =>
              if isHole p.type && level.hasMVar then
                if level matches .succ _ then `(Type _) else `(Sort _)
              else pure p.type
            | _ => pure p.type
          let isType ← match types[i]! with
            | .sort level => pure (level matches .succ _)
            | _ => pure (← Binders.typeCarrier? x).isSome
          out := out.push
            { p with kind := if mentioned || isType then .implicit else .explicit, type }
        return out
  catch _ => return params.map fun p => if p.isVariable then { p with kind := .explicit } else p
  finally saved.restore (restoreInfo := true)

/-- The name of the next unnamed standing supposition: `standing<k>`, `k` past every such name in
scope, inaccessible to the text (a hygienic name), distinct when its macro scopes are erased. -/
def nextStandingName (taken : Array Name) : CommandElabM Name := do
  let used := taken.filterMap fun id =>
    match id.eraseMacroScopes with
    | .str .anonymous s => if s.startsWith "standing" then (s.drop 8).toString.toNat? else none
    | _ => none
  let k := used.foldl max 0 + 1
  withFreshMacroScope <| MonadQuotation.addMacroScope (Name.mkSimple s!"standing{k}")

/-- Install the adaptors registered for the structure `structure_` as local instances, each once
in a scope. -/
def installAdaptors (structure_ : Name) : CommandElabM Unit := do
  for adaptor in adaptorsOf (← getEnv) structure_ do
    unless ← liftTermElabM (Meta.isInstance adaptor) do
      liftTermElabM <| registerStructureInstance adaptor .local

/-- Whether the standing name `n` was declared in a section, whose `end` ends it, and not in a
namespace or at the top of the file. -/
def endsWithSection (n : Name) : CommandElabM Bool := do
  let some (_, uid) := (← sectionVariables).findRev? (·.1 == n) | return false
  let scopes := (← get).scopes
  let within := scopes.takeWhile (·.varUIds.contains uid)
  return match within.getLast?, scopes.drop within.length with
    | some own, outer :: _ => own.currNamespace == outer.currNamespace
    | _, _ => false

/-- Elaborate `Throughout, …` (see the module's description). -/
@[command_elab throughout] def elabThroughout : CommandElab := fun stx => do
  let (items, phrases) ← liftTermElabM <| standingItems stx
  let ending ← (items.filterMap (·.name?.map (·.getId))).filterM endsWithSection
  runTermElabM fun _ => do
    Preamble.refuseBoundAgain (← Names.scopeHere) items (.throughout ending)
  let params ← runTermElabM fun _ => standingParameters items
  -- Unnamed suppositions get distinct inaccessible names, instances too: a statement's check
  -- (`StatementCheck`) finds the section variables a theorem includes by their names.
  let mut taken := (← sectionVariables).map (·.1)
  let mut named := #[]
  for p in params do
    if !p.isVariable && p.name.getId.hasMacroScopes then
      let fresh ← nextStandingName taken
      taken := taken.push fresh
      named := named.push { p with name := mkIdentFrom p.name fresh }
    else named := named.push p
  let binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) ←
    liftMacroM <| named.mapM fun p =>
      if p.kind == .inst then `(Lean.Parser.Term.bracketedBinderF| [$p.name : $p.type])
      else p.binder
  let before := (← getScope).varUIds
  elabCommand (← `(command| variable $binders*))
  -- Suppositions that are not classes join a theorem when it uses their variables.
  let hypotheses := named.filter fun p => !p.isVariable && p.kind != .inst
  let variables ← sectionVariables
  let dependencies ← runTermElabM fun _ => do
    let ctx ← read
    hypotheses.mapM fun p => do
      let some (_, uid) := variables.find? (·.1 == p.name.getId) | return #[]
      let some h := ctx.sectionFVars.find? uid | return #[]
      let type ← instantiateMVars (← Meta.inferType h)
      return variables.filterMap fun (id, uid') => do
        let x ← ctx.sectionFVars.find? uid'
        if uid' != uid && !id.isAnonymous && type.containsFVar x.fvarId! then some id else none
  for p in hypotheses, deps in dependencies do
    let binder : Theorems.ConditionalBinder :=
      { binder := p.name.getId, dependencies := deps, mode := .includeIfDependenciesUsed }
    Theorems.addConditionalBinder binder
  let added := variables.filter fun (_, uid) => !before.contains uid
  let (introduced, classes) ← runTermElabM fun _ => do
    let ctx ← read
    let found := added.filterMap fun (name, uid) => (ctx.sectionFVars.find? uid).map (name, uid, ·)
    let introduced ← found.mapM fun (name, uid, x) => do
      let declared ← x.fvarId!.getDecl
      return { uid, name, words? := ← Names.statedAs? declared, isFact := ← Names.isFact declared : Introduced }
    let classes ← found.filterMapM fun (_, _, x) => do
      return (← Meta.whnfR (← instantiateMVars (← Meta.inferType x))).getAppFn.constName?
    return (introduced, classes)
  for new in introduced do
    modifyEnv (introducedExtension.addLocalEntry · new)
    if let some words := phrases.find? new.name then
      modifyEnv (standingPhrases.addLocalEntry · { uid := new.uid, binder := new.name, words })
  -- The adaptors of each structure a class supposition here makes a variable.
  for c in classes.toList.eraseDups do installAdaptors c

/-! ## Parameters a structure determines

A book's structure puts its carrier first and its field after, `VectorSpace V F`, and Lean finds
`F` from the instance in context only if something it is solving names `F`. A definition whose
explicit arguments are about `V` alone, as `U is a subspace of V` (`U : Set V`), `-v` or the
map structure `LinearMap V W`, would leave `VectorSpace V ?F` stuck wherever it is used. A library
says which parameters a structure determines by a structure instance whose class has them as
out-parameters (`@[structure_instance] VectorSpace.scalars : Scalars V F`). So a definition takes
that class as one more instance parameter wherever one of its instances in scope is that
instance's structure argument and the out-parameter is a variable its explicit parameters do not
mention: `F` is then determined by `V` at every use, and the text never writes it. -/

/-- `parameters`, a definition's decided parameters (`Preamble.decide`), with the instance
parameters its structures determine added (see the section's description), each right after the
last parameter it mentions. Elaborated here, in the command's term context with its section
variables, and forgotten. -/
def withDeterminedParameters (parameters : Array Preamble.Parameter) :
    TermElabM (Array Preamble.Parameter) := do
  let instances := structureInstances (← getEnv)
  if instances.isEmpty then return parameters
  let saved ← saveState
  let added ← try
      let binders ← parameters.mapM fun p => liftMacroM p.binder
      Term.withoutErrToSorry <| Term.elabBinders binders fun xs => do
        Term.synthesizeSyntheticMVarsNoPostponing
        let explicit := (parameters.zip xs).filter (·.1.kind == .explicit) |>.map (·.2)
        let explicitTypes ← explicit.mapM fun x => do instantiateMVars (← Meta.inferType x)
        let paramTypes ← xs.mapM fun x => do instantiateMVars (← Meta.inferType x)
        -- What a found class determines counts as determined, so `F` is added once.
        let mut settled : Array Expr := #[]
        let mut found : Array (Expr × Expr) := #[]
        for localInstance in ← Meta.getLocalInstances do
          let instanceType ← instantiateMVars (← Meta.inferType localInstance.fvar)
          for decl in instances do
            let attempt ← saveState
            let result? ← try
                let c ← Meta.mkConstWithFreshMVarLevels decl
                let (args, infos, result) ← Meta.forallMetaTelescopeReducing (← Meta.inferType c)
                let mut matched := false
                for arg in args, info in infos do
                  if !matched && info.isInstImplicit then
                    if ← Meta.isDefEq (← Meta.inferType arg) instanceType then matched := true
                if matched then pure (some (← instantiateMVars result)) else pure none
              catch _ => pure none
            attempt.restore
            let some result := result? | continue
            if result.hasExprMVar || found.any (·.1 == result) || paramTypes.contains result then
              continue
            let some cls := result.getAppFn.constName? | continue
            let outputs := (getOutParamPositions? (← getEnv) cls).getD #[]
            let outArgs := outputs.filterMap (result.getAppArgs[·]?)
            -- A scalar carrier can be a value's coercion, `carrier F`, so the output
            -- determines its variables even when the output itself is not a variable.
            let outputVariables := (outArgs.foldl collectFVars {}).fvarIds.map mkFVar
            let determined (e : Expr) : Bool := explicit.contains e || settled.contains e ||
              explicitTypes.any (·.containsFVar e.fvarId!)
            unless outputVariables.any (!determined ·) do continue
            unless (← Meta.synthInstance? result).isSome do continue
            found := found.push (result, localInstance.fvar)
            settled := settled ++ outputVariables
        found.mapM fun (result, source) => do
          -- After the last parameter it mentions, and after the structure it comes from.
          let after := (xs.zipIdx.filter fun (x, _) =>
            result.containsFVar x.fvarId! || x == source).map (·.2)
          let position := (after.foldl (fun m i => max m (i + 1)) 0)
          return (position, ← try .ok <$> syntaxOf result catch error => pure (.error error))
    catch _ => pure #[]
  saved.restore (restoreInfo := true)
  let mut out := parameters
  -- From the last position back, so that earlier positions stay valid.
  for (position, type) in (added.qsort (·.1 > ·.1)) do
    let name : Ident := mkIdent (← withFreshMacroScope (MonadQuotation.addMacroScope `h))
    let type ← MonadExcept.ofExcept type
    out := out.insertIdx! position { name := name, type := type, isVariable := false, kind := .inst }
  return out

end Arta.Standing
