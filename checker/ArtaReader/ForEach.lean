import ArtaReader.Formulas

/-!
# `For each`: definitions and choices of a function

The prefix `For each B,` before a definition or a choice makes what is defined or chosen a function of the binders `B`, the one binder grammar
(`ArtaReader.Binders`). The function is written applied to the prefix's names, as a textbook writes
`w_k` for the `k`th value:

- `For each k, define w k = e` is the function `w = fun k => e`, known by its defining equation
  `hw : ∀ k, w k = e` and nothing else: `Rule.defineBy`, as `Define w : τ by w k = e` says it,
  its type the function's. The prefix's binders say over what:
  `For each k : Fin m`, and `For each k ∈ S`, `For each k > 0`, `For each k such that p`, after which
  the equation is known for those values, `hw : ∀ k ∈ S, w k = e`.
- `For each k, choose x k such that P := j` proves, by `j`, the statement for each value, `∀ k, ∃
  x, P` (the value written `x` where the text writes `x k`), then chooses the function `x` with `hx :
  ∀ k, P`: `Rule.choose` from `Rule.eachChoice j`, the reserved step from the statement for each
  value to the function's existence (P7). A choice for each value ranges over a type, `For each k`
  or `For each k : τ`.
-/

namespace Arta

open Lean Meta Elab Term Tactic

/-- The prefix of a definition or a choice made for each value of its binders: `For each k,`,
`For each k : Fin m,`, `For each i and j,`, `For each k ∈ S,`. -/
syntax eachPrefix := &"For" &"each" Arta.Binders.binders ","

/-- The groups of a `For each` prefix, and what it says all its names satisfy, `such that p`. -/
def eachBinders (pre : Syntax) : Array Binders.Group × Option Term :=
  (Binders.groupsOf pre[2], Binders.suchThat? pre[2])

/-- Check that a function written applied, `w k`, names the prefix's names, in order: the text
writes the `k`th value of the function it defines or chooses. -/
def checkApplied (f : Ident) (args : Array Syntax) (names : Array Ident) : MetaM Unit := do
  let written := args.map (·.getId)
  unless written == names.map (·.getId) do
    throwErrorAt (mkNullNode args) m!"the function {f.getId} is written applied to the names \
      `For each` binds, in order: `{f.getId} {" ".intercalate (names.toList.map (·.getId.toString))}`"

/-- `fun xs => body` over the prefix's names, each at the type its group gives it (`bindersTelescope`),
any other inferred. -/
def eachFunction (binders : Array (Ident × Option Term)) (body : Term) : TermElabM Term :=
  binders.foldrM (fun (x, τ?) body => match τ? with
    | some τ => `(fun ($x:ident : $τ) => $body)
    | none => `(fun $x:ident => $body)) body

/-- `∀ xs, q₁ → … → p → body` over the prefix's names, each at the type its group gives it, `qᵢ`
what the groups say of them otherwise, `p` what `such that` says (`bindersTelescope`). -/
def eachStatement (binders : Array (Ident × Option Term)) (said : Array Term) (such? : Option Term)
    (body : Term) : TermElabM Term := do
  let body ← match such? with
    | some p => `(∀ _ : $p, $body)
    | none => pure body
  let body ← said.foldrM (fun q body => `(∀ _ : $q, $body)) body
  binders.foldrM (fun (x, τ?) body => match τ? with
    | some τ => `(∀ $x:ident : $τ, $body)
    | none => `(∀ $x:ident, $body)) body

/-- The prefix's names, each with a type: its group's, or, for a name with none, the type what the
prefix says of the names gives it, `x` of `For each x > 0` a natural number, read from `fun xs =>
q₁ ∧ … ∧ p`. -/
def typedBy (binders : Array (Ident × Option Term)) (said : Array Term) (such? : Option Term) :
    TermElabM (Array (Ident × Option Term)) := do
  let conditions := said ++ such?.toArray
  if conditions.isEmpty || binders.all (·.2.isSome) then return binders
  let conjunction ← conditions.pop.foldrM (fun q body => `($q ∧ $body)) conditions.back!
  let fn ← eachFunction binders conjunction
  let e ← Term.withoutErrToSorry do
    let e ← elabTerm fn none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  lambdaTelescope e fun xs _ => do
    let mut out := #[]
    for (x, τ?) in binders, v in xs do
      match τ? with
      | some τ => out := out.push (x, some τ)
      | none =>
        let type ← instantiateMVars (← inferType v)
        if type.hasExprMVar then out := out.push (x, none)
        else out := out.push (x, some (← exprToSyntax type))
    return out

/-- `e`, elaborated here with no expected type and fully determined, for `what`. -/
def elabDetermined (e : Term) (what : MessageData) : TermElabM Expr := do
  let value ← Term.withoutErrToSorry do
    let value ← elabTerm e none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars value
  if value.hasExprMVar then throwErrorAt e m!"{what} is not fully determined:{indentExpr value}"
  return value

/-! ## `For each k, define w k = e` -/

/-- `For each k, define w k = e` (also `For each i and j, define a i j = e`): `w` is the function
`fun k => e`, known by `hw : ∀ k, w k = e` and nothing else (`Rule.defineBy`), as `Define w : τ by w
k = e` says it, its type the function's. The prefix's binders say over what; after `For each k ∈
S`, `For each k > 0` or `such that p`, the equation is known for those values, `hw : ∀ k ∈ S, w k =
e`. The function is written applied to the prefix's names, in order. -/
syntax (name := eachDefine) eachPrefix &"define" ident (ppSpace ident)+ " = " formula :
  arta_sentence

/-- `Define w k = e`: the function `w` by its value at its parameters, as a Definition writes
`Define s k = k + 1.`: what `For each k, define w k = e`
defines, `w = fun k => e` known by `hw : ∀ k, w k = e`, the parameters' types inferred. -/
syntax (name := defineApplied) ident (ppSpace ident)+ " = " formula : arta_definition

/-- Where a definition of a function by its value writes its parts, `For each k, define w k = e`
(`eachDefine`) or, as `Arta.definitionMode` gives it, `Define w k = e` (`defineApplied`): the
prefix, if any, the defining word, the function, its parameters, `=`, and the value. -/
structure AppliedParts where
  prefix? : Option Syntax
  word : Syntax
  function : Syntax
  parameters : Array Syntax
  equals : Syntax
  value : Syntax

/-- The parts of `For each k, define w k = e` or `Define w k = e` (`AppliedParts`). -/
def appliedParts (stx : Syntax) : AppliedParts :=
  if stx.getKind == ``defineApplied then
    { prefix? := none, word := stx[0], function := stx[1], parameters := stx[2].getArgs,
      equals := stx[3], value := stx[4] }
  else
    { prefix? := some stx[0], word := stx[1], function := stx[2], parameters := stx[3].getArgs,
      equals := stx[4], value := stx[5] }

/-- What `For each k, define w k = e` defines, as the source states it: the function `fun k =>
e`, its type, and its defining property `fun w => ∀ k, w k = e`; `Define w k = e` too, its
parameters' types inferred. -/
def eachDefinition (stx : Syntax) : TermElabM (Expr × Expr × Expr) := classically do
  let parts := appliedParts stx
  let (groups, such?) := match parts.prefix? with
    | some pre => eachBinders pre
    | none => (parts.parameters.map fun x => { names := #[⟨x⟩], domain := .none, ref := x }, none)
  let (binders, said) ← bindersTelescope groups
  let w : Ident := ⟨parts.function⟩
  checkApplied w parts.parameters (binders.map (·.1))
  let e : Term := ⟨parts.value⟩
  let binders ← typedBy binders said such?
  let value ← elabDetermined (← eachFunction binders e) m!"the function {w.getId}"
  let type ← instantiateMVars (← inferType value)
  let equation ← `($w $(parts.parameters.map (⟨·⟩))* = $e)
  let property ← eachStatement binders said such? equation
  let spec ← withLocalDeclD w.getId type fun wv => do
    let body ← Term.withoutErrToSorry do
      let body ← elabTerm property (some (mkSort .zero))
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars body
    mkLambdaFVars #[wv] body
  return (value, type, spec)

@[tactic eachDefine, tactic defineApplied] def elabEachDefine : Tactic := fun stx =>
    withMainContext do
  let (value, type, spec) ← eachDefinition stx
  defineByValue ⟨(appliedParts stx).function⟩ type spec value

/-! ## `For each k, choose x k such that P` -/

/-- An argument the chosen function is written applied to, a name, before `such that`. -/
syntax eachArgument := notFollowedBy(&"such" &"that") ident

/-- `For each k, choose x k such that P := j` (also `x k : τ`, `x k ∈ S`): `j` proves the statement
for each value, `∀ k, ∃ x, P`, the value written `x` where the text writes `x k`; then the function
`x` is chosen, with `hx : ∀ k, P` (`Rule.choose` from `Rule.eachChoice j`, P7). The prefix binds one
name, over a type: `For each k` or `For each k : τ`. -/
syntax (name := eachChoose) eachPrefix &"choose" ident (ppSpace eachArgument)+
  ((" : " domainTerm) <|> (" ∈ " domainTerm))? &"such" &"that" formula (citation)?
  (justification)? : arta_sentence

/-- The names a chosen function is written applied to, `k` of `x k`. -/
def eachArguments (stx : Syntax) : Array Syntax :=
  stx[3].getArgs.map fun a => if a.isIdent then a else a[0]

/-- `p` with each application `x k₁ … kₙ` of `args`, as written, the name `x` alone: the value the
statement for each value speaks of. Every other occurrence of `x` is refused: the text writes the
function applied to the prefix's names. -/
def pointwiseText (x : Ident) (args : Array Syntax) (p : Syntax) : MetaM Syntax := do
  let isApplication (stx : Syntax) : Bool :=
    stx.getKind == ``Lean.Parser.Term.app && stx[0].isIdent && stx[0].getId == x.getId &&
      stx[1].getArgs.map (·.getId) == args.map (·.getId) &&
      stx[1].getArgs.all (·.isIdent)
  let replaced ← p.replaceM fun stx => pure (if isApplication stx then some x.raw else none)
  -- What remains of `x` that is not the value: an application to other arguments, or `x` alone.
  let mut applied := 0
  for stx in p.topDown do
    if isApplication stx then applied := applied + 1
  let mut mentions := 0
  for stx in replaced.topDown do
    if stx.isIdent && stx.getId == x.getId then mentions := mentions + 1
  unless mentions == applied do
    throwErrorAt p m!"the function {x.getId} the choice makes is written applied to the names \
      `For each` binds, `{x.getId} {" ".intercalate (args.toList.map (·.getId.toString))}`, and \
      nowhere else"
  return replaced

/-- The one name a choice for each value is a function of, at the type its prefix gives it. -/
def eachChoiceBinder (stx : Syntax) : TermElabM (Ident × Option Term) := do
  let (groups, such?) := eachBinders stx[0]
  let (binders, said) ← bindersTelescope groups
  unless said.isEmpty && such?.isNone && binders.size == 1 do
    throwErrorAt stx[0] "a choice for each value is a function of one name over a type: `For each \
      k` or `For each k : τ`, not of elements of a set or values satisfying a condition"
  checkApplied ⟨stx[2]⟩ (eachArguments stx) (binders.map (·.1))
  return binders[0]!

/-- The statement for each value a choice for each value proves, as the source states it: `∀ k, ∃
x, P`, with the range of the value the text writes, `x k : τ` or `x k ∈ S` (`witnessClaim`). -/
def eachPointwise (stx : Syntax) : TermElabM Expr := classically do
  let (k, τ?) ← eachChoiceBinder stx
  let x : Ident := ⟨stx[2]⟩
  let p ← pointwiseText x (eachArguments stx) stx[7]
  let domain : Binders.Domain ← match stx[4].getOptional? with
    | none => pure .none
    | some d =>
      if d[0].getAtomVal.trimAscii.toString == ":" then pure (.type ⟨d[1]⟩)
      else pure (.pred (← `(binderPred| ∈ $(⟨d[1]⟩))) "∈" ⟨d[1]⟩)
  let exists_ ← witnessClaim #[{ names := #[x], domain, ref := x }] ⟨p⟩
  let statement ← match τ? with
    | some τ => `(∀ $k:ident : $τ, $exists_)
    | none => `(∀ $k:ident, $exists_)
  let e ← Term.withoutErrToSorry do
    let e ← elabTerm statement (some (mkSort .zero))
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  if e.hasExprMVar then
    throwErrorAt stx m!"the statement for each value is not fully determined:{indentExpr e}"
  return e

/-- The source's pointwise statement determines both domains without consulting its proof. -/
def eachChoiceDomains (stx : Syntax) : TermElabM (Expr × Expr) := do
  let .forallE k indexType body info := (← eachPointwise stx).consumeMData
    | throwErrorAt stx "the pointwise choice binds no index"
  let some (valueType, _) := body.app2? ``Exists
    | throwErrorAt stx "the pointwise choice states no existence"
  return (indexType, .forallE k indexType valueType info)

/-- The source property of the chosen function at one index, including a written bound. -/
def eachChoiceAt (stx : Syntax) (fn index : Expr) : TermElabM Expr := do
  let .forallE _ _ body _ := (← eachPointwise stx).consumeMData
    | throwErrorAt stx "the pointwise choice binds no index"
  let some (_, property) := (body.instantiate1 index).app2? ``Exists
    | throwErrorAt stx "the pointwise choice states no existence"
  return property.beta #[mkApp fn index]

/-- The function's existence from a proof of the statement for each value, `∀ k, ∃ y, Q k y`:
`Rule.eachChoice proof`, the function's type, and the property `fun x => ∀ k, Q k (x k)` it is
chosen with. -/
def eachChoiceOf (proof : Expr) : MetaM (Expr × Expr × Expr) := do
  let witness ← mkAppM ``Rule.eachChoice #[proof]
  let some (fnType, property) := (← whnfR (← inferType witness)).app2? ``Exists
    | throwError "the step to the function proves no existential"
  return (witness, ← instantiateMVars fnType, ← Core.betaReduce (← instantiateMVars property))

@[tactic eachChoose] def elabEachChoose : Tactic := fun stx => classically <| withMainContext do
  let pointwise ← eachPointwise stx
  let proof ← discharge stx pointwise ((← usingCited stx[8])) (justificationTerm stx[9])
    ((← lineIndent stx) + 2)
  let (witness, fnType, property) ← eachChoiceOf proof
  let goal ← getMainGoal
  let target ← goal.getType
  let body ← mkFreshExprSyntheticOpaqueMVar
    (.forallE `x fnType (.forallE `h (mkApp property (.bvar 0)).headBeta target .default) .default)
  goal.assign (mkAppN (mkConst ``Rule.choose [← getLevel fnType])
    #[fnType, property, target, witness, body])
  let x : Ident := ⟨stx[2]⟩
  let (_, next) ← body.mvarId!.introN 2 [x.getId, (← Hygiene.generatedIdent x).getId]
  replaceMainGoal [next]

end Arta
