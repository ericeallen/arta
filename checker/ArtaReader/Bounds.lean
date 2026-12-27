import ArtaReader.Hygiene

/-!
# A bound is read before its variable is bound

In `Let x ∈ S`, `for every x ≤ t`, `∃ x ∈ S, p` and `Choose x > t such that p`, the bound says what
`x` ranges over, so it is read where the names before `x` have their meanings and `x` has none yet
(the Definition, 6.8). A binder inside the bound may use the letter again: `∀ r ∈ {r : ℝ | 0 < r},
p` says what it seems to.

One function reads a bound, `readBefore`: while it elaborates, `x` and the names bound after it are
out of reach. Every binder predicate comes to it by one macro (`readPredicateBefore`), in a formula,
a heading and a proof alike, and a noun phrase by `beforeVariable`. What a sentence says of the new
variable, `such that p`, is no bound, and is read after it.
-/

namespace Arta.Bounds

open Lean Meta Elab Term

/-- The name by which the reader calls `n` while the text may not: no source can write it, and it
is shown `n✝`. -/
def outOfReach (n : Name) : Name :=
  if n.hasMacroScopes then n else
  { name := n, imported := .anonymous, ctx := Hygiene.generatedModule, scopes := [0]
    : MacroScopesView }.review

/-- The identifier `x` under its name out of the text's reach (`outOfReach`), at `x`'s own place in
the text. -/
def hiddenIdent (x : Ident) : Ident :=
  match x.raw with
  | .ident info written name _ => ⟨.ident info written (outOfReach name) []⟩
  | other => ⟨other⟩

/-- `P`, a bound of the variable `x`, which `P` calls by its name out of the text's reach: internal
syntax, never read from text. -/
syntax (name := boundTerm) "arta_bound% " ident term : term

/-- What a bound says of the variable `x`, `P x`, read before `x` is bound (`readBefore`). -/
def beforeVariable (x : Ident) (P : Ident → Term) : Term :=
  ⟨mkNode ``boundTerm #[mkAtom "arta_bound%", x, P (hiddenIdent x)]⟩

/-- `stx` with each bound in it as the text writes it, `x ∈ S` for `arta_bound% x (x✝ ∈ S)`. -/
def asWritten (stx : Syntax) : Syntax := Id.run <| stx.replaceM fun bound => do
  unless bound.isOfKind ``boundTerm do return none
  let hidden := outOfReach bound[1].getId
  return some (← bound[2].replaceM fun x => return if x.isIdent && x.getId == hidden then some bound[1] else none)

/-- `lctx` with `x` and every name bound after it out of the text's reach, and those names. -/
def withoutFrom (lctx : LocalContext) (x : LocalDecl) : LocalContext × NameSet :=
  lctx.foldl (start := x.index) (init := (lctx, {})) fun (hidden, names) d =>
    if d.userName.hasMacroScopes then (hidden, names)
    else (hidden.setUserName d.fvarId (outOfReach d.userName), names.insert d.userName)

/-- Run `k` where the text cannot reach what has one of `names` so far: a range that lists them binds
each anew. -/
def withoutNames {α : Type} (names : Array Name) (k : TermElabM α) : TermElabM α := do
  let hidden := (← getLCtx).foldl (init := ← getLCtx) fun hidden d =>
    if names.contains d.userName then hidden.setUserName d.fvarId (outOfReach d.userName) else hidden
  withLCtx' hidden k

/-- The errors logged at the places of `reasons`, each said as its reason says it. -/
def rewordLogged (reasons : Array (Lean.Position × MessageData)) : CoreM Unit := do
  if reasons.isEmpty then return
  let log ← Core.getMessageLog
  Core.setMessageLog { log with unreported := log.unreported.map fun message =>
    match message.severity, reasons.find? (·.1 == message.pos) with
    | .error, some (_, reason) => { message with data := reason }
    | _, _ => message }

/-- Whether `error` says that a name has no meaning. -/
def saysUnknown (error : MessageData) : Bool :=
  error.hasTag (· == unknownIdentifierMessageTag)

/-- That `x`, which the same sentence binds, has no meaning where it stands, and what `follows` from it. -/
def unbound (x : Name) (follows : String) : MessageData :=
  .tagged unknownIdentifierMessageTag m!"{x} has no meaning here yet{follows}"

/-- Run `k`, which reads the bound `P`. Where `P` uses one of `names`, which it may not, and nothing
before the bound has that name, Lean finds it unknown although it stands in the same sentence: the
error, thrown or logged, says why. -/
def explainingUnbound (P : Syntax) (names : NameSet) (k : TermElabM Expr) : TermElabM Expr := do
  let used := Id.run do
    let mut used : Array Syntax := #[]
    for stx in P.topDown do
      if stx.isIdent && names.contains stx.getId.getRoot then used := used.push stx
    return used
  if used.isEmpty then return ← k
  let reason (x : Syntax) : MessageData :=
    unbound x.getId.getRoot ": a bound is read before its variable is bound"
  let logged := (← Core.getMessageLog).unreported.size
  let e ← try k catch
    | .error ref message =>
      if used.contains ref && saysUnknown message then throwErrorAt ref (reason ref)
      throw (.error ref message)
    | other => throw other
  let fileMap ← getFileMap
  let log ← Core.getMessageLog
  let unknown := (log.unreported.toArray.extract logged log.unreported.size).filter (saysUnknown ·.data)
  rewordLogged <| used.filterMap fun x => do
    let place := fileMap.toPosition (← x.getPos?)
    if unknown.any (·.pos == place) then some (place, reason x) else none
  return e

/-- Read a bound of the variable `x`, `arta_bound% x P`, before `x` is bound: `x` and the names bound
after it are out of the reach of the text of `P`, which gives them the meaning they had before, or
none. -/
@[term_elab boundTerm] def readBefore : TermElab := fun stx expected? => do
  let x := stx[1]
  let some declared := (← getLCtx).findFromUserName? x.getId
    | throwUnknownIdentifierAt x m!"Unknown identifier `{x.getId}`"
  let (before, names) := withoutFrom (← getLCtx) declared
  withLCtx' before <| withAutoBoundImplicitForbiddenPred names.contains <|
    -- A bound that has to wait for the type of `x`, as `A ⊆ B` may, is read here again.
    explainingUnbound stx[2] names <| elabTerm stx[2] expected? (catchExPostpone := false)

/-- `satisfies_binder_pred% x R S`, what Lean and Mathlib make of `∀ x ∈ S`, `∃ x > t`, `∃! x ∈ S`,
`⋃ x ∈ S` and `{x ∈ S | p}`, with the bound read before `x` is bound (`readBefore`). Of a variable
already in scope, the reader writes it in brackets, `satisfies_binder_pred% (x) R S`, and a macro's
own variable is no name of the text: both are read as Lean reads them. Lean tries the latest macro
first, so this one is registered again after Mathlib's `binder_predicate`s (`ArtaReader.ReservedNames`)
and after a chunk's (`ArtaReader.NameControls` checks it). -/
@[macro Lean.«termSatisfies_binder_pred%__»] def readPredicateBefore : Macro := fun stx => do
  let `(satisfies_binder_pred% $x:ident $pred) := stx | Macro.throwUnsupported
  if x.getId.hasMacroScopes then Macro.throwUnsupported
  let term ← `(satisfies_binder_pred% ($(hiddenIdent x)) $pred)
  return beforeVariable x fun _ => term

end Arta.Bounds
