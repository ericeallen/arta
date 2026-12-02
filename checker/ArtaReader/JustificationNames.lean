import ArtaReader.Assertions

/-!
# The names a justification sees

Under `arta.hygiene` (`ArtaReader/Hygiene.lean`), each justification is elaborated in a copy of
its sentence's context in which the record's facts have the names a justification uses for them:
`this` is the fact the latest sentence left (`lastFact`, the fact `This contradicts` reads),
whatever else it is called, and every older local called `this` is unreachable by that name;
`ih`, in a case of a structural induction with one hypothesis of its own, is that hypothesis.
A name ArtaReader generated for a hypothesis the text never names, `hj` from `Let j < ℓ`, is bound
under a name no source can write, so a justification that writes `hj` is told to state the fact
instead, `‹j < ℓ›`. Lean's own `have :` inside a `by` block still shadows `this` there.

The copy is made only for a justification that writes one of these names, so that one which
writes none is elaborated in its sentence's context as it is. A justification that uses the
hypothesis of an induction an inner one hides is refused unless its sentence names that
hypothesis (`hiddenUse?`), read from the proof term, so that neither automation nor `‹…›`
reaches it unseen.
-/

namespace Arta.Hygiene

open Lean Meta Elab

/-- `set_option trace.arta.hygiene true` reports each justification whose `this` the record
reads as another fact than Lean's latest local called `this`, and each generated name one writes:
what a file's respelling under `arta.hygiene` meets. -/
initialize registerTraceClass `arta.hygiene

/-- The identifiers written in `stx`, by name, and by their first component, as `hm` of
`hm.trans`, which Lean reads as a local's projection. -/
def writtenNames (stx : Syntax) : Std.HashSet Name := Id.run do
  let mut names := {}
  for x in stx.topDown do
    if x.isIdent then names := (names.insert x.getId).insert x.getId.getRoot
  return names

/-- The first identifier written in `stx` named `n`, or `n` followed by a projection, where its
refusal is reported. -/
def identNamed? (stx : Syntax) (n : Name) : Option Syntax := Id.run do
  for x in stx.topDown do
    if x.isIdent && (x.getId == n || x.getId.getRoot == n) then return some x
  return none

/-- The latest hypothesis ArtaReader generated under the base name `base`, as `hj` (`generatedName`). -/
def generatedDecl? (base : Name) : MetaM (Option LocalDecl) :=
  return (← getLCtx).decls.toArray.reverse.findSome? fun d? => d?.bind fun d =>
    if isGenerated d.userName && d.userName.eraseMacroScopes == base then some d else none

/-- Why a text may not cite or write `base`, ArtaReader's generated name for the fact `type`. -/
def generatedMessage (base : Name) (type : Expr) : MessageData :=
  m!"`{base}` is ArtaReader's name for `{type}`, which the text never gives; state it, ‹{type}›"

/-- A local the justification's context adds, standing for the fact `fact`: `this` for the
latest fact where that has a name of its own, `ih` for a case's one hypothesis, or a name ArtaReader
generated, whose use is refused (`refusal?`). -/
structure Stand where
  standIn : FVarId
  fact : FVarId
  name : Name
  refusal? : Option MessageData := none

/-- The fact `this` names in a justification, and `By this` cites: the fact the latest sentence
left, whatever else it is called, as `This contradicts` reads it (`lastFact`), but for the reason
of the sentence being elaborated, `Because p, …`, bound as `reason.1` (`Words.reasonBinderName`),
which is no sentence's fact. -/
def thisFact? : MetaM (Option LocalDecl) := do
  let definitions ← definitionEquations.get
  let mut found := none
  for decl in ← getLCtx do
    if decl.isImplementationDetail || definitions.contains decl.fvarId then continue
    if decl.userName == .num `reason 1 then continue
    if ← isProp decl.type then found := some decl
  return found

/-- The context the justification `stx` is elaborated in, and the locals it adds; `none` if it is
its sentence's own, as for a justification that writes none of the implicit names. -/
def justificationContext (stx : Syntax) : MetaM (Option (LocalContext × Array Stand)) := do
  let lctx ← getLCtx
  let written := writtenNames stx
  let mut copy := lctx
  let mut changed := false
  let mut stands : Array Stand := #[]
  -- `this`: the latest fact, whatever else it is called. Every other local called `this` is
  -- unreachable by that name.
  if written.contains `this then
    let fact? ← thisFact?
    for d in lctx do
      if d.userName == `this && fact?.all (·.fvarId != d.fvarId) then
        copy := copy.setUserName d.fvarId (← mkFreshUserName `this)
        changed := true
    if let some fact := fact? then
      let lean? := lctx.findFromUserName? `this
      if lean?.all (·.fvarId != fact.fvarId) then
        trace[arta.hygiene] m!"`this` is{indentExpr fact.type}\nwhere Lean's `this` is \
          {match lean? with | some d => m!"{indentExpr d.type}" | none => m!"none"}"
      if fact.userName != `this then
        changed := true
        if fact.userName.hasMacroScopes then copy := copy.setUserName fact.fvarId `this
        else
          let id ← mkFreshFVarId
          copy := copy.mkLocalDecl id `this (← instantiateMVars fact.type)
          stands := stands.push { standIn := id, fact := fact.fvarId, name := `this }
  -- `ih`: in a case of a structural induction, the case's one hypothesis.
  if written.contains `ih then
    if let some inner ← innermost? then
      if let (false, #[h]) := (inner.strong, inner.hypotheses) then
        if let some d := lctx.find? h then
          if d.userName != `ih then
            let id ← mkFreshFVarId
            copy := copy.mkLocalDecl id `ih d.type
            stands := stands.push { standIn := id, fact := h, name := `ih }
            changed := true
  -- A name ArtaReader generated, written where nothing else has it: it stands for its fact, so that
  -- its use is found and refused, and seen by no automation (an implementation detail).
  for n in written do
    unless n.isAtomic && !n.hasMacroScopes do continue
    if (lctx.findFromUserName? n).isSome then continue
    let some g ← generatedDecl? n | continue
    if !(← resolveGlobalName n).isEmpty then continue
    let id ← mkFreshFVarId
    copy := copy.mkLocalDecl id n g.type (kind := .implDetail)
    let refusal := generatedMessage n (← instantiateMVars g.type)
    trace[arta.hygiene] m!"generated name `{n}` written"
    stands := stands.push { standIn := id, fact := g.fvarId, name := n, refusal? := some refusal }
    changed := true
  return if changed then some (copy, stands) else none

/-- `elaborate`, the elaboration of the justification `stx`, in the context a justification sees
(`justificationContext`): its proof, each local that context added replaced by the fact it stands
for, and the refusals of the names the justification may not use, each where it is written. -/
def inJustificationContext (stx : Syntax) (elaborate : Tactic.TacticM Expr) :
    Tactic.TacticM (Expr × Array (Syntax × MessageData)) := do
  unless ← enabled do return (← elaborate, #[])
  let some (copy, stands) ← justificationContext stx | return (← elaborate, #[])
  let refused := stands.filterMap fun s =>
    s.refusal?.map fun why => (s.standIn, (identNamed? stx s.name).getD stx, why)
  -- A justification that fails where it writes a name it may not use is told so: the name, an
  -- implementation detail, can make it fail before its use is seen, as `simp at hn; omega` does.
  let errors := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  -- Caught without undoing what the failed attempt reported, unless a refusal replaces its error:
  -- a `catch` in `TacticM` restores the message log, and the error rethrown can be one Lean does
  -- not report, since it names the `sorry` an earlier error left, as "type mismatch" names the
  -- argument Lean's application elaborator replaced. Undone, the earlier error went with it, and
  -- the goal was admitted with no error at all (Axler 7.61).
  let saved ← Tactic.saveState
  let proof ← tryCatchRuntimeEx (withLCtx copy (← getLocalInstances) elaborate) fun e => do
    if e.isRuntime then throw e
    if let some (_, ref, why) := refused[0]? then
      saved.restore
      throwErrorAt ref why
    throw e
  let proof ← instantiateMVars proof
  let failed := ((← Core.getMessageLog).toList.filter (·.severity == .error)).length > errors
  let refusals := refused.filterMap fun (standIn, ref, why) =>
    if failed || proof.containsFVar standIn then some (ref, why) else none
  let proof := proof.replaceFVars (stands.map (mkFVar ·.standIn)) (stands.map (mkFVar ·.fact))
  return (proof, refusals)

/-- The locals that `cited`, a sentence's citations, name: those a justification may use though an
inner induction hides them. -/
def citedLocals (cited : Array Syntax) : MetaM (Array FVarId) := do
  let lctx ← getLCtx
  return cited.filterMap fun c => if c.isIdent then (lctx.findFromUserName? c.getId).map (·.fvarId)
    else none

/-- Why the justification whose proof is `proof` may not stand, if it uses the hypothesis of an
induction an inner one hides that the sentence's citations `cited` do not name (`hiddenUse?`). -/
def hiddenUseIn? (proof : Expr) (cited : Array Syntax) : MetaM (Option MessageData) := do
  unless ← enabled do return none
  if (← hiddenHypotheses).isEmpty then return none
  let view ← dependencyView (← withoutUnusedBindings (← instantiateMVars proof))
  hiddenUse? view.containsFVar (← citedLocals cited)

/-- What a sentence's visible citation `reason` cites under hygiene, where it is one of the
implicit names: `this`, the latest fact (`thisFact?`), as `This contradicts` reads it. A sentence
never cites `ih` or `ihg`, which are names inside justifications, nor a name ArtaReader generated,
which the text never gives. `none` for any other reason. -/
def visibleReason? (reason : Syntax) : MetaM (Option Syntax) := do
  unless ← enabled do return none
  unless reason.isIdent do return none
  let n := reason.getId
  if n == `this then
    let some fact ← thisFact? | throwErrorAt reason "`By this`, but no fact precedes it"
    if ((← getLCtx).findFromUserName? fact.userName).map (·.fvarId) == some fact.fvarId then
      return some (mkIdentFrom reason fact.userName)
    throwErrorAt reason m!"`this` is the latest fact,{indentExpr fact.type}\nwhose name a later \
      local has taken; name it where it is stated, `, and call this h`, and cite `h`"
  if (← getLCtx).findFromUserName? n |>.isNone then
    if let some g ← generatedDecl? n then
      throwErrorAt reason (generatedMessage n (← instantiateMVars g.type))
  if let .str .anonymous s := n then
    if s == "ih" then
      throwErrorAt reason "`ih` is the name ArtaReader gives the induction hypothesis inside \
        justifications; a sentence cites it as \"the induction hypothesis\""
    let field := Name.mkSimple (String.ofList (s.toList.drop 2))
    if s.startsWith "ih" && s.length > 2 && ((← getLCtx).findFromUserName? field).isSome then
      throwErrorAt reason m!"`{s}` is the name ArtaReader gives the induction hypothesis for {field} \
        inside justifications; a sentence cites it as \"the induction hypothesis for {field}\""
  return none

end Arta.Hygiene
