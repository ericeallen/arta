import ArtaReader.Opaque
import ArtaReader.IdentificationProof
import ArtaReader.SkippedKernel

/-!
# No proofs in formulas

A formula of the text states mathematics; it never refers to a hypothesis or a proof.
So a formula may not contain `‹p›`, a `by` block, a binder that names
a hypothesis (`∀ (h : p), …`), or an identifier that names a hypothesis or a proved result, as
`Nat.find h` would. ArtaReader labels stay: a supposition is named by `, and call this h` and cited by
`By h, …`, outside every formula.

A proof argument a function needs is filled from what the text states instead: a definition's
proof parameter is an `autoParam` filled by `by assumption`, and a library function whose proof
parameters are explicit gets a wrapper whose proof parameters are such `autoParam`s
(`@[fills_proofs]`), filled by `assumption`, reflexivity, or an explicitly adopted identification
(`arta_fill_proof`). A
fact the text has not stated is not found, and the formula is refused. A fact the text derives is
stated by a noted fact in a statement's preamble (`Preamble.notedSentence`), with its
justification, and is then found as a supposition is.

The refusal is `arta.formula.proofs` (on by default). It applies to statements, in the heading's
elaborator, and to the claims the validator reads (`Validate.stated`). The `Corpus` library sets it
off until its rewrite.
-/

namespace Arta.ProofArguments

open Lean Meta Elab Term

register_option arta.formula.proofs : Bool := {
  defValue := true
  descr := "refuse a formula of a statement or a claim that refers to a hypothesis or a proof \
    (`‹p›`, `by`, a hypothesis binder, a hypothesis or a proved result named in it)"
}

/-- Whether formulas are checked here. -/
def enabled {m : Type → Type} [Monad m] [MonadOptions m] [MonadRef m] [MonadLiftT BaseIO m] :
    m Bool := do
  checkOption arta.formula.proofs (← getOptions) (← getRef)

/-- The message of each refusal: what the formula contains and what to write instead. -/
def advice : MessageData :=
  m!"a formula states mathematics and never refers to a hypothesis or a proof: state the fact \
    the formula needs (`Suppose p`, or `such that p`), and let a proof argument be filled from \
    it (an `autoParam`, or a `@[fills_proofs]` wrapper); name a hypothesis with `, and call this h` \
    and cite it with `By h, …`"

/-- The source range of `stx`, if it has one. -/
def range? (stx : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) := do
  return (← stx.getPos? (canonicalOnly := true), ← stx.getTailPos? (canonicalOnly := true))

/-- A proof written as syntax in `stx`: `‹p›` or `by …`, outside justifications. -/
partial def writtenProof? (stx : Syntax) : Option (Syntax × MessageData) :=
  if stx.isOfKind `Arta.justification then none
  else if stx.isOfKind ``Lean.Parser.Term.byTactic then
    some (stx, m!"this formula contains a `by` block, a proof")
  else if stx.getNumArgs > 0 && stx[0].isAtom && stx[0].getAtomVal == "‹" then
    some (stx, m!"this formula contains `‹…›`, a proof of a stated fact")
  else stx.getArgs.findSome? writtenProof?

/-- The reasons of the noted facts in `stx`, `By X and h,` (`Preamble.notedSentence`, which this
module precedes, so its kind is named here). -/
partial def citationsOfNotedFacts (stx : Syntax) : Array Syntax :=
  if stx.isOfKind `Arta.Preamble.notedBy then #[stx]
  else stx.getArgs.flatMap citationsOfNotedFacts

/-- The term information `trees` record, everywhere in them. -/
partial def termInfos : InfoTree → Array TermInfo
  | .context _ t => termInfos t
  | .node info children =>
    let here := match info with
      | .ofTermInfo ti => #[ti]
      | _ => #[]
    here ++ children.toArray.flatMap termInfos
  | .hole _ => #[]

/-- What an identifier written in a formula refers to, if it is a proof: a hypothesis bound in the
formula, a hypothesis of the context, or a result. Read from the term information of its
elaboration, `ti`, in the local context it records. -/
def proofReference? (ti : TermInfo) : MetaM (Option MessageData) :=
  withLCtx ti.lctx {} do
    match ti.expr.consumeMData with
    | .fvar x =>
      let some decl := ti.lctx.find? x | return none
      unless ← isProp decl.type do return none
      let stated ← ppExpr (← instantiateMVars decl.type)
      if ti.isBinder then
        return some m!"this formula binds a hypothesis, `{decl.userName} : {stated}`; write \
          the condition with `such that` instead"
      return some m!"this formula refers to the hypothesis `{decl.userName} : {stated}`"
    | .const c _ =>
      let some info := (← getEnv).find? c | return none
      unless ← isProp info.type do return none
      return some m!"this formula refers to `{.ofConstName c}`, a proved result"
    | _ => return none

/-- The refusals of the formula `stx`, given the information trees of its elaboration: a proof
written as syntax (`writtenProof?`), then the identifiers written in it, outside its
justifications, that refer to a proof (`proofReference?`). Only the first of each formula is
reported. -/
def refusalIn (stx : Syntax) (trees : PersistentArray InfoTree) :
    MetaM (Option (Syntax × MessageData)) := do
  if let some found := writtenProof? stx then return some found
  let some (start, stop) := range? stx | return none
  -- What a noted fact cites, `By X and h,` (`Preamble.notedSentence`), is a citation, as in a
  -- proof's sentence, not a formula.
  let skipped := (outermostJustifications stx ++ citationsOfNotedFacts stx).filterMap range?
  let inside (p : String.Pos.Raw) : Bool :=
    start ≤ p && p < stop && !skipped.any fun (a, b) => a ≤ p && p < b
  for tree in trees do
    for ti in termInfos tree do
      unless ti.stx.isIdent do continue
      let some p := ti.stx.getPos? (canonicalOnly := true) | continue
      unless inside p do continue
      if let some why ← proofReference? ti then return some (ti.stx, why)
  return none

/-- Run `x`, which elaborates the formula `stx`, recording fresh information trees, then restore
the information state; return what `x` returns, and the formula's refusal if any
(`refusalIn`). -/
def withRefusal {α : Type} (stx : Syntax) (x : TermElabM α) :
    TermElabM (α × Option (Syntax × MessageData)) := do
  let saved ← getInfoState
  modifyInfoState fun _ => { enabled := true }
  try
    let a ← x
    let trees := (← getInfoState).trees
    return (a, ← refusalIn stx trees)
  finally
    modifyInfoState fun _ => saved

/-- Report the refusal `found`, with its advice. -/
def report (found : Syntax × MessageData) : TermElabM Unit :=
  logErrorAt found.1 m!"{found.2}\n\n{advice}"

/-! ## Filling proof arguments -/

/-- The fill tactic of a proof argument: a fact the text states, by `assumption`, or else
reflexivity, `a = a` with both sides determined, by `rfl` with only reducible definitions
unfolded, so that both sides are the formula's own visible terms and no step is hidden: `Tw.castShape rfl t` is written `Tw.castShape t`.
Finally an adopted identification may normalize the two sides with exactly its declared
equations. Where all fail, `assumption`'s failure is reported, the fact not stated. -/
syntax (name := fillProof) &"arta_fill_proof" : tactic

open Tactic in
@[tactic fillProof] def evalFillProof : Tactic := fun _ => do
  try evalTactic (← `(tactic| assumption))
  catch e =>
    let goal ← getMainGoal
    -- Reflexivity between the formula's own terms: where a side is still unknown, `rfl` would
    -- choose it, a choice the text does not make.
    if (← instantiateMVars (← goal.getType)).hasExprMVar then throw e
    let closed ← try withReducible goal.applyRfl; pure true catch _ => pure false
    unless closed do
      try Identification.close goal
      catch _ => throw e
    replaceMainGoal []

/-- The wrapper `@[fills_proofs]` makes of `f`: in the current namespace, under `f`'s name. -/
def wrapperName (namespace_ f : Name) : Name :=
  namespace_ ++ f

/-- Declare the wrapper of `f` under `name`: the same function, each explicit parameter whose
type is a proposition an `autoParam` filled by the fill tactic (`arta_fill_proof`), so that a
formula writes `f` without its proof arguments and each is found among the facts the text states,
or is reflexivity. Reducible, so that
what holds of `f` holds of it by unfolding. -/
def declareWrapper (f name : Name) : TermElabM Unit := do
  refuseSkippedKernel
  let info ← getConstInfo f
  let levels := info.levelParams.map Level.param
  let filled ← forallTelescope info.type fun xs _ => xs.mapM fun x => do
    let decl ← x.fvarId!.getDecl
    return decl.binderInfo.isExplicit && (← isProp decl.type)
  unless filled.any id do
    throwError "`{.ofConstName f}` has no explicit parameter that is a proof, so it needs no wrapper"
  -- Another argument can determine this proof before its pending default runs.
  -- Fill every remaining goal; a completed default needs no further tactic.
  let tactic ← declareTacticSyntax (← `(tactic| all_goals arta_fill_proof)) (some (name ++ `_auto))
  let rec rewrite (i : Nat) : Expr → Expr
    | .forallE n t b bi =>
      let t := if filled[i]?.getD false then mkApp2 (mkConst ``autoParam [Level.zero]) t (mkConst tactic)
        else t
      .forallE n t (rewrite (i + 1) b) bi
    | e => e
  let type := rewrite 0 info.type
  let value ← forallTelescope info.type fun xs _ =>
    mkLambdaFVars xs (mkAppN (mkConst f levels) xs)
  let decl := Declaration.defnDecl
    (mkDefinitionValEx name info.levelParams type value .abbrev .safe [name])
  addDecl decl
  setReducibleAttribute name
  -- Executable where `f` is; a wrapper of a noncomputable function is noncomputable too.
  try compileDecl decl
  catch _ => modifyEnv (addNoncomputable · name)

/-- `@[fills_proofs]` on a library function, or `attribute [fills_proofs] f` in a library's
namespace: declare `f`'s wrapper in that namespace, under `f`'s name, its proof parameters filled
from the facts in scope (`declareWrapper`). With the namespace open, the text writes `f`, and of
the two readings only the wrapper's elaborates without a proof argument. -/
initialize registerBuiltinAttribute {
  name := `fills_proofs
  descr := "declare a wrapper whose proof parameters are filled from the facts in scope"
  applicationTime := .afterTypeChecking
  add := fun decl _ _ => do
    let namespace_ ← getCurrNamespace
    if namespace_.isAnonymous then
      throwError "give the wrapper a namespace: write `attribute [fills_proofs] f` inside the \
        library's namespace"
    let name := wrapperName namespace_ decl
    (declareWrapper decl name).run'.run'
}

end Arta.ProofArguments
