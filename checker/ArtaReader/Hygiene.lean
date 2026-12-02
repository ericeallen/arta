import Lean
import ArtaReader.ProofLocal

/-!
# Implicit names, hygienic and visible only to justifications

A justification may use three names the text never writes: `this`, the fact the latest sentence
left; `ih`, the hypothesis of the innermost induction in scope; and `ihg`, the hypothesis for the
field `g` of the innermost induction that has such a field.
Under `arta.hygiene` (`"error"`, the default):

- **One record.** Every reader takes these referents from one record, as local variables: the
  justification's context (`ArtaReader/JustificationNames.lean`), `By this`, `This contradicts`
  (`lastFact`), `the induction hypothesis [for g]`, `the desired result holds for t`, the
  induction clause, the `.induction` assertion and the validator. The inductions in scope are
  `frames`: each strong induction by its hypothesis, recorded where the induction begins
  (`recordStrong`), and each case of a structural induction the text is in, entered by `Case` or
  `In each case` (`withCaseFrame`), with the case's own hypotheses, possibly none. The innermost
  owns "the induction hypothesis": a case with none of its own has none to cite, and a
  justification that uses an outer induction's hypothesis is refused unless the sentence names it
  (`hiddenUse?`).
- **Generated names are hygienic.** A hypothesis ArtaReader generates, `hj` from `Let j < ℓ` or `hw`
  from `Choose w …`, is bound under a name no source can write (`generatedName`), shown `hj✝`.
- **Reserved names.** The text may not choose `this`, `ih`, or `ih` followed by the name of a
  variable in scope (`checkChosenName`).

With `set_option arta.hygiene "off"` every reader resolves these names as Lean does, as before.
-/

namespace Arta.Hygiene

open Lean Meta Elab

register_option arta.hygiene : String := {
  defValue := "error"
  descr := "implicit names: `this`, `ih` and `ih<field>` read from one record and seen only by \
    justifications, generated hypothesis names refused in justifications, `this`, `ih` and \
    `ih<x>` reserved, and an outer induction's hypothesis refused unless named visibly: error \
    (the default), or off during migration"
}

/-- Whether hygiene is on. The mode is checked when used, so an unknown value cannot disable it. -/
def enabled {m : Type → Type} [Monad m] [MonadOptions m] [MonadError m] : m Bool := do
  match arta.hygiene.get (← getOptions) with
  | "error" => return true
  | "off" => return false
  | mode => throwError "unknown arta.hygiene value `{mode}`; use error or off"

/-! ## Generated names -/

/-- The context that ArtaReader's generated names carry in their macro scopes: no source writes a
name with it. -/
def generatedModule : Name := `_arta_generated

/-- Whether `n` is a name ArtaReader generated for a hypothesis the text never names. -/
def isGenerated (n : Name) : Bool :=
  n.hasMacroScopes && (extractMacroScopes n).ctx == generatedModule

/-- What remains to be chosen after each witness of `Choose x, y, z such that p` but the last,
`rest.1`, as a sentence's own reason is `reason.1` (`Words.reasonBinderName`): a name no source
can write, so that a witness the text calls `rest` is never captured by it, in the elaborator,
the validator or the core (`ArtaSemantics.chooseRest`). -/
def choiceRemainderName : Name := .num `rest 1

/-- The name ArtaReader binds an intermediate of its own under, `base`: always a name no source can
write, shown `base✝`, whatever `arta.hygiene` says, so that no name the text gives is
captured by it. -/
def internalName (base : Name) : CoreM Name := do
  let fresh := extractMacroScopes (← mkFreshUserName base)
  return { fresh with name := base, imported := .anonymous, ctx := generatedModule }.review

/-- The name ArtaReader binds a hypothesis it generates under, `base` as `hx` for `x`: under
hygiene, a name no source can write, shown `hx✝`, which a justification is told not to use
(`ArtaReader/JustificationNames.lean`); otherwise `base`, as before. -/
def generatedName (base : Name) : CoreM Name := do
  unless ← enabled do return base
  internalName base

/-- The identifier for the hypothesis ArtaReader generates for the variable `x`, `hx` (`generatedName`). -/
def generatedIdent (x : Ident) : CoreM Ident :=
  return mkIdent (← generatedName (x.getId.eraseMacroScopes.appendBefore "h"))

/-- The latest hypothesis ArtaReader generated under the base name `base`, as `hS` for `S`, or the
latest named `base` itself, as the validator, which binds the text's names, has it. -/
def findGenerated? (base : Name) : MetaM (Option LocalDecl) := do
  let lctx ← getLCtx
  let generated := lctx.decls.toArray.reverse.findSome? fun d? => d?.bind fun d =>
    if isGenerated d.userName && d.userName.eraseMacroScopes == base then some d else none
  return generated <|> lctx.findFromUserName? base

/-! ## Reserved names -/

/-- Whether a citation reads the name `s` as a name: whether the grammar's own reader of a
cited item, the category `arta_cited`, reads `s` alone as a cited term. It does
not read a lead or a reason word, as `clearly` or `Thus`, which is never a cited name
(`Arta.citedTermFn`), nor `and`, which joins a list's items, and it reads `definition`,
`assumption`, `hypothesis` and `extensionality` as the words they are (`Arta.citedWord`). The
grammar's tables decide it, so the names refused cannot drift from what a citation reads. -/
def citedAsName (env : Environment) (s : String) : Bool :=
  let written := (Name.mkSimple s).toString
  -- Without the category, outside a ArtaReader file, nothing is read as a word.
  if !(Parser.isParserCategory env `arta_cited) then true else
  -- A cited term, whether the name or a notation it stands for here, as a standing definition's
  -- `T`, which is refused where it is chosen for what it is (`ArtaReader.Standing`).
  match Parser.runParserCategory env `arta_cited written with
  | .ok stx => stx.getKind == `Arta.citedTerm
  | .error _ => false

/-- Why the text may not choose the name `n`: `this`, `ih`, and `ih` followed by the name of a
variable in scope are the names ArtaReader gives the implicit facts inside justifications; and a
word of the language that a citation reads as a word could not be cited by the name.
-/
def reservedMessage? (n : Name) (asWord := true) : MetaM (Option MessageData) := do
  let .str .anonymous s := n.eraseMacroScopes.getRoot | return none
  if s == "this" then
    return some m!"`this` is the name ArtaReader gives the latest fact inside justifications; choose \
      another"
  if s == "ih" then
    return some m!"`ih` is the name ArtaReader gives the induction hypothesis inside justifications; \
      choose another"
  if s.startsWith "ih" && s.length > 2 then
    let field := Name.mkSimple (String.ofList (s.toList.drop 2))
    if ((← getLCtx).findFromUserName? field).isSome then
      return some m!"`{s}` is the name ArtaReader gives the induction hypothesis for {field} inside \
        justifications; choose another"
  if asWord && !citedAsName (← getEnv) s then
    return some m!"`{s}` is a word of the language, which a citation reads as that word, not as \
      a name, so no sentence could cite it by this name; choose another"
  return none

/-- Refuse, at `ref`, the name `n` the text chooses, if it is reserved (`reservedMessage?`);
with `asWord := false`, an identifier that may not be a name the text chooses, as a constructor
in a case's pattern, only if it is `this` or `ih…`. -/
def checkChosenName (ref : Syntax) (n : Name) (asWord := true) : MetaM Unit := do
  unless ← enabled do return
  if let some message ← reservedMessage? n asWord then throwErrorAt ref message

/-! ## The record of the inductions in scope -/

/-- Where an induction began, for messages: what it is on, as the text writes it, and the line. -/
structure Site where
  on : String := ""
  line : Nat := 0
  deriving Inhabited, BEq

/-- How messages name the induction at `site`: `the induction on n (line 3)`. -/
def Site.describe (site : Site) : String :=
  let on := if site.on.isEmpty then "the induction" else s!"the induction on {site.on}"
  if site.line == 0 then on else s!"{on} (line {site.line})"

/-- An induction in scope: where it began, whether it is strong, and its hypotheses here, the
strong induction's `ih` or a case's own, one for each field it has one for. -/
structure Frame where
  site : Site
  strong : Bool
  hypotheses : Array FVarId
  deriving Inhabited

/-- A case of a structural induction the text is in: where the induction began, the case's own
hypotheses and their names, by which they are found again where a case analysis inside the case
has reverted and reintroduced them, and the strong inductions' hypotheses in scope where the case
began, which are outside it. -/
structure CaseFrame where
  site : Site
  hypotheses : Array FVarId
  names : Array Name
  outside : Array FVarId
  deriving Inhabited

/-- The cases the text is in, innermost last (`withCaseFrame`). -/
initialize caseFrames : ProofLocal (Array CaseFrame) ← ProofLocal.register #[]

/-- The strong inductions begun, in order: each one's hypothesis, where it began, and the
expression it is on, as the proof records it. -/
initialize strongSites : ProofLocal (Array (FVarId × Site × Expr)) ← ProofLocal.register #[]

/-- Where each structural induction began, by its cases' goals (`recordInductionCases`). -/
initialize inductionSites : ProofLocal (Std.HashMap MVarId Site) ← ProofLocal.register {}

/-- Record a strong induction whose hypothesis is `ih`, begun at `site`, on `inducted`. -/
def recordStrong (ih : FVarId) (site : Site) (inducted : Expr) : MetaM Unit :=
  strongSites.modify (·.push (ih, site, inducted))

/-- Record where the structural induction whose cases' goals are `cases` began. -/
def recordInductionCases (cases : Array MVarId) (site : Site) : MetaM Unit :=
  inductionSites.modify fun sites => cases.foldl (fun sites g => sites.insert g site) sites

/-- Where the structural induction of the case whose goal is `goal` began, if it is one's. -/
def inductionSite? (goal : MVarId) : MetaM (Option Site) :=
  return (← inductionSites.get)[goal]?

/-- The site of the syntax `stx`: `on`, as the text writes it, and the line it begins on. -/
def siteOf (stx : Syntax) (on : Syntax) : CoreM Site := do
  let fileMap ← getFileMap
  let line := match stx.getPos? with
    | some pos => (fileMap.toPosition pos).line
    | none => 0
  let on := if on.isMissing then "" else match on.reprint with
    | some text => text.trimAscii.toString
    | none => toString on
  return { on, line }

/-- The strong inductions' hypotheses in scope, outermost first, each with its record: the locals
named `ih` recorded where the induction began (`recordStrong`), or carried across a case analysis
or `wlog` that bound them again (`carryStrong`), the latest of each induction. A local the text
calls `ih` is no induction's (P1′ of the audit). -/
def strongHypotheses : MetaM (Array (LocalDecl × Site × Expr)) := do
  let sites ← strongSites.get
  let mut found : Array (LocalDecl × Site × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.userName != `ih then continue
    if let some (_, site, inducted) := sites.find? (·.1 == d.fvarId) then
      -- A hypothesis bound again stands for the one it hides.
      found := (found.filter (·.2.1 != site)).push (d, site, inducted)
  return found

/-- Carry the record across a case analysis or `wlog` that reverted and bound again strong
inductions' hypotheses, here, where they are bound again: each local named `ih` that was not in
scope before, among `before`, stands for one recorded there, in order: for those no longer in
scope, as a case analysis leaves them, or else for the last ones, as `wlog`, which binds the
whole context again, leaves them in the validator's walk. -/
def carryStrong (before : Array FVarId) : MetaM Unit := do
  let lctx ← getLCtx
  let sites ← strongSites.get
  let fresh := lctx.foldl (init := #[]) fun found d =>
    if d.isImplementationDetail || d.userName != `ih || before.contains d.fvarId ||
      sites.any (·.1 == d.fvarId) then found else found.push d.fvarId
  if fresh.isEmpty then return
  let recorded := sites.filter fun (ih, _) => before.contains ih
  let gone := recorded.filter fun (ih, _) => !lctx.contains ih
  let carried := if gone.size ≥ fresh.size then gone.extract (gone.size - fresh.size) gone.size
    else recorded.extract (recorded.size - min recorded.size fresh.size) recorded.size
  for (ih, (_, site, inducted)) in fresh.zip carried do
    strongSites.modify (·.push (ih, site, inducted))

/-- A case frame's hypotheses here: its own, or, where a case analysis has reverted and
reintroduced them, the latest locals with their names. -/
def CaseFrame.current (frame : CaseFrame) : MetaM (Array FVarId) := do
  let lctx ← getLCtx
  return (frame.hypotheses.zip frame.names).filterMap fun (h, name) =>
    if lctx.contains h then some h
    else if name.isAnonymous then none
    else (lctx.findFromUserName? name).map (·.fvarId)

/-- The inductions in scope, outermost first: the strong ones by their hypotheses, and the cases
the text is in. A strong induction begun before a case began is outside it. -/
def frames : MetaM (Array Frame) := do
  let strong ← strongHypotheses
  let cases ← caseFrames.get
  let mut result := #[]
  let mut placed : Array FVarId := #[]
  for c in cases do
    for (d, site, _) in strong do
      if c.outside.contains d.fvarId && !placed.contains d.fvarId then
        result := result.push { site, strong := true, hypotheses := #[d.fvarId] }
        placed := placed.push d.fvarId
    result := result.push { site := c.site, strong := false, hypotheses := ← c.current }
  for (d, site, _) in strong do
    unless placed.contains d.fvarId do
      result := result.push { site, strong := true, hypotheses := #[d.fvarId] }
  return result

/-- The innermost induction in scope, which owns "the induction hypothesis". -/
def innermost? : MetaM (Option Frame) :=
  return (← frames).back?

/-- Every induction hypothesis in scope, of every induction. -/
def allHypotheses : MetaM (Array LocalDecl) := do
  let lctx ← getLCtx
  return (← frames).flatMap fun f => f.hypotheses.filterMap lctx.find?

/-- The name of the induction hypothesis for the field named `field`: `ihg` for `g`. -/
def hypothesisName (field : Name) : Name :=
  field.eraseMacroScopes.appendBefore "ih"

/-- The hypothesis `the induction hypothesis [for g]` cites, from the record: for `g`, `ihg` of
the innermost induction that has a field `g`; otherwise the innermost induction's own hypothesis,
which a case with none or several does not have. Why not, if there is none. -/
def citedHypothesis (field? : Option Name) : MetaM (Except MessageData LocalDecl) := do
  let lctx ← getLCtx
  let all ← frames
  let some inner := all.back?
    | return .error m!"the text cites the induction hypothesis, but no induction is in progress"
  match field? with
  | some field =>
    let name := hypothesisName field
    for f in all.reverse do
      for h in f.hypotheses do
        if let some d := lctx.find? h then
          if d.userName == name then return .ok d
    let names := ", ".intercalate ((← allHypotheses).map (toString ·.userName)).toList
    return .error m!"the text cites the induction hypothesis for {field}, but no induction in \
      scope has a hypothesis for {field}; the hypotheses are {names}"
  | none =>
    let own := inner.hypotheses.filterMap lctx.find?
    -- A rule's hypothesis for a value that is no field, as `Nat.twoStepInduction`'s for n + 1, is
    -- `ih`, the case's own.
    if let some d := own.find? (·.userName == `ih) then return .ok d
    match own with
    | #[d] => return .ok d
    | #[] =>
      let outer := if all.size > 1 then m!", and that of {all[all.size - 2]!.site.describe} is \
          hidden by it: restate what this case needs from it before {inner.site.describe}, `By \
          the induction hypothesis, …`, and state the fact where a justification needs it, \
          `‹…›`" else m!""
      return .error m!"this case of {inner.site.describe} has no induction hypothesis of its own\
        {outer}"
    | _ =>
      let names := ", ".intercalate (own.map (toString ·.userName)).toList
      return .error m!"the text cites the induction hypothesis, but the case has several, \
        {names}; say which, as `the induction hypothesis for g`"

/-- The record of a case of a structural induction begun at `site`, whose own hypotheses are
`hypotheses`, read here, where the case's binders have their names. -/
def caseFrameHere (site : Site) (hypotheses : Array FVarId) : MetaM CaseFrame := do
  let lctx ← getLCtx
  let names := hypotheses.map fun h => (lctx.find? h).map (·.userName) |>.getD .anonymous
  let outside := lctx.foldl (init := #[]) fun found d =>
    if !d.isImplementationDetail && d.userName == `ih then found.push d.fvarId else found
  return { site, hypotheses, names, outside }

/-- The record of a case of a structural induction begun at `site`, whose own hypotheses are
`hypotheses`, read where the case's binders have their names, in the context of `named`. -/
def caseFrameAt (named : MVarId) (site : Site) (hypotheses : Array FVarId) : MetaM CaseFrame :=
  named.withContext (caseFrameHere site hypotheses)

/-- The record of the case whose goal was `case`, if it is a case of a structural induction
(`recordInductionCases`), its binders named in `named` (`caseFrameAt`). -/
def caseFrame? (case named : MVarId) (hypotheses : Array FVarId) : MetaM (Option CaseFrame) := do
  let some site ← inductionSite? case | return none
  return some (← caseFrameAt named site hypotheses)

/-- Run `k` in the case `frame?`, if any: the record's innermost induction there. -/
def withCaseFrame {α : Type} {m : Type → Type} [Monad m] [MonadEnv m] [MonadFinally m]
    (frame? : Option CaseFrame) (k : m α) : m α := do
  let some frame := frame? | k
  let outer ← caseFrames.get
  caseFrames.set (outer.push frame)
  try k finally caseFrames.set outer

/-! ## A hidden hypothesis, used -/

/-- The sentences' visible citations of induction hypotheses where a justification is checked:
those `the induction hypothesis for m` names, which its justification may use though an inner
induction hides them (`withVisible`). -/
initialize visibleHypotheses : ProofLocal (Array FVarId) ← ProofLocal.register #[]

/-- Run `k` with `hypotheses` cited visibly by the sentence whose justification it checks. -/
def withVisible {α : Type} {m : Type → Type} [Monad m] [MonadEnv m] [MonadFinally m]
    (hypotheses : Array FVarId) (k : m α) : m α := do
  let outer ← visibleHypotheses.get
  visibleHypotheses.set (outer ++ hypotheses)
  try k finally visibleHypotheses.set outer

/-- What a justification must not use: each induction hypothesis in scope of an induction that an
inner one hides, with that induction and the innermost, which hides it. -/
def hiddenHypotheses : MetaM (Array (FVarId × Frame × Frame)) := do
  let all ← frames
  let some inner := all.back? | return #[]
  return (all.pop).flatMap fun f => f.hypotheses.map (·, f, inner)

/-- Why a justification whose proof is `used`, the locals it uses, may not use one of them: a
hypothesis of an induction that an inner one hides, which the sentence does not name visibly
(`visible`, and `withVisible`'s). -/
def hiddenUse? (used : FVarId → Bool) (visible : Array FVarId) : MetaM (Option MessageData) := do
  unless ← enabled do return none
  let visible := visible ++ (← visibleHypotheses.get)
  for (h, outer, inner) in ← hiddenHypotheses do
    if visible.contains h || !used h then continue
    let some d := (← getLCtx).find? h | continue
    let name := d.userName.eraseMacroScopes.toString
    let field := String.ofList (name.toList.drop 2)
    let cite := if outer.strong || !name.startsWith "ih" || field.isEmpty then m!"" else
      m!"cite it as \"the induction hypothesis for {field}\", or "
    return some m!"this justification uses the hypothesis of {outer.site.describe}, which \
      {inner.site.describe} hides; {cite}restate it before {inner.site.describe}, \"By the \
      induction hypothesis, …\", and state the fact here, ‹…›"
  return none

end Arta.Hygiene
