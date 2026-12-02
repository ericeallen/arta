import ArtaReader.Structure

/-!
# Names are visibly used

A name a naming clause gives must be cited by a visible sentence within its scope. A name that only a
justification uses is a hidden step: the reader meets `h` where it is named and never again, while
the fact it names does its work out of sight. The text cites it in a sentence, `By h, …`, `By (h),
…`, `…, using h`, `This contradicts h`, `2.29 implies that …`, or drops the name, and the
justification that needs the fact states it, `‹p›`.

**Naming clauses** are every way the text gives a fact a name:
- `, and call this h`, after a supposition, a claim, a choice, a case's pattern or a `where`
  premise, and in a statement's preamble, `Suppose p, and call this h`;
- a case's typed premise, `Case zero, where h : n = 0`;
- a numbered display, `(2.29) S`, and a block's tag, `(A) S`, which name the fact `S` leaves.

A statement's hypothesis counts as cited when a sentence of its proof cites it, or a later noted
fact of the statement does, `By X and h, p.` (`Preamble.notedSentence`). A `Throughout`'s
named supposition is not checked here: it is cited across commands, and this check reads one
command at a time.

**Tracked through the elaborator.** The check reads the command's info trees after it is
elaborated (a linter, so that it runs in books, chunks and tests alike, and at the end of each
proof). The fact a clause names is the local its sentence's elaboration adds under that name,
found in the goals of the sentence's tactic information: a new local, not in the context the
sentence began with. A sentence cites what each name it writes outside its justifications resolves
to in the context it is elaborated in, the latest local of that name there, or what the term
information recorded for the name. A name shadowed by a later clause is therefore a different
fact, and citing the later one does not cite the earlier. Where an induction or a case analysis
binds a fact again under its name, a citation of the new local counts for the latest clause of
that name before it.

**Labels.** A numbered display `(2.29)` is cited by its number (`By 2.29`, `using 2.29`, `2.29
implies that`), and a block's tag `(A)` by `As in (A)`, which replays the block and writes the
label in its sentence: each is a name the sentence writes, resolved as above.

The refusal is made at the clause, under `arta.names`: `error`, the default, or `off`, which a
file not yet respelled sets at its top until its respelling removes it.
-/

namespace Arta.VisibleNames

open Lean Elab Command Meta

/-- Report, for each naming clause, the fact it names and whether a sentence cites it. -/
register_option arta.names.trace : Bool := {
  defValue := false
  descr := "report each naming clause's fact and whether a sentence cites it"
}

register_option arta.names : String := {
  defValue := "error"
  descr := "a name a naming clause gives must be cited by a visible sentence within its scope: \
    error (the default), or off for a file not yet respelled"
}

/-- Whether the check is on; an unknown value is an error, so that it cannot turn the check off. -/
def enabled {m : Type → Type} [Monad m] [MonadOptions m] [MonadError m] : m Bool := do
  match arta.names.get (← getOptions) with
  | "error" => return true
  | "off" => return false
  | mode => throwError "unknown arta.names value `{mode}`; use error or off"

/-! ## What the text names -/

/-- A naming clause: the name it gives, as written for messages, the identifier it binds, where
the refusal is reported, and the range of the clause. -/
structure Site where
  name : Name
  written : String
  ref : Syntax
  start : String.Pos.Raw
  stop : String.Pos.Raw

/-- The canonical range of `stx`, if it has one: positions the text has, not ones an elaborator
made up. -/
def rangeOf? (stx : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) := do
  let start ← stx.getPos? (canonicalOnly := true)
  let stop ← stx.getTailPos? (canonicalOnly := true)
  return (start, stop)

/-- The identifier a clause's name gives: the identifier, or the one ArtaReader makes of a phrase,
`the positivity hypothesis` (`Numbering.phraseIdentifier`). -/
def clauseName (named : Syntax) : Name :=
  if named.getKind == ``Arta.hypothesisPhrase then
    Numbering.phraseIdentifier (phraseWordsOf named)
  else named.getId

/-- A site for the clause `clause` naming `named`. -/
def siteOf (clause named : Syntax) : Option Site := do
  let (start, stop) ← rangeOf? clause
  let name := clauseName named
  if name.isAnonymous then none
  return { name, written := (named.reprint.getD (toString name)).trimAscii.toString, ref := clause,
           start, stop }

/-- Whether `stx` is a justification, `:= j`, which is Lean: nothing in it is visible text. -/
def isJustification (stx : Syntax) : Bool :=
  stx.getKind == ``Arta.justification

/-- The names a case's `where` clause gives its premises by typed bindings, `where h : P`, each
the hypothesis it names (`caseBindingPremises`). -/
def typedPremiseSites (c : Syntax) : Array Site :=
  (statedPremiseItems (caseClause c)).flatMap fun item =>
    if item[1].getKind != ``Arta.caseBinding then #[] else
    (Binders.groupsOf item[1][0]).flatMap fun g =>
      match g.domain with
      | .type _ => g.names.filterMap fun x => siteOf x x
      | _ => #[]

/-- The naming clauses of `stx`, outside its justifications (see the module's description). -/
partial def sitesIn (stx : Syntax) : Array Site :=
  if isJustification stx then #[] else
  let here : Array Site :=
    if stx.getKind == ``Arta.namingClause then (siteOf stx stx[4]).toArray
    else if let some clause := namingOfEnding? stx then (siteOf stx clause[4]).toArray
    else if stx.getKind == ``Arta.numberedDisplay then
      match stx[1].isLit? scientificLitKind with
      | some number => (do
          let (start, stop) ← rangeOf? stx[1]
          some { name := .mkSimple number, written := s!"({number})", ref := stx[1], start, stop }
            : Option Site).toArray
      | none => #[]
    else if stx.getKind == ``Arta.caseSentence then typedPremiseSites stx
    else if stx.getKind == ``Arta.partSentence && stx[3].getNumArgs != 0 &&
        isBlockTag stx[1] then
      -- `(A) S`: a block's tag names `S`'s fact `A`, as `nameFact` does; a part's label names
      -- the part, not a fact.
      (do
        let (start, stop) ← rangeOf? stx[1]
        some { name := stx[1].getId, written := s!"({stx[1].getId})", ref := stx[1], start, stop }
          : Option Site).toArray
    else #[]
  here ++ stx.getArgs.flatMap sitesIn

/-- Whether `stx` is a clause, which is not a citation of what it names. -/
def isNaming (stx : Syntax) : Bool :=
  stx.getKind == ``Arta.namingClause || (namingOfEnding? stx).isSome

/-- A name a sentence writes, outside its justifications and naming clauses: the name, and its
range. -/
structure Occurrence where
  name : Name
  stx : Syntax
  start : String.Pos.Raw
  stop : String.Pos.Raw

/-- The names `stx` writes that may cite a fact (see the module's description): identifiers and
their prefixes, numbers (a numbered display's, `2.29`), hypotheses named as phrases (`the
positivity hypothesis`), and labels of one word, `(h)`, `(A)`. A numbered display's own number and
a clause's name are not citations. -/
partial def occurrencesIn (stx : Syntax) : Array Occurrence :=
  if isJustification stx || isNaming stx then #[] else
  let at_ (name : Name) : Array Occurrence :=
    match rangeOf? stx with
    | some (start, stop) => #[{ name, stx, start, stop }]
    | none => #[]
  -- A numbered display's own number and a block tag's own label name, and do not cite.
  if stx.getKind == ``Arta.numberedDisplay || stx.getKind == ``Arta.partSentence then
    stx.getArgs.extract 2 stx.getNumArgs |>.flatMap occurrencesIn
  -- A typed premise's name, `where h : P`, names; its type is a formula.
  else if stx.getKind == ``Arta.caseBinding then
    (Binders.groupsOf stx[0]).flatMap fun g =>
      match g.domain with
      | .type τ => occurrencesIn τ
      | _ => occurrencesIn g.ref
  else if stx.isIdent then at_ stx.getId
  else if let some number := stx.isLit? scientificLitKind then at_ (.mkSimple number)
  else if let some words := Numbering.hypothesisPhrase? stx then
    at_ (Numbering.phraseIdentifier words)
  else if stx.getKind == ``Arta.label then
    match Numbering.labelWordsOf stx with
    | [w] => at_ (.mkSimple w)
    | _ => #[]
  else stx.getArgs.flatMap occurrencesIn

/-! ## What the elaborator bound and resolved -/

/-- A sentence's tactic information, with its context and range. -/
structure Step where
  ctx : ContextInfo
  info : TacticInfo
  start : String.Pos.Raw
  stop : String.Pos.Raw
  /-- Its place in the tree, in pre-order. -/
  index : Nat

/-- The tactic information of `trees` that has a range in the text, in pre-order, and the term
information of identifiers that elaborated to a local. -/
def collect (trees : PersistentArray InfoTree) : Array Step × Array TermInfo := Id.run do
  let mut steps := #[]
  let mut terms := #[]
  for tree in trees do
    (steps, terms) := tree.foldInfo (init := (steps, terms)) fun ctx info (steps, terms) =>
      match info with
      | .ofTacticInfo ti =>
        match rangeOf? ti.stx with
        | some (start, stop) =>
          (steps.push { ctx, info := ti, start, stop, index := steps.size }, terms)
        | none => (steps, terms)
      | .ofTermInfo ti =>
        if ti.expr.consumeMData.isFVar && (rangeOf? ti.stx).isSome then (steps, terms.push ti)
        else (steps, terms)
      | _ => (steps, terms)
  return (steps, terms)

/-- The innermost step whose range contains `start`–`stop`, the first in pre-order of those as
small. -/
def innermost (steps : Array Step) (start stop : String.Pos.Raw) : Option Step :=
  steps.foldl (init := none) fun best s =>
    if s.start ≤ start && stop ≤ s.stop then
      match best with
      | some b => if s.stop.byteIdx - s.start.byteIdx < b.stop.byteIdx - b.start.byteIdx then some s
                  else some b
      | none => some s
    else best

/-- The local context of `goal` in `mctx`, if it is declared there. -/
def lctxOf (mctx : MetavarContext) (goal : MVarId) : Option LocalContext :=
  (mctx.findDecl? goal).map (·.lctx)

/-- The steps nested in `step`'s range, `step` first, in pre-order. -/
def within (steps : Array Step) (step : Step) : Array Step :=
  steps.filter fun s => s.index ≥ step.index && step.start ≤ s.start && s.stop ≤ step.stop

/-- The local a step's elaboration named `name`: in the goals of the steps nested in `step`,
before or after each, the first local named `name` that was not so named in `step`'s context
before it, a new local or one renamed, as a case names the supposition its analysis made `this`.
With its context, for printing what it states. -/
def namedLocal? (steps : Array Step) (step : Step) (name : Name) :
    Option (LocalDecl × ContextInfo × MetavarContext × LocalContext) := do
  let before : Std.HashMap FVarId Name := step.info.goalsBefore.foldl (init := {}) fun m g =>
    match lctxOf step.info.mctxBefore g with
    | some lctx => lctx.foldl (init := m) fun m d => m.insert d.fvarId d.userName
    | none => m
  for s in within steps step do
    let candidates := s.info.goalsBefore.map (s.info.mctxBefore, ·) ++
      s.info.goalsAfter.map (s.info.mctxAfter, ·)
    for (mctx, g) in candidates do
      let some lctx := lctxOf mctx g | continue
      let some d := lctx.findFromUserName? name | continue
      unless before[d.fvarId]? == some name do return (d, s.ctx, mctx, lctx)
  none

/-- The local `name`, or the longest prefix of it that is a local, `h` of `h.symm` and `h.1`, in
`lctx`. -/
partial def resolveIn (lctx : LocalContext) (name : Name) : Option FVarId :=
  match lctx.findFromUserName? name with
  | some d => some d.fvarId
  | none => match name with
    | .str p _ | .num p _ => if p.isAnonymous then none else resolveIn lctx p
    | .anonymous => none

/-- What an occurrence resolves to: the locals its term information recorded at its range, and the
local of its name in the context of the innermost step containing it, before that step. -/
def resolve (steps : Array Step) (terms : Array TermInfo) (o : Occurrence) : Array FVarId :=
  let recorded := terms.filterMap fun ti =>
    match rangeOf? ti.stx with
    | some (start, stop) => if start == o.start && stop == o.stop then some ti.expr.consumeMData.fvarId!
                            else none
    | none => none
  let inContext := (do
    let step ← innermost steps o.start o.stop
    let g ← step.info.goalsBefore.head?
    let lctx ← lctxOf step.info.mctxBefore g
    resolveIn lctx o.name : Option FVarId).toArray
  recorded ++ inContext

/-! ## The check -/

/-- The refusal of a name no sentence cites, `p` what it names. -/
def refusal (written : String) (p : String) : MessageData :=
  m!"`{written}` is named here, but no sentence cites it: cite it in a sentence, or drop the name \
    and state the fact where a justification needs it, ‹{p}›"

/-- The refusal of a statement's hypothesis named where no proof can cite it. -/
def unprovedRefusal (written : String) : MessageData :=
  m!"`{written}` is named here, but no sentence cites it: this statement has no proof whose \
    sentences could; drop the name"

/-- What the noted facts of a statement in `stx` cite, `By X and h,` (`Preamble.notedSentence`). -/
partial def notedCitationsIn (stx : Syntax) : Array Syntax :=
  if stx.isOfKind `Arta.Preamble.notedBy then #[stx[1]]
  else stx.getArgs.flatMap notedCitationsIn

/-- Check the command `stx` (see the module's description). -/
def check (stx : Syntax) : CommandElabM Unit := do
  let on ← try enabled catch e => do logException e; pure false
  unless on do return
  let trace := arta.names.trace.get (← getOptions)
  if stx.getKind == `Arta.Standing.throughout then return
  -- A statement's name cited by a later noted fact, `By X and h, p.` (`Preamble.notedSentence`),
  -- is cited by a visible sentence of the statement.
  let notedCited := (notedCitationsIn stx).flatMap occurrencesIn
  let sites := (sitesIn stx).filter fun site =>
    !notedCited.any fun o => o.name == site.name && site.stop ≤ o.start
  if sites.isEmpty then return
  let (steps, terms) := collect (← getInfoTrees)
  -- Each site's local: a sentence's, or, for a statement's clause, outside every step, the
  -- proof's hypothesis of that name.
  let mut named : Array (Site × Option (LocalDecl × ContextInfo × MetavarContext × LocalContext)) :=
    #[]
  for site in sites do
    match innermost steps site.start site.stop with
    | some step =>
      match namedLocal? steps step site.name with
      | some found => named := named.push (site, some found)
      | none =>
        if trace then logInfoAt site.ref m!"{site.written} names no new local"
    | none =>
      -- A statement's hypothesis: the proof's local of its name, in the first step whose
      -- context has one, the proof's outermost.
      let found? := steps.findSome? fun step => do
        let g ← step.info.goalsBefore.head?
        let lctx ← lctxOf step.info.mctxBefore g
        let d ← lctx.findFromUserName? site.name
        return (d, step.ctx, step.info.mctxBefore, lctx)
      match found? with
      | some found => named := named.push (site, some found)
      | none => if steps.isEmpty then named := named.push (site, none)
  if named.isEmpty then return
  let locals : Std.HashSet FVarId := named.foldl (init := {}) fun s (_, found?) =>
    match found? with
    | some (d, _) => s.insert d.fvarId
    | none => s
  -- What the sentences cite: each occurrence's locals; a local no clause names, a fact bound
  -- again under a clause's name, counts for the latest clause of that name before it.
  let mut cited : Std.HashSet FVarId := {}
  let mut citedSites : Std.HashSet Nat := {}
  for o in occurrencesIn stx do
    for fv in resolve steps terms o do
      if locals.contains fv then cited := cited.insert fv
      else
        let latest := named.zipIdx.foldl (init := none) fun best ((site, _), i) =>
          if site.name == o.name && site.stop ≤ o.start then some i else best
        if let some i := latest then citedSites := citedSites.insert i
  for ((site, found?), i) in named.zipIdx do
    match found? with
    | none => logErrorAt site.ref (unprovedRefusal site.written)
    | some (d, ctx, mctx, lctx) =>
      let isCited := cited.contains d.fvarId || citedSites.contains i
      if trace then
        logInfoAt site.ref m!"{site.written} names {d.userName}, {if isCited then "cited" else "not cited"}"
      if isCited then continue
      -- On one line, as the text would state it.
      let p ← liftIO <| ({ ctx with mctx }).runMetaM lctx do
        return (← ppExpr (← instantiateMVars d.type)).pretty 100000
      logErrorAt site.ref (refusal site.written p)

/-- The check as a linter, run after each command with its info trees complete. A failure of the
check itself is reported, never ignored. -/
def visibleNamesLinter : Linter where
  run := withSetOptionIn check
  name := `arta.names

initialize addLinter visibleNamesLinter

end Arta.VisibleNames
