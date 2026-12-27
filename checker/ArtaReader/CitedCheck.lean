import ArtaReader.Budget
import ArtaReader.Cited
import ArtaReader.Counterparts

/-!
# The book's citations: discharged, assumed, or resting on themselves

A book may cite a result before it proves it, as Axler cites his own 4.8 in chapter 2 and proves it
in chapter 4 (`ArtaReader.Theories`). The citation is a class, a hypothesis of every theorem that
uses it, and a discharge later in the book installs an instance that proves it. Each module checks
its own text; whether every such forward reference is in the end discharged is a fact about the
whole book, and `arta-lean dev citations ROOT [PREFIX]` checks it here, reading the built modules as
`arta-lean dev junk` does.

**The book** is the modules under `PREFIX` (by default `ROOT`) that `ROOT` imports. Its **source
keys** are those its modules declare, `arta_book source Axler2024`. A cited class is
- **in-book** when its citation's source is one of the book's keys: the book cites itself, and
  must discharge the citation in one of its modules;
- **external** otherwise: another work, a legitimate assumption, reported with the theorems that
  rest on it.

**Resolution.** A cited class is resolved as instance synthesis resolves it where the book is
imported: by one of its discharges, whose statement may still take other cited classes, each
resolved in turn (a partial discharge); a class with no discharge stays a hypothesis. What is
left is the class's **residual**, the cited hypotheses that remain once the discharges apply. A
discharge that rests, directly or through other classes' discharges, on the class it discharges
proves nothing; instance synthesis cannot close the cycle, resolution reports it as one, and a
theorem that cites the class keeps it as a hypothesis. Of a
class's several discharges, the first whose resolution has no residual is taken, then the first
with no cycle, latest declared first, as synthesis tries them.

**The check fails** when an in-book class has no discharge in the book, when its residual still
holds an in-book class, when any class's resolution is a cycle, or when the discharge a class
resolves by uses an axiom beyond the standard three, as `sorryAx` where the proving theorem is
still open: such a discharge carries no proof. It also fails, even if every citation is discharged,
when a result breaks the book's order (`Arta.Counterparts.violations`), which only a check of the
whole book can see, and when no module's name begins with `PREFIX`: a mistyped name selects
nothing, and a check of nothing says nothing of the book.

**Independent evidence.** For each theorem of the book, its cited hypotheses and its residual are
printed, and the residual is confirmed by Lean's own instance synthesis rather than by the
resolution above: with the residual's classes as the only cited instances in scope, every cited
hypothesis of the statement is synthesized; and without any one of them, some hypothesis is not.
A reader can check the same with Lean alone, in a file that imports the book:
`#synth Cited.Axler2024.theorem_4_8` succeeds exactly when that citation is discharged, and
`example : statement := theorem` elaborates exactly when the theorem rests on no citation.
-/

namespace Arta.CitedCheck

open Lean Meta

/-- A discharge of a cited class: the instance, the module that declares it, and the cited classes
its statement still takes, which must be resolved before it proves its class. -/
structure Discharge where
  inst : Name
  module : Name
  rests : Array Name
  deriving Inhabited, BEq

/-- A step of a resolution in progress: the class being resolved and the discharge tried for it. -/
structure Step where
  cls : Name
  inst : Name
  deriving Inhabited, BEq

/-- How a cited class resolves: the cited classes left as hypotheses, in the order of their text,
and the discharge taken, if any; or a cycle, the steps from the class where it closes back to
that class. -/
inductive Resolution where
  | residual (left : Array Name) (via : Option Name)
  | cycle (steps : Array Step)
  deriving Inhabited, BEq

/-- The cited classes the statement `type` takes as hypotheses, in order, without repetition. -/
def citedHypotheses (type : Expr) (reachable : Cited.Reachability := Cited.currentReachability) :
    MetaM (Array Name) :=
  return (← Cited.standingOf type reachable).cited

/-- What resolution reads: every discharge in the environment, by the class it discharges, latest
declared first, as instance synthesis tries them. -/
def dischargeTable (env : Environment)
    (reachable : Cited.Reachability := Cited.currentReachability) :
    MetaM (NameMap (Array Discharge)) := do
  let mut table : NameMap (Array Discharge) := {}
  for (cls, insts) in (Cited.extension.getState env).discharges.toList do
    let mut found := #[]
    for inst in insts.reverse do
      let some info := env.find? inst | continue
      let module := (env.getModuleIdxFor? inst).bind (env.header.moduleNames[·.toNat]?)
        |>.getD env.mainModule
      found := found.push { inst, module, rests := ← citedHypotheses info.type reachable }
    table := table.insert cls found
  return table

/-- The union of two arrays of names, in the order of their text. -/
def union (a b : Array Name) : Array Name :=
  (b.foldl (fun acc n => if acc.contains n then acc else acc.push n) a).qsort
    (·.toString < ·.toString)

/-- Resolve `cls` under the steps `stack` already in progress (`Resolution`). -/
partial def resolve (table : NameMap (Array Discharge)) (stack : Array Step) (cls : Name) :
    Resolution := Id.run do
  if let some i := stack.findIdx? (·.cls == cls) then
    return .cycle (stack.extract i stack.size)
  let discharges := table.getD cls #[]
  if discharges.isEmpty then return .residual #[cls] none
  let mut firstOpen : Option Resolution := none
  let mut firstCycle : Option Resolution := none
  for d in discharges do
    match resolveAll table (stack.push { cls, inst := d.inst }) d.rests with
    | .residual left _ =>
      if left.isEmpty then return .residual #[] (some d.inst)
      if firstOpen.isNone then firstOpen := some (.residual left (some d.inst))
    | c@(.cycle _) => if firstCycle.isNone then firstCycle := some c
  return firstOpen.getD (firstCycle.getD (.residual #[cls] none))
where
  /-- Resolve each of `classes`, the residuals' union, or the first cycle. -/
  resolveAll (table : NameMap (Array Discharge)) (stack : Array Step) (classes : Array Name) :
      Resolution := Id.run do
    let mut left := #[]
    for c in classes do
      match resolve table stack c with
      | .residual more _ => left := union left more
      | cycle => return cycle
    return .residual left none

/-- What the check found of one cited class. -/
structure ClassReport where
  cls : Name
  citation : Cited.Citation
  inBook : Bool
  /-- Its discharges in the book's modules. -/
  bookDischarges : Array Discharge
  resolution : Resolution
  /-- The axioms beyond the standard three that the discharge taken uses, as `sorryAx` where the
  proving theorem is still open. -/
  nonstandard : Array Name := #[]
  deriving Inhabited

/-- What the check found of one theorem of the book. -/
structure TheoremReport where
  name : Name
  module : Name
  /-- The cited classes its statement takes. -/
  cited : Array Name
  /-- Those left once the discharges apply, sorted: each class's residual, and each class whose
  resolution is a cycle, which instance synthesis cannot close. -/
  residual : Array Name
  /-- The classes of `residual` whose resolution is a cycle. -/
  cyclic : Array Name
  /-- Where instance synthesis disagrees with the resolution, why. -/
  disagreement : Option String := none
  deriving Inhabited

/-- The whole check: the book's modules and source keys, its cited classes and theorems, and its
failures. -/
structure Report where
  pfx : Name
  modules : Array Name
  sources : Array Name
  classes : Array ClassReport
  theorems : Array TheoremReport
  /-- How many of the book's results carry a number, and how many counterparts it declares
  (`ArtaReader.Counterparts`). -/
  numbered : Nat := 0
  counterparts : Nat := 0
  /-- The counterparts it declares that its environment does not hold: failures where the book has a
  numbered result, and otherwise only named, since nothing was held to them. -/
  absent : Array Name := #[]
  failures : Array String
  deriving Inhabited

/-- How a report names a cited class: `Cited.A.theorem_1 (A, Theorem 1)`. -/
def classText (env : Environment) (cls : Name) : String :=
  match Cited.citation? env cls with
  | some c => s!"{cls} ({c.text})"
  | none => toString cls

/-- What a cycle says of the class `cls` whose resolution it is: the class is on it, or rests on a
cycle of other classes' discharges. -/
def cycleWording (cls : Name) (steps : Array Step) : String :=
  if steps[0]?.any (·.cls == cls) then "rests on itself" else "rests on a cycle of other citations"

/-- A cycle as a sentence: each class, proved by its discharge from the next. -/
def cycleText (env : Environment) (steps : Array Step) : String :=
  let first := steps[0]?.map (·.cls) |>.getD .anonymous
  let links := steps.toList.zip (steps.toList.drop 1 ++ [⟨first, .anonymous⟩]) |>.map
    fun (step, next) => s!"{classText env step.cls} is discharged by {step.inst} from {next.cls}"
  ", and ".intercalate links

/-- Whether `name`, a constant of a book module, is a theorem the check reports: written in the
book, not generated, not a cited class's field, which states the citation, and not a discharge,
which is reported with its class. -/
def reportedTheorem (env : Environment) (name : Name) (info : ConstantInfo) : MetaM Bool := do
  unless info matches .thmInfo _ do return false
  if (Cited.discharged? env name).isSome then return false
  if let some structure_ := env.getProjectionStructureName? name then
    if Cited.isCitedClass env structure_ then return false
  return (← findDeclarationRanges? name).isSome

/-- Run `k` with exactly the local instances `keep` among the cited hypotheses `cited`, every
other local instance kept as it is. -/
def withCitedInstances {α : Type} (cited keep : Array Expr) (k : MetaM α) : MetaM α :=
  let kept (li : LocalInstance) : Bool := !cited.contains li.fvar || keep.contains li.fvar
  withReader (fun ctx => { ctx with localInstances := ctx.localInstances.filter kept }) k

/-- Whether every one of `types` is synthesized. -/
def allSynthesized (types : Array Expr) : MetaM Bool :=
  types.allM fun type => return (← synthInstance? type).isSome

/-- Confirm a theorem's residual by instance synthesis (`ArtaReader.CitedCheck`): with the residual's
classes the only cited instances in scope, each cited hypothesis of `type` is synthesized, and
without any one of them some hypothesis is not. A residual class the statement does not take is
put in scope as a new instance. `none` when synthesis agrees, otherwise why not. -/
def confirm (type : Expr) (residual : Array Name)
    (reachable : Cited.Reachability := Cited.currentReachability) : MetaM (Option String) := do
  -- At the check's transparency: the conclusion is reduced as `Suppose` would reduce it.
  if let some why := (← Cited.packagedPremises type reachable)[0]? then return some why
  withTransparency .all <| forallTelescope type fun xs _ => do
    let mut hyps : Array (Expr × Name) := #[]
    let mut lctx ← getLCtx
    let mut instances ← getLocalInstances
    for x in xs do
      let t ← Cited.premiseType (← inferType x)
      if let some cls ← Cited.citedClass? t then
        hyps := hyps.push (x, cls)
        -- Lean's class recognition only unfolds reducible definitions. Use the disclosure's
        -- class types in this temporary context so aliases cannot defeat confirmation.
        lctx := lctx.setType x.fvarId! t
        instances := (instances.filter (·.fvar != x)).push { className := cls, fvar := x }
    withLCtx lctx instances do
      let types ← hyps.mapM fun (x, _) => inferType x
      let extra := residual.filter fun cls => !hyps.any (·.2 == cls)
      for cls in extra do
        if (← getConstInfo cls).type.isForall then
          return some s!"{cls} takes parameters and is not a hypothesis of the statement"
      withExtra extra.toList #[] fun added => do
        let cited := hyps.map (·.1) ++ added.map (·.1)
        let instancesOf (classes : Array Name) : Array Expr :=
          (hyps ++ added).filterMap fun (x, cls) => if classes.contains cls then some x else none
        unless ← withCitedInstances cited (instancesOf residual) (allSynthesized types) do
          return some "not every cited hypothesis is synthesized with the residual's classes"
        for cls in residual do
          let without := residual.filter (· != cls)
          if ← withCitedInstances cited (instancesOf without) (allSynthesized types) then
            return some s!"every cited hypothesis is synthesized without {cls}"
        return none
where
  /-- `k` with a new instance of each class of `classes`, which take no parameters; a
  universe-polymorphic class at levels left for synthesis to determine. -/
  withExtra {α : Type} (classes : List Name) (added : Array (Expr × Name))
      (k : Array (Expr × Name) → MetaM α) : MetaM α :=
    match classes with
    | [] => k added
    | cls :: rest => do
      let levels ← (← getConstInfo cls).levelParams.mapM fun _ => mkFreshLevelMVar
      withLocalDecl `cited .instImplicit (mkConst cls levels) fun x =>
        withExtra rest (added.push (x, cls)) k

/-- Why a check of the modules under `pfx` fails if there are none: a mistyped name selects nothing,
and a check of nothing says nothing of the book. -/
def nothingUnder? (env : Environment) (pfx : Name) : Option String :=
  if env.header.moduleNames.any (pfx.isPrefixOf ·) then none
  else some s!"no imported module has a name that begins with {pfx}"

/-- The axioms beyond the standard three of the instance term that synthesis builds for `cls`, which resolves by
`inst`: of every discharge that the term reaches, not only of `inst` (audit I6), since a discharge that rests, two
levels down, on a theorem still open rests on `sorryAx`. -/
def nonstandardAxioms (cls inst : Name) : MetaM (Array Name) := do
  let term? ← try synthInstance? (← mkConstWithFreshMVarLevels cls)
    catch error => Unanswered.rethrow error; pure none
  let constants := match term? with
    | some term => (term.getUsedConstants.push inst).toList.eraseDups.toArray
    | none => #[inst]
  let axioms ← constants.foldlM (init := (#[] : Array Name)) fun found c => do
    return (← collectAxioms c).foldl (fun acc a => if acc.contains a then acc else acc.push a) found
  return (axioms.filter (!Cited.standardAxioms.contains ·)).qsort Name.lt

/-- Check the citations of the book made of the modules under `pfx` (`ArtaReader.CitedCheck`). -/
def check (pfx : Name) : MetaM Report := Cited.withReachabilityCache fun reachable => do
  let env ← getEnv
  let modules := env.header.moduleNames.filter (pfx.isPrefixOf ·)
  let sources := modules.foldl (init := #[]) fun acc m =>
    match Cited.sourceOf? env m with
    | some s => if acc.contains s then acc else acc.push s
    | none => acc
  let table ← dischargeTable env reachable
  let moduleOf (name : Name) : Option Name :=
    (env.getModuleIdxFor? name).bind (env.header.moduleNames[·.toNat]?)
  let inBook (name : Name) : Bool := (moduleOf name).any (pfx.isPrefixOf ·)
  -- The book's theorems, in order of module and line.
  let mut theorems : Array (Name × Name × Nat) := #[]
  for (name, info) in env.constants.map₁.toList do
    let some module := moduleOf name | continue
    unless pfx.isPrefixOf module do continue
    unless ← reportedTheorem env name info do continue
    let line := (← findDeclarationRanges? name).map (·.range.pos.line) |>.getD 0
    theorems := theorems.push (name, module, line)
  theorems := theorems.qsort fun (n₁, m₁, l₁) (n₂, m₂, l₂) =>
    m₁.toString < m₂.toString || (m₁ == m₂ && (l₁ < l₂ || (l₁ == l₂ && n₁.toString < n₂.toString)))
  let theoremReports ← theorems.mapM fun (name, module, _) => do
    let type := (← getConstInfo name).type
    let cited ← citedHypotheses type reachable
    let resolutions := cited.map fun cls => (cls, resolve table #[] cls)
    let residual := resolutions.foldl (init := #[]) fun acc (cls, r) => match r with
      | .residual left _ => union acc left
      | .cycle _ => union acc #[cls]
    let cyclic := resolutions.filterMap fun (cls, r) => if r matches .cycle _ then some cls else none
    let disagreement ← confirm type residual reachable
    return { name, module, cited, residual, cyclic, disagreement : TheoremReport }
  -- Every cited class the book declares, cites or discharges.
  let state := Cited.extension.getState env
  let declared := state.citations.toList.filterMap fun (cls, _) =>
    if inBook cls then some cls else none
  let discharged := state.discharges.toList.filterMap fun (cls, insts) =>
    if insts.any inBook then some cls else none
  let classes := (theoremReports.foldl (fun acc t => union acc t.cited)
    (union declared.toArray discharged.toArray))
  let classReports ← classes.filterMapM fun cls => do
    let some citation := Cited.citation? env cls | return none
    let resolution := resolve table #[] cls
    let nonstandard ← match resolution with
      | .residual _ (some inst) => nonstandardAxioms cls inst
      | _ => pure #[]
    return some { cls, citation, inBook := sources.contains citation.source,
                  bookDischarges := (table.getD cls #[]).filter (pfx.isPrefixOf ·.module),
                  resolution, nonstandard }
  -- The failures.
  let mut failures := (nothingUnder? env pfx).toArray
  for c in classReports do
    let text := classText env c.cls
    match c.resolution with
    | .cycle steps =>
      failures := failures.push s!"{text} {cycleWording c.cls steps}: {cycleText env steps}"
    | .residual left _ =>
      if c.inBook && c.bookDischarges.isEmpty then
        failures := failures.push s!"{text} is cited in the book and has no discharge in it: \
          prove it and write `{c.citation.item} of {c.citation.source} is proved by …`"
      else
        let open_ := left.filter fun l =>
          (Cited.citation? env l).any (sources.contains ·.source)
        unless open_.isEmpty do
          failures := failures.push s!"{text} rests on {", ".intercalate
            (open_.toList.map (classText env))}, cited in the book and not proved"
    if let .residual _ (some inst) := c.resolution then
      unless c.nonstandard.isEmpty do
        failures := failures.push s!"{text} is discharged by {inst}, whose proof uses \
          {", ".intercalate (c.nonstandard.toList.map toString)}: a discharge proves its result \
          only on the standard axioms"
  for t in theoremReports do
    if let some why := t.disagreement then
      failures := failures.push s!"{t.name}: instance synthesis disagrees with the resolution: {why}"
  -- Book order: no numbered result rests on a later one, or on the library's version of one,
  -- directly or through a chunk theorem's proof (`ArtaReader.Counterparts`, audit I9).
  for v in ← Counterparts.violations inBook do
    failures := failures.push v.text
  let numbered := (Counterparts.numbered env).foldl (init := 0) fun n name _ =>
    if inBook name then n + 1 else n
  -- A counterpart that is no theorem of the environment holds no result to the book's order.
  let absent := Counterparts.absent env pfx
  unless numbered == 0 do
    for name in absent do
      failures := failures.push s!"`{name}` is declared as a counterpart, and nothing that the \
        book imports has this name: correct it, or import the module that declares it into the \
        book's root"
  let counterparts := (Counterparts.extension.getState env).foldl (init := 0) fun n entry =>
    if pfx.isPrefixOf entry.module then n + entry.names.size else n
  return { pfx, modules, sources, classes := classReports, theorems := theoremReports, numbered,
           counterparts, absent, failures }

/-- The theorems whose residual holds `cls`. -/
def Report.restingOn (report : Report) (cls : Name) : Array Name :=
  report.theorems.filterMap fun t => if t.residual.contains cls then some t.name else none

/-- `n` things, named in the singular `one`. -/
def countOf (n : Nat) (one : String) : String :=
  s!"{n} {one}{if n == 1 then "" else "s"}"

/-- The counts on the command's final verdict line, shared with the Lean diagnostic report. -/
def Report.summary (r : Report) : String :=
  if r.failures.isEmpty then
    let inBook := r.classes.filter (·.inBook)
    let assumed := r.classes.filter fun c => !c.inBook && match c.resolution with
      | .residual left _ => !left.isEmpty
      | .cycle _ => false
    s!"{countOf inBook.size "in-book citation"} discharged, \
      {countOf assumed.size "external citation"} assumed, \
      {countOf r.theorems.size "theorem"} confirmed by instance synthesis"
  else s!"{countOf r.failures.size "error"}"

/-- The report as `arta-lean dev citations` prints it: a header, the in-book and external citations,
the theorems with their cited hypotheses and residuals, the failures and a verdict. -/
def Report.lines (env : Environment) (r : Report) (includeVerdict : Bool := true) : Array String := Id.run do
  let names (ns : Array Name) : String :=
    if ns.isEmpty then "none" else ", ".intercalate (ns.toList.map toString)
  let sourceText := if r.sources.isEmpty then
      "the book declares no source key (`arta_book source KEY`), so every citation is external"
    else s!"the book's source key{if r.sources.size == 1 then "" else "s"}: {names r.sources}"
  let mut out := #[s!"arta-lean dev citations: {r.pfx}, {countOf r.modules.size "module"}, \
    {countOf r.theorems.size "theorem"}; {sourceText}"]
  let status (c : ClassReport) : String :=
    let uses := if c.nonstandard.isEmpty then "" else
      s!", whose proof uses {", ".intercalate (c.nonstandard.toList.map toString)}"
    match c.resolution with
    | .cycle steps => cycleWording c.cls steps
    | .residual #[] (some inst) =>
      let module := (c.bookDischarges.find? (·.inst == inst)).map (·.module)
      let place := module.map (s!", in {·}") |>.getD ", outside the book"
      if uses.isEmpty then s!"proved by {inst}{place}" else s!"discharged by {inst}{place}{uses}"
    | .residual left (some inst) => s!"discharged by {inst}{uses}, which rests on {names left}"
    | .residual _ none => if c.inBook then "not discharged" else "assumed"
  let inBook := r.classes.filter (·.inBook)
  let external := r.classes.filter (!·.inBook)
  out := out.push s!"in-book citations: {inBook.size}"
  for c in inBook do
    out := out.push s!"  {classText env c.cls}: {status c}"
  out := out.push s!"external citations: {external.size}"
  for c in external do
    let resting := r.restingOn c.cls
    let rests := if resting.isEmpty then "" else s!"; rested on by {names resting}"
    out := out.push s!"  {classText env c.cls}: {status c}{rests}"
  out := out.push "theorems: the cited hypotheses each states; those left once the book's \
    discharges apply, confirmed by instance synthesis"
  for t in r.theorems do
    let left := if t.residual.isEmpty then "none" else ", ".intercalate <| t.residual.toList.map
      fun cls => if t.cyclic.contains cls then s!"{cls} (a cycle)" else toString cls
    out := out.push s!"  {t.name}: cites {names t.cited}; rests on {left}"
  -- Book order, for a book that numbers its results or declares their counterparts.
  unless r.numbered == 0 && r.counterparts == 0 do
    let absent := if r.absent.isEmpty then "" else
      s!"; not in the book's environment, so no proof reaches them: {names r.absent}"
    out := out.push s!"book order: {countOf r.numbered "numbered result"}, \
      {countOf r.counterparts "library counterpart"} declared{absent}"
  for f in r.failures do
    out := out.push s!"error: {f}"
  if includeVerdict then
    out := out.push s!"arta-lean dev citations: {if r.failures.isEmpty then "passes" else "fails"}: {r.summary}"
  return out

end Arta.CitedCheck
