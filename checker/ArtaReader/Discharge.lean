import ArtaReader.Opaque
import ArtaReader.Assertions
import ArtaReader.JustificationNames
import ArtaReader.Modes
import ArtaReader.Numbering
import ArtaReader.IdentificationProof
import ArtaReader.ReaderInfo

/-!
# Discharging obligations

Every obligation a sentence carries is discharged here: by its justification if it has
one, otherwise as a draft, trying first the results the sentence cites and then the
stock oracle. A draft's success is a warning with a suggested justification; its
failure is an error showing the obligation, and the claim is admitted so that the rest
of the proof still checks. Where error recovery is off, as under `first` or
`fail_if_success`, the failure is thrown instead, so that it stays observable.
-/

namespace Arta

open Lean Meta Elab Tactic

/-- Offer, as a code action, `ref` followed by `justification` on its own line, indented
to `indent`. -/
def suggestJustification (ref : Syntax) (justification : String) (indent : Nat) :
    TacticM Unit := do
  let (some start, some stop) := (ref.getPos?, ref.getTailPos?) | return
  let text := String.Pos.Raw.extract (← getFileMap).source start stop
  TryThis.addSuggestion ref s!"{text}\n{"".pushn ' ' indent}:= {justification}" (origSpan? := ref)

/-- The source text of `stx` itself, without the whitespace and comments after it. A name
with no source, as a citation by number resolves to (`1.34` is `subspace_iff`), is the name
as a tactic writes it: `toString` would print it quoted, `` `subspace_iff ``, which parses as
no tactic, so that every closer built from it was silently skipped. -/
def sourceText (source : String) (stx : Syntax) : String :=
  match stx.getPos?, stx.getTailPos? with
  | some start, some stop => String.Pos.Raw.extract source start stop
  | _, _ => if stx.isIdent then stx.getId.toString else toString stx

/-- `set_option trace.arta.draft true` reports each closer a draft tries, and how it
ends. -/
initialize registerTraceClass `arta.draft

register_option arta.draftHeartbeats : Nat := {
  defValue := 0
  descr := "heartbeat budget, in thousands, for each closer a draft tries, which then tries \
    every closer in order; 0: the stock oracle and the citations in one search, within \
    arta.draftSearchHeartbeats"
}

register_option arta.draftLog : String := {
  defValue := ""
  descr := "directory to append each draft's outcome to, as JSON lines, admitting an obligation \
    no draft proves with a warning instead of reporting an error; empty: off"
}

register_option arta.draftDiagnose : Bool := {
  defValue := false
  descr := "with arta.draftLog, record why each candidate a prover proposed fails, running it \
    once more within the draft's budget: for measuring a prover, not for drafting"
}

register_option arta.draftCandidates : String := {
  defValue := ""
  descr := "a JSON file of candidate justifications that a prover outside Lean proposes, by \
    module (`Corpus.Axler.Ch3A`; a file with no module's name, by its absolute path) and then \
    by the claim's `line:column`, each a list of tactics a draft tries first, within its \
    budget; empty: none"
}

register_option arta.draftCandidatesOnly : Bool := {
  defValue := false
  descr := "with arta.draftCandidates, try only the candidates of an obligation that has \
    them, and admit every other obligation: a quick measure of a prover's candidates, not a draft"
}

/-- The file of candidates last read, with its contents. -/
private initialize candidatesRead : IO.Ref (Option (String × Json)) ← IO.mkRef none

/-- Group a proposed sequence on its fresh goal without confusing a bare tactic with a
ArtaReader part label. Retain the candidate's established budget classification, previously
computed from its parenthesized form, independently of the grouping used to execute it. -/
def candidateCloser (tactic : String) : Closer :=
  { tier := .result
    tactic := s!"focus\n  {tactic.replace "\n" "\n  "}"
    recorded := tactic
    budget? := kindBudget s!"({tactic.replace "\n" "\n "})" }

/-- The candidate justifications `arta.draftCandidates` proposes for the claim at
`position` in the current file, found under the file's module (`logKey`), as closers, each
sequence of tactics in a `focus` block. The file is read once; a missing or malformed file is an
error, not an empty list. -/
def candidateClosers (position : Position) : CoreM (List Closer) := do
  let path := arta.draftCandidates.get (← getOptions)
  if path.isEmpty then return []
  let json ← match ← candidatesRead.get with
    | some (read, json) => if read == path then pure json else load path
    | none => load path
  let file := (← logKey).toString
  let key := s!"{position.line}:{position.column}"
  let tactics : List String := match json.getObjVal? file >>= (·.getObjVal? key) with
    | .ok (.arr tactics) => tactics.toList.filterMap fun (t : Json) => t.getStr?.toOption
    | _ => []
  return tactics.map candidateCloser
where
  load (path : String) : CoreM Json := do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    candidatesRead.set (some (path, json))
    return json

/-- The first of `closers` that closes `goal` without a warning, with a proof `accept`
accepts of that closer; the goal is then left assigned. A closer that warns, as `grind [X]`
does when `X` is already a `grind` lemma, would put the warning into every artifact filled
from it. With a `budget`, in thousands of heartbeats, each closer runs within it, or within
its kind's budget (`kindBudget`) if that is smaller. -/
def firstAcceptedCloser (goal : MVarId) (closers : List Closer)
    (accept : Closer → Expr → TacticM Bool) (budget : Nat := 0) : TacticM (Option Closer) := do
  for closer in closers do
    let saved ← saveState
    let before := (← Core.getMessageLog).toList.length
    let attempt := firstCloser goal [closer]
    let bounded := if budget == 0 then attempt else
      withTheReader Core.Context
        ({ · with maxHeartbeats := min budget (closer.budget?.getD budget) * 1000 }) <|
        withCurrHeartbeats attempt
    let some _ ← bounded
      | trace[arta.draft] "{closer.tactic}: does not close"; continue
    if (← Core.getMessageLog).toList.drop before |>.any (·.severity == .warning) then
      trace[arta.draft] "{closer.tactic}: closes, but warns"
      saved.restore
      continue
    unless ← accept closer (← instantiateMVars (mkMVar goal)) do
      trace[arta.draft] "{closer.tactic}: closes, but its proof is not accepted"
      saved.restore
      continue
    trace[arta.draft] "{closer.tactic}: accepted"
    return some closer
  return none

/-- The closed subterms of `e`, at most `limit`: candidates for the arguments a citation
leaves to its reader, as "by 3.21" leaves the map `T` of the statement. -/
partial def closedSubterms (e : Expr) (limit : Nat := 40) : Array Expr := Id.run do
  let mut found : Array Expr := #[]
  let mut pending := [e]
  while !pending.isEmpty && found.size < limit do
    let e :: rest := pending | break
    pending := rest
    match e with
    | .app f a =>
      unless e.hasLooseBVars || found.contains e do found := found.push e
      pending := pending ++ [f, a]
    | .lam _ t b _ | .forallE _ t b _ => pending := pending ++ [t, b]
    | .mdata _ b => pending := pending ++ [b]
    | .fvar .. | .const .. =>
      unless found.contains e do found := found.push e
    | _ => pure ()
  return found

/--
Applications of the cited result `c` to arguments found here, at most `limit`: each
explicit argument filled by a local variable or a closed subterm of `statement` of its
type, the implicit ones left for Lean to infer. The textbook's "by 3.21" leaves exactly
these arguments to its reader.
-/
partial def instantiations (c statement : Expr) (limit : Nat := 6) (type? : Option Expr := none)
    (binders? : Option Nat := none) : MetaM (Array (Array (Option Name × Expr))) := do
  -- The most recently introduced variables first, then the statement's subterms; never a
  -- name a justification cannot write.
  let locals := (← getLCtx).foldl (init := #[]) fun found decl =>
    if decl.isImplementationDetail || decl.userName.hasMacroScopes then found
    else found.push decl.toExpr
  -- The parts of a fact that is a conjunction, as `v ∈ U` of "v ∈ U and −v ∈ W": the reader
  -- takes the part a citation needs.
  let parts ← locals.reverse.flatMapM fun x => do
    let type ← instantiateMVars (← inferType x)
    unless ← isProp type do return #[]
    return ((← statementParts type x).extract 1).map (·.2)
  let candidates := locals.reverse ++ parts ++ closedSubterms statement
  let results ← IO.mkRef (#[] : Array (Array (Option Name × Expr)))
  -- Whether an instance of `type` exists; a problem still waiting on arguments is not
  -- decided yet.
  let instanceFor? (type : Expr) : MetaM (Option (Option Expr)) := do
    let type ← instantiateMVars type
    if type.hasExprMVar then return some none
    try return (← synthInstance? type).map some catch _ => return none
  -- The waiting instances in order, each assigned once found, since a later one's type can
  -- mention an earlier one, as `Module R M` mentions `AddCommGroup M`; then the arguments.
  let finish (args : Array (Option Name × Expr)) (waiting : Array Expr) : MetaM Unit := do
    for pending in waiting do
      unless (← instantiateMVars pending).isMVar do continue
      let some (some inst) ← instanceFor? (← inferType pending) | return
      unless ← isDefEq pending inst do return
    unless args.isEmpty do results.modify (·.push args)
  -- `named`: an argument with a default came before, which Lean fills, so the arguments after
  -- it are written by name.
  -- `remaining`: how many more binders to fill, when `type?` is a form of the result whose
  -- conclusion is itself about every value, as `p → ∀ x, q`, whose `x` is not an argument.
  let rec go (type : Expr) (args : Array (Option Name × Expr)) (waiting : Array Expr)
      (named : Bool) (remaining : Option Nat := binders?) : MetaM Unit := do
    if (← results.get).size ≥ limit then return
    if remaining == some 0 then return ← finish args waiting
    let remaining := remaining.map (· - 1)
    match (← instantiateMVars type).consumeMData with
    | .forallE binder dom body bi =>
      -- An argument with a default, as "U is a subspace" or "the vectors are in U" proved
      -- `by inspection`, is left to Lean, which runs its default when the application is
      -- elaborated; the arguments after it are filled and written by name.
      if bi.isExplicit && (dom.isAppOfArity ``autoParam 2 || dom.isAppOfArity ``optParam 2) then
        if body.hasLooseBVars then return ← finish args waiting
        return ← go body args waiting (named := true) remaining
      if bi.isExplicit then
        -- A type, a function, or an instance is offered only where one is expected: an
        -- argument whose type is left to inference, as `x : ?M`, would otherwise take
        -- anything in scope.
        let expected ← whnfR (← instantiateMVars dom)
        for candidate in candidates do
          let candidateType ← whnfR (← inferType candidate)
          if !expected.isSort && candidateType.isSort then continue
          if !expected.isForall && candidateType.isForall then continue
          if (← isClass? candidateType).isSome then continue
          let saved ← saveState
          if ← isDefEq (← inferType candidate) dom then
            go (body.instantiate1 candidate)
              (args.push (if named then some binder else none, candidate)) waiting named remaining
          saved.restore
      else if bi.isInstImplicit then
        -- An instance that cannot exist ends this branch at once; one that waits on later
        -- arguments is checked once they are filled.
        match ← instanceFor? dom with
        | some (some inst) => go (body.instantiate1 inst) args waiting named remaining
        | some none =>
          let pending ← mkFreshExprMVar dom
          go (body.instantiate1 pending) args (waiting.push pending) named remaining
        | none => return
      else
        go (body.instantiate1 (← mkFreshExprMVar dom)) args waiting named remaining
    | _ => finish args waiting
  go (← match type? with | some type => pure type | none => inferType c) #[] #[] false
  results.get

/-- A closer that unfolds the definition of the claim's concept, where a book in scope
defines it, and then inspects: "U is a vector space and hence is a subspace" (1.34) is the
definition of subspace, which a reader applies at a glance. -/
def definitionClosers (claim : Expr) : MetaM (List Closer) := do
  let some c := (← instantiateMVars claim).consumeMData.getAppFn.constName? | return []
  unless Prerequisites.inBookNamespace (← getEnv) c do return []
  let .defnInfo _ ← getConstInfo c | return []
  return [{ tier := .tactic, tactic := s!"(unfold {c}; inspection)" }]

/-- Closers that prove a claim about every value by cases, the value equal to one in hand or
not, as a reader does with "vₖ is in it, and so is every other vector": one closer for each
variable of the claim's type in context. -/
def caseClosers (claim : Expr) : MetaM (List Closer) := do
  let .forallE _ α _ _ := (← whnfR (← instantiateMVars claim)) | return []
  if ← isProp α then return []
  let mut found := #[]
  for decl in (← getLCtx) do
    if decl.isImplementationDetail || decl.userName.hasMacroScopes then continue
    if ← isProp decl.type then continue
    unless ((← getLCtx).findFromUserName? decl.userName).map (·.fvarId) == some decl.fvarId do
      continue
    unless ← withNewMCtxDepth (isDefEq decl.type α) do continue
    let tactic := s!"(intro x; rcases eq_or_ne x {decl.userName} with rfl | h <;> inspection)"
    found := found.push { tier := .tactic, tactic }
  return found.toList

/-- Closers that fold the claim back into a notion of the book: where the claim is the right
side of an evident equation, as "∃ a, x = a₁v₁ + ⋯ + aₙvₙ" is of `mem_span` (x is in the span
of v), it is rewritten into the left side and inspected, as a reader recognizes the
definition of span in "because v₁, …, vₙ spans V, there exist a₁, …, aₙ such that …". -/
def foldingClosers (claim : Expr) : MetaM (List Closer) := do
  let some background ← Grind.getExtension? `evident | return []
  let theorems := (background.getState (← getEnv)).ematch
  let claim ← instantiateMVars claim
  let mut found := #[]
  for origin in theorems.getOrigins do
    let .decl name .. := origin | continue
    unless (theorems.find origin).any (·.kind matches .eqLhs _) do continue
    let saved ← saveState
    let fits ← try
        let type ← instantiateForall (← inferType (← mkConstWithFreshMVarLevels name)) #[]
        let (_, _, conclusion) ← forallMetaTelescopeReducing type
        -- An equation or an equivalence, as `mem_span` is: x ∈ span v ↔ ∃ a, x = ∑ aₖvₖ.
        let rhs? := (conclusion.eq?.map (·.2.2)) <|> (conclusion.iff?.map (·.2))
        match rhs? with
        -- A right side that is a metavariable applied fits everything and folds nothing.
        | some rhs =>
          if (← instantiateMVars rhs).getAppFn.isMVar then pure false
          else withReducible (isDefEq rhs claim)
        | none => pure false
      catch _ => pure false
    saved.restore
    if fits then found := found.push name
  return found.toList.map fun name =>
    { tier := .tactic, tactic := s!"(rw [← {name}]; inspection)" }

/-- An argument as a justification writes it: a fact whose name a later fact has taken, as
`this` after "Note …", by its statement (`‹0 = v + -v›`), and a part of a fact as its
projection. -/
partial def writtenArgument (a : Expr) : MetaM String := do
  match a.consumeMData with
  | .fvar id =>
    let decl ← id.getDecl
    -- A name no source can write, as ArtaReader's generated `hx✝`, is written by its statement.
    if !decl.userName.hasMacroScopes &&
        ((← getLCtx).findFromUserName? decl.userName).map (·.fvarId) == some id then
      return s!"({← ppExpr a})"
    return s!"‹{← ppExpr (← instantiateMVars decl.type)}›"
  | e =>
    if e.isAppOfArity ``And.left 3 then return s!"{← writtenArgument e.appArg!}.1"
    if e.isAppOfArity ``And.right 3 then return s!"{← writtenArgument e.appArg!}.2"
    return s!"({← ppExpr e})"

/-- The latest fact of the argument, as a justification writes it: its name, or its
statement (`‹p›`) where a later fact has taken the name. -/
def latestFact? : MetaM (Option String) := do
  for decl in (← getLCtx).decls.toArray.reverse do
    let some decl := decl | continue
    if decl.isImplementationDetail || decl.userName.hasMacroScopes then continue
    unless ← isProp decl.type do continue
    if ((← getLCtx).findFromUserName? decl.userName).map (·.fvarId) == some decl.fvarId then
      return some (← ppExpr decl.toExpr).pretty
    return some (← writtenArgument decl.toExpr)
  return none

/-- The applications of the cited results to arguments found in `statement`, here, as
source text. -/
def citedApplications (cited : Array Syntax) (statement : Expr) : TacticM (Array String) := do
  let source := (← getFileMap).source
  let mut found := #[]
  for c in cited do
    let saved ← saveState
    let applications ← try
        -- A cited result is taken as its constant, whose binders `instantiations` walks:
        -- elaborated alone, a name like `dim_le` is eta-expanded over its explicit `F`, and
        -- `[Field F]` cannot be found for the bound variable.
        let global? ← if c.isIdent && ((← getLCtx).findFromUserName? c.getId).isNone then
            try some <$> realizeGlobalConstNoOverload c catch _ => pure none
          else pure none
        let result ← instantiateMVars (← match global? with
          | some name => mkConstWithFreshMVarLevels name
          | none => Term.withoutErrToSorry (Term.elabTerm c none))
        let direct := (← instantiations result statement).map ((·, none))
        -- A cited equivalence is also applied in either direction to a fact of the argument,
        -- as 3.4's "because each element of V can be uniquely written" applies 2.28 forward
        -- to "v₁, …, vₙ is a basis of V"; the fact fixes what the equivalence alone leaves
        -- open, as the field of 2.28's vector space.
        let directions ← forallTelescopeReducing (← inferType result) fun xs conclusion => do
          let some (lhs, rhs) := conclusion.iff? | return #[]
          return #[("mp", ← mkForallFVars xs (← mkArrow lhs rhs), xs.size + 1),
            ("mpr", ← mkForallFVars xs (← mkArrow rhs lhs), xs.size + 1)]
        let directed ← directions.flatMapM fun (direction, type, binders) => do
          return (← instantiations result statement (type? := some type) (binders? := some binders)).map
            ((·, some direction))
        pure (direct ++ directed)
      catch _ => pure #[]
    saved.restore
    let written := sourceText source c
    for (args, direction?) in applications do
      let printed ← args.mapM fun (name?, a) => do
        let written ← writtenArgument a
        return match name? with
          | some name => s!"({name} := {written})"
          | none => written
      found := found.push <| match direction? with
        | none => s!"{written} {" ".intercalate printed.toList}"
        | some direction =>
          let head := if printed.size ≤ 1 then written
            else s!"{written} {" ".intercalate printed.pop.toList}"
          s!"({head}).{direction} {printed.back!}"
  return found

/--
Introduce the binders of `statement`, under names a justification can write (a binder's own
name, or `h₁`, `h₂`, … for an anonymous hypothesis), and continue with its conclusion and
the names chosen.
-/
partial def introNamed {α : Type} (statement : Expr) (k : Expr → Array Name → TacticM α)
    (names : Array Name := #[]) : TacticM α := do
  match (← whnfR statement).consumeMData with
  | .forallE n dom body bi =>
    let name := if n.hasMacroScopes || n.isAnonymous then
      Name.mkSimple s!"h{names.size + 1}" else n
    withLocalDecl name bi dom fun x => introNamed (body.instantiate1 x) k (names.push name)
  | e => k e names

/-- Closers that apply each cited result to arguments found in `goal`, in the forms the
citation closers use: with the goal as stated, and with its binders introduced, so that
a citation inside "for every u ∈ U, …" can take `u`. -/
def instantiatedClosers (goal : MVarId) (cited : Array Syntax) : TacticM (List Closer) :=
  goal.withContext do
    let finish (app : String) : Array String := #[s!"exact {app}", s!"(have := {app}; omega)",
      s!"(have := {app}; linarith)", s!"(have := {app}; inspection)"]
    let statement ← instantiateMVars (← goal.getType)
    let direct := (← citedApplications cited statement).flatMap finish
    let underBinders ← introNamed statement fun conclusion names => do
      if names.isEmpty then return #[]
      let intro := s!"intro {" ".intercalate (names.map toString).toList}"
      return (← citedApplications cited conclusion).flatMap fun app =>
        (finish app).map fun tactic => s!"({intro}; {tactic})"
    return (direct ++ underBinders).toList.map fun tactic => { tier := .result, tactic, cites := true }

/-- The closers that read a sentence's obligation as a reader does beyond the portfolio:
inspection of the latest fact alone, as a reader checks "Hence p" against it;
the claim's concept unfolded, folded, or split into cases. -/
def readingClosers (claim : Expr) : TacticM (List Closer) := do
  let focused := (← latestFact?).toList.map fun fact =>
    { tier := .tactic, tactic := s!"inspection of {fact}" }
  return focused ++ (← definitionClosers claim) ++ (← foldingClosers claim) ++
    (← caseClosers claim)

/-- The closers that apply the results a sentence cites (`citations`). -/
def citingClosers (goal : MVarId) (citations : Array Syntax) : TacticM (List Closer) := do
  let source := (← getFileMap).source
  return citationClosers (citations.map (sourceText source)).toList ++
    (← instantiatedClosers goal citations)

/-- Why the candidate `closer` does or does not prove `goal` within `budget` thousand heartbeats,
for the draft log: `closed`, or the first reason it fails, in the order the draft loop checks
them: it does not parse, raises an error, runs out of heartbeats, leaves goals, completes its
proof with `sorry`, logs an error or a warning, uses what the book does not permit, or proves
the claim without meeting what its sentence asserts. Leaves no trace. -/
def diagnoseCandidate (goal : MVarId) (closer : Closer) (accept : Closer → Expr → TacticM Bool)
    (budget : Nat) : TacticM String := do
  let clip (text : String) : String := (text.replace "\n" " ").take 400 |>.toString
  let some tactic ← parseTactic closer.tactic
    | return match Parser.runParserCategory (← getEnv) `tactic closer.tactic with
        | .error e => s!"parse: {clip e}"
        | .ok _ => "parse"
  let saved ← saveState
  let before := (← Core.getMessageLog).toList.length
  let attempt : TacticM String := withEnableInfoTree false do
    let remaining ← Term.withoutErrToSorry <| Tactic.run goal <| withoutRecover <|
      evalTactic tactic
    unless remaining.isEmpty do return s!"goals remain: {remaining.length}"
    let proof ← instantiateMVars (mkMVar goal)
    if proof.hasSorry then return "sorry"
    let logged := (← Core.getMessageLog).toList.drop before
    if let some e := logged.find? (·.severity == .error) then
      return s!"logged error: {clip (← e.data.toString)}"
    if let some w := logged.find? (·.severity == .warning) then
      return s!"warns: {clip (← w.data.toString)}"
    let unpermitted ← Prerequisites.unpermitted proof
    unless unpermitted.isEmpty do return s!"unpermitted: {unpermitted.toList}"
    unless ← accept closer proof do return "not accepted"
    return "closed"
  let outcome ← tryCatchRuntimeEx
    (withTheReader Core.Context
      ({ · with maxHeartbeats := min budget (closer.budget?.getD budget) * 1000 }) <|
      withCurrHeartbeats attempt)
    fun e => do
      if e.isMaxHeartbeat then return "timeout"
      return s!"error: {clip (← e.toMessageData.toString)}"
  saved.restore
  return outcome

/-- An obligation discharged without a justification: where its sentence is, and the
justification a draft found for it, if one did. -/
structure UnjustifiedObligation where
  position? : Option String.Pos.Raw
  draft? : Option String
  deriving Inhabited

/-- The obligations discharged without a justification, drafted or admitted, once `arta
check` has set it to `some #[]`; `none`, as in a build or the editor, records nothing. It is
process state, not a message or an option, so that nothing the file does with messages or
options, as `#guard_msgs` swallowing a draft's warning, hides an obligation from `arta-lean check`.
It is not restored when elaboration backtracks: an obligation drafted in an attempt that is then
abandoned still counts, which can only make `arta-lean check` stricter. -/
initialize unjustifiedObligations : IO.Ref (Option (Array UnjustifiedObligation)) ← IO.mkRef none

/-- Record, where `arta-lean check` asks for it, that the obligation of the sentence `ref` is
discharged without a justification, by the draft `draft?` if one was found. -/
def recordUnjustified (ref : Syntax) (draft? : Option String := none) : CoreM Unit := do
  let position? := ref.getPos? <|> (← getRef).getPos?
  unjustifiedObligations.modify (·.map (·.push { position?, draft? }))

/-- Prove `claim` for an unjustified sentence, as a draft. The draft must satisfy what a
written justification must: if the link cites results, its proof uses one. `hints` are
results the whole sentence cites, which the draft tries without having to use; a draft's
proof must meet `requirement`.

With `arta.draftHeartbeats` set, a draft tries every closer, each within that budget, so
that whether a draft is found depends on heartbeats and not on time: the results the sentence
cites first, as an unbounded draft does, since the author named them, then the portfolio and a
reader's moves. Candidates a prover outside Lean proposes
(`arta.draftCandidates`) are tried first, or alone with `arta.draftCandidatesOnly`, which
admits the obligations they do not cover. With `arta.draftLog` set, each draft's outcome
is recorded there with the obligation, for drafting that continues outside Lean, and an
obligation no draft proves is admitted. -/
def draft (ref : Syntax) (claim : Expr) (cited : Array Syntax) (indent : Nat)
    (hints : Array Syntax := #[]) (requirement : Expr → TacticM Bool := fun _ => pure true)
    (found? : Option (Expr × String) := none) : TacticM Expr := do
  let goal := (← mkFreshExprMVar claim).mvarId!
  let source := (← getFileMap).source
  let shown ← if (arta.draftLog.get (← getOptions)).isEmpty then pure "" else
    pure (toString (← ppGoal goal))
  let start ← IO.getNumHeartbeats
  -- A link that cites results is proved with one of them, and a closer that applies the
  -- sentence's citations counts only if its proof uses one: given
  -- `aesop (add safe apply X)`, `aesop` may close the goal without `X`.
  let accept (closer : Closer) (proof : Expr) : TacticM Bool := do
    if (← unusedCitation? proof cited).isSome then return false
    if closer.cites then
      unless ← usesCitation proof (cited ++ hints) do return false
    requirement proof
  let position := (← getFileMap).toPosition (ref.getPos?.getD 0)
  let candidates ← candidateClosers position
  let conventions : List Closer := if (Identification.active.getState (← getEnv)).isEmpty then []
    else [{ tier := .tactic, tactic := "identification" }]
  let budget := arta.draftHeartbeats.get (← getOptions)
  let log := arta.draftLog.get (← getOptions)
  if budget != 0 && !log.isEmpty && arta.draftDiagnose.get (← getOptions) then
    for candidate in candidates do
      let outcome ← diagnoseCandidate goal candidate accept budget
      appendRecord (log ++ "/candidates") [("line", toJson position.line),
        ("column", toJson position.column), ("tactic", toJson candidate.recorded),
        ("outcome", toJson outcome)]
  -- Measuring a prover: its candidates alone, every other obligation admitted.
  if arta.draftCandidatesOnly.get (← getOptions) then
    if candidates.isEmpty then return ← mkSorry claim (synthetic := false)
    if let some closer ← firstAcceptedCloser goal candidates accept budget then
      return ← drafted goal closer shown start
    return ← failed goal shown start
  -- A proof the sentence's own form found, as `By X, it suffices` applies `X` backward, with the
  -- justification that writes it: the draft, if it is accepted.
  if let some (proof, text) := found? then
    let closer : Closer := { tier := .tactic, tactic := text, cites := true }
    if ← accept closer proof then
      goal.assign proof
      return ← drafted goal closer shown start
  if budget != 0 then
    let closers := candidates ++ conventions ++ (← citingClosers goal (cited ++ hints)) ++
      portfolio ++ (← readingClosers claim)
    if let some closer ← firstAcceptedCloser goal closers accept budget then
      return ← drafted goal closer shown start
    return ← failed goal shown start
  let citing := citationClosers ((cited ++ hints).map (sourceText source)).toList
  -- The whole search within one budget of its own (`withDraftBudget`).
  let found ← draftSearch do
    if let some closer ← firstAcceptedCloser goal (candidates ++ conventions ++ citing ++ stockOracle) accept then
      return some closer
    -- Then the cited results applied to arguments the statement supplies.
    firstAcceptedCloser goal (← instantiatedClosers goal (cited ++ hints)) accept
  match found with
  | some closer => drafted goal closer shown start
  | none => failed goal shown start
where
  /-- The justification a closer gives; one of several lines puts each on its own line, under
  the `:=` that begins it at `indent`. -/
  justificationOf (closer : Closer) : String :=
    if closer.tier == .inspection then "by inspection"
    else if closer.recorded.contains '\n' then
      "by" ++ String.join ((closer.recorded.splitOn "\n").map fun line =>
        "\n" ++ "".pushn ' ' (indent + 2) ++ line)
    else s!"by {closer.recorded}"
  /-- Record a draft's outcome in `arta.draftLog`, if set: where the claim is and its text,
  where its justification goes (after `end`, on its own line at `indent`, as the suggestion
  places it), the obligation, the results cited, the justification found, if any, and the
  heartbeats spent finding it. -/
  record (justification : Option String) (shown : String) (start : Nat) : TacticM Unit := do
    let directory := arta.draftLog.get (← getOptions)
    if directory.isEmpty then return
    let source := (← getFileMap).source
    let position := (← getFileMap).toPosition (ref.getPos?.getD 0)
    let finish := (← getFileMap).toPosition (ref.getTailPos?.getD 0)
    appendRecord directory [("line", toJson position.line), ("column", toJson position.column),
      ("endLine", toJson finish.line), ("endColumn", toJson finish.column),
      ("indent", toJson indent),
      ("claim", toJson (sourceText source ref)),
      ("cited", toJson (cited.map (sourceText source))),
      ("hints", toJson (hints.map (sourceText source))),
      ("goal", toJson shown), ("justification", toJson justification),
      ("heartbeats", toJson (((← IO.getNumHeartbeats) - start) / 1000))]
  /-- Report a draft that `closer` found. -/
  drafted (goal : MVarId) (closer : Closer) (shown : String) (start : Nat) : TacticM Expr := do
    let justification := justificationOf closer
    record (some justification) shown start
    recordUnjustified ref justification
    logWarningAt ref m!"unjustified sentence; `{justification}` proves it"
    suggestJustification ref justification indent
    instantiateMVars (mkMVar goal)
  /-- Report that no draft was found, admitting the claim where error recovery is on or the
  outcome is recorded for drafting outside Lean. -/
  failed (goal : MVarId) (shown : String) (start : Nat) : TacticM Expr := do
    record none shown start
    let message := if cited.isEmpty then
        m!"unjustified sentence that no draft proves; justify it \
          with `:=`. Obligation:{indentD (MessageData.ofGoal goal)}"
      else
        m!"unjustified sentence that no draft using its citations proves; justify it with \
          `:=`. Obligation:{indentD (MessageData.ofGoal goal)}"
    if !(arta.draftLog.get (← getOptions)).isEmpty then
      logWarningAt ref message
      return ← mkSorry claim (synthetic := true)
    unless (← read).recover do throwErrorAt ref message
    reportFailure ref message
    mkSorry claim (synthetic := true)

/--
A sentence asserts something false about the argument: a transition word's claim fails
its check, or a justification ignores what the sentence cites. That makes the text
false, so it is an error, thrown where recovery is off so that it stays observable.
-/
def assertionFails (ref : Syntax) (message : MessageData) : TacticM Unit := do
  unless (← read).recover do throwErrorAt ref message
  reportFailure ref message

/-- Whether `proof` meets `assertion`, what a sentence asserts of its proof, run without error
recovery so that a failure throws, and leaving no trace. -/
def meets (assertion : Expr → TacticM Unit) (proof : Expr) : TacticM Bool := do
  let saved ← saveState
  let met ← try
      withoutRecover (assertion proof)
      pure true
    catch _ => pure false
  saved.restore
  return met

/-- `justification` elaborated as a proof of `claim`, its errors reported where it is, not at
its sentence. Where Lean stops at an instance it cannot find, `typeclass instance problem is
stuck AddCommMonoid ?m`, because the justification's type does not match the claim, the
mismatch is reported instead, found by comparing the types before the instances, as Lean's
`calc` reports it. -/
def elabJustification (justification : Syntax) (claim : Expr) : TacticM Expr :=
  withRef justification <| withCheckedConstructorArguments justification do
  let saved ← saveState
  try
    return ← elabTermEnsuringType justification claim
  catch e =>
    -- A `catch` here undoes what the attempt reported, so a failure is elaborated once more
    -- outside one, after the mismatch, if there is one, is reported.
    if (← e.toMessageData.toString).startsWith "typeclass instance problem is stuck" then
      discard <| elabTermEnsuringType justification claim (mayPostpone := true)
      saved.restore
    elabTermEnsuringType justification claim

/--
Prove the obligation `claim`: by its justification if it has one, otherwise as a draft.
The claim must be fully determined, or a justification could assign part of it and
change what a later sentence means. A justification that ignores every result the
link cites is an error: the sentence says it uses them. `hints` are results the whole
sentence cites, as in `By X, a = b = c`; drafts try them, and the sentence checks that
some link uses them. A draft must also meet `requirement`, what the sentence asserts of the
link's proof beyond proving it, as "Hence" that it uses the latest fact. With
`arta.admitObligations` set, the obligation is admitted; in a module whose phase is
`statements`, it is admitted if it has no justification, and a justification it has is checked.
An obligation drafted or admitted rather than justified is recorded for
`arta-lean check` (`unjustifiedObligations`), which fails it.
-/
def discharge (ref : Syntax) (claim : Expr) (cited : Array Syntax)
    (justification? : Option Syntax) (indent : Nat) (hints : Array Syntax := #[])
    (requirement : Expr → TacticM Bool := fun _ => pure true)
    (found? : Option (Expr × String) := none) : TacticM Expr := do
  let claim ← instantiateMVars claim
  if claim.hasExprMVar then
    throwErrorAt ref "the claim is not fully determined:{indentExpr claim}"
  -- A result cited by its number, as "by 3.21", is the result the book so numbers.
  let origins ← resolveCitationOrigins cited fun item => Numbering.resolveCitations #[item]
  let cited := origins.map (·.resolved)
  let hints ← Numbering.resolveCitations hints
  -- Common reasons retain their source provenance at MoveReasons.resolvedCited. Record
  -- only this obligation's own citations here; resolved hints cannot recover that spelling.
  recordCitationOrigins ref origins (← getMainTarget)
  let admitted ← obligationsAdmitted
  if arta.admitObligations.get (← getOptions) then
    recordUnjustified ref
    return ← mkSorry claim (synthetic := false)
  match justification? with
  | none =>
    -- Recorded before drafting, so that it counts however the draft ends: found, failed, or
    -- thrown.
    recordUnjustified ref
    if admitted then return ← mkSorry claim (synthetic := false)
    draft ref claim cited indent hints requirement found?
  | some justification =>
    -- Classical reasoning is a textbook's default: a justification may decide any
    -- proposition, as after Lean's `classical`, its own instances taking precedence.
    -- Inside a book, judged as `Prerequisites.judgeJustification` says: its proof is judged
    -- against what the book's imports provide, and the tactics that apply tagged lemmas are
    -- confined to the core's, the chunks' and their theories' rules.
    -- It is elaborated in the context a justification sees, its implicit names the record's
    -- (`ArtaReader/JustificationNames.lean`).
    let (proof, unpermitted) ← Prerequisites.judgeJustification justification claim
      (Lean.Elab.Tactic.classical do
        let (proof, refused) ← Hygiene.inJustificationContext justification
          (elabJustification justification claim)
        for (ref, why) in refused do assertionFails ref why
        pure proof)
    let proof ← instantiateMVars proof
    if let some c ← unusedCitation? proof cited #[justification] then
      assertionFails justification (unusedCitationMessage c cited)
    -- The hypothesis of an induction an inner one hides, used where the sentence does not name it.
    if let some why ← Hygiene.hiddenUseIn? proof (cited ++ hints) then
      assertionFails justification why
    unless unpermitted.isEmpty do
      assertionFails justification
        (← Prerequisites.unpermittedMessage "the justification" unpermitted)
    return proof

end Arta
