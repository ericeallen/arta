import ArtaReader.Collect

/-!
# Scopes: the layout agrees with the goals

Every form that opens a scope (`Let`, `Choose`, `Suppose` in all its modes, a case, a claim, an
induction) indents its scope, except that a scope which runs to the end of its enclosing block,
with no sibling, stays flat. Siblings are the scopes that prove the goals of one split, and are
indented alike: the two directions of an iff, the cases of an induction, the implications of a
TFAE, the steps of a process, and a case supposition with the argument that settled the other
case. Define and Take open no scope. The rule holds of
the source as of the page, so the layout shows where every scope ends:
an indented scope ends with its indentation, a flat one with its block, and every block proves
exactly one goal.

The reader reads a scope's block with its opener as a `scopedSentence` (`ArtaReader/Sentence.lean`).
Here the elaborator runs it: the opener, then the block focused on the opener's goal, so that no
sentence of the block can silently act on another goal (`elabScopedSentence`). Around every
sentence of a proof, `trackSentence` follows the goals: which goal each scope proves, where that
goal is proved, and which goals a split made together. From these it computes each scope, and
checks that the layout agrees, refusing with a message that names the scope as written and as
computed:
- a sentence indented into a scope whose goal is proved (`elabScopedSentence`);
- a flat scope with a sibling;
- a flat scope whose goal is proved before the end of its block;
- an indented scope that runs to the end of its block with no sibling;
- a block that ends with its goal unproved.

Indented means deeper than the opening sentence: ArtaReader checks nesting, not the number of spaces.
Headings and part labels delimit their blocks as before, and a claim and a case always take their
block. A text not yet respelled to the rule says `set_option arta.scopes "off"`; the scopes are
computed all the same, and can be exported (`arta.scopes.export`) to show where the rule puts
each sentence. The page does not read them: rendering is shallow, and the page's indentation is
the source's.
-/

namespace Arta.Scopes

open Lean Elab Tactic Meta

register_option arta.scopes : String := {
  defValue := "error"
  descr := "the scope-indentation rule: error, the \
    default, or off for a text not yet respelled to it"
}

register_option arta.scopes.export : Bool := {
  defValue := false
  descr := "record each proof's computed scopes, for inspection (`scripts/render/ParseTrees.lean \
    --scopes`)"
}

/-- Whether the layout is checked against the scopes (`arta.scopes` is not `off`). -/
def checking (options : Options) : Bool :=
  arta.scopes.get options != "off"

/-- Why a scope has a sibling, which the rule indents with it. -/
inductive Sibling where
  /-- None: the scope is flat exactly when it runs to the end of its block. -/
  | none
  /-- It proves one of the goals the split `sentence` made: `Conversely, suppose q` after
  `First suppose p`, a step after its process. -/
  | of (sentence : Syntax)
  /-- It is a split itself, its own goal one of those it made: `First suppose p`. -/
  | split
  /-- It supposes a case, the other settled by the argument before it: `Now suppose ℓ ≥ 1`. -/
  | otherCase
  deriving Inhabited

/-- Whether there is a sibling. -/
def Sibling.exists : Sibling → Bool
  | .none => false
  | _ => true

/-- A sentence of a proof, as the elaborator met it, and the scope it opens, if it opens one. -/
structure Traced where
  sentence : Syntax
  pos : String.Pos.Raw
  line : Nat
  column : Nat
  /-- The goal its scope proves, for a sentence that opens a scope with a body. -/
  body? : Option MVarId := none
  /-- Whether its scope is the block indented beneath it. -/
  indented : Bool := false
  sibling : Sibling := .none
  /-- The index of the first sentence after its scope, once that is known. -/
  closedAt? : Option Nat := none
  /-- Whether its layout has been refused, so that it is refused once. -/
  refused : Bool := false
  /-- Whether it begins a part of a result, `(b) …` or `To prove (b), …`: a label, not
  indentation, delimits a part's block. -/
  beginsPart : Bool := false
  /-- The index of the sentence that began the part it is in, at its column, if it is in one. -/
  part? : Option Nat := none
  deriving Inhabited

/-- What the proof being elaborated has met so far. -/
structure State where
  /-- The goal the proof's first sentence met, by which a later sentence knows the record is its
  own proof's: another declaration's goals are gone. -/
  root? : Option MVarId := none
  traced : Array Traced := #[]
  /-- The flat scopes open, by their indices in `traced`, innermost last. -/
  opened : Array Nat := #[]
  /-- The goals that splits made, each with the index of its split in `traced`, and how many goals
  that split made. -/
  splits : Array (MVarId × Nat) := #[]
  /-- The opener a scoped sentence is elaborating, whose block follows it. -/
  blockOpener? : Option String.Pos.Raw := none
  deriving Inhabited

/-- The record of the proof being elaborated. -/
initialize state : ProofLocal State ← ProofLocal.register {}

/-! ## Reading the layout -/

/-- Run `fn`, a parser function that only reads, over the file being elaborated from `start`:
what it leaves is its answer, its position, and whether it signalled one by an error. -/
def readFile (start : String.Pos.Raw) (fn : Parser.ParserFn) : CoreM Parser.ParserState := do
  let env ← getEnv
  let input ← Blocks.fileInput (← getFileMap).source.rawEndPos
  return fn.run input { env, options := ← getOptions } (Parser.getTokenTable env)
    ((Parser.mkParserState input.inputString).setPos start)

/-- Whether a line of code after the line of `start`, before `stop`, begins left of `column`:
whether a block at `column` that holds `start` ends before `stop`. -/
def endsBlockBetween (start stop : String.Pos.Raw) (column : Nat) : CoreM Bool := do
  let s ← readFile start fun c s =>
    let lines := Layout.linesAfter c s start stop (·.column < column)
    if lines.any (·.column < column) then s.mkError "a block's end" else s
  return s.hasError

/-- Where the code after `stop` begins, and its column; none at the end of the file. -/
def nextCode (stop : String.Pos.Raw) : CoreM (Option (String.Pos.Raw × Nat)) := do
  let s ← readFile stop fun c s => Parser.whitespace c s
  let fileMap ← getFileMap
  if s.pos ≥ fileMap.source.rawEndPos then return none
  return some (s.pos, (fileMap.toPosition s.pos).column)

/-- The line of `pos`. -/
def lineOf (pos : String.Pos.Raw) : CoreM Nat :=
  return ((← getFileMap).toPosition pos).line

/-- The last line of code of the block at `column` that holds `start`: that of the last line of
code after `start` before the first one left of `column`, or `start`'s own. -/
def blockLastLine (start : String.Pos.Raw) (column : Nat) : CoreM Nat := do
  let s ← readFile start fun c s =>
    let lines := Layout.linesAfter c s start c.endPos (·.column < column)
    -- The answer is where the block's last line of code begins.
    s.setPos (((lines.filter (·.column ≥ column)).back?.map (·.begins)).getD start)
  lineOf s.pos

/-- Whether `later`, a sentence beginning its line, is in the block of `earlier`'s: at its column,
with no line of code between them left of it. -/
def sameBlock (earlier later : Traced) : CoreM Bool := do
  if later.column != earlier.column then return false
  return !(← endsBlockBetween earlier.pos later.pos earlier.column)

/-- The words of a sentence's first line, as a message quotes it. -/
def quoted (stx : Syntax) : String :=
  let text := (stx.getSubstring?.map (·.toString)).getD ""
  (text.splitOn "\n").head!.trimAscii.toString

/-- The line on which `stx` ends, its justification's included. -/
def lastLineOf (stx : Syntax) : CoreM Nat := do
  match stx.getTailPos? with
  | some stop => lineOf stop
  | none => lineOf (stx.getPos?.getD 0)

/-- `from–to`, or `from` alone. -/
def linesText (first last : Nat) : String :=
  if last ≤ first then s!"line {first}" else s!"lines {first}–{last}"

/-! ## The goals -/

/-- Whether `goal` is proved: assigned, and no goal is left open in what it was assigned, as the
goals of a scope's sentences are. -/
def proved (goal : MVarId) : MetaM Bool := do
  unless (← goal.isAssigned) || (← goal.isDelayedAssigned) do return false
  let open_ ← (← getMVars (mkMVar goal)).anyM fun m => do
    if (← m.isAssigned) || (← m.isDelayedAssigned) then return false
    return (← m.getKind).isSyntheticOpaque
  return !open_

/-- Whether the sentence that acted on `goal` supposed a case, the other case settled by what
precedes it: `Rule.cases` (`Arta.supposeCase`). -/
def supposedCase (goal : MVarId) : MetaM Bool := do
  let some value ← getExprMVarAssignment? goal | return false
  return value.consumeMData.isAppOf ``Rule.cases

/-- Whether the sentence `stx` begins a part of a result: `(b) S`, `(closed under addition) S`, or
`To prove (b), S`. Labels delimit the parts' blocks, as headings delimit theirs. -/
def beginsPartOf (env : Environment) (stx : Syntax) : Bool :=
  stx.isOfKind ``wordPartSentence ||
    (stx.isOfKind ``partSentence && isPartLabelIn env stx[1]) ||
    (stx.isOfKind ``toSentence && aimOf env stx[1] matches .part _)

/-- Whether `stx` begins its line: a sentence of a proof's block, not one a form holds, as "To
prove that p, S" holds `S`. -/
def beginsLine (stx : Syntax) : CoreM Bool := do
  let some pos := stx.getPos? | return false
  return (Blocks.lineOpening (← getFileMap) pos).1 == pos

/-! ## The export -/

/-- The scope a sentence opens, as computed: whether the rule indents it, and where the first
sentence after it begins, none if it runs to the end of the proof. -/
structure ComputedScope where
  indents : Bool
  stop? : Option String.Pos.Raw
  deriving Inhabited

/-- A sentence's computed level, for the renderer: how many scopes that indent hold it, and the
scope it opens, if it opens one. -/
structure Level where
  pos : String.Pos.Raw
  line : Nat
  depth : Nat
  scope? : Option ComputedScope := none
  deriving Inhabited

/-- A level as the renderer reads it: `{"pos": byte, "line": n, "depth": d}`, with
`"scope": {"indents": b, "stop": byte or null}` for a sentence that opens one. -/
def Level.toJson (level : Level) : Json :=
  let scope := match level.scope? with
    | some scope => [("scope", Json.mkObj [("indents", Lean.toJson scope.indents),
        ("stop", match scope.stop? with
          | some stop => Lean.toJson stop.byteIdx
          | none => Json.null)])]
    | none => []
  Json.mkObj ([("pos", Lean.toJson level.pos.byteIdx), ("line", Lean.toJson level.line),
    ("depth", Lean.toJson level.depth)] ++ scope)

/-- Whether the scope `i` opens runs to the end of its block: no sentence after its scope is in
its block, by the columns the record gives. -/
def runsToEnd (traced : Array Traced) (i stop : Nat) : Bool :=
  let opener := traced[i]!
  if h : stop < traced.size then
    let next := traced[stop]
    -- In the block if at the opener's column with nothing left of it between.
    let between := (traced.extract (i + 1) stop).any (·.column < opener.column)
    !(next.column == opener.column && !between)
  else true

/-- Each sentence's computed level: the levels its layout's blocks give it (claims', cases',
scopes' blocks), and one more for each flat scope holding it that the rule indents. A scope that
indents is one that does not run to the end of its block, or has a sibling; in a text respelled to
the rule, none of its flat scopes does. -/
def levels (traced : Array Traced) : Array Level := Id.run do
  let n := traced.size
  let stop (i : Nat) : Nat := traced[i]!.closedAt?.getD n
  let indents (i : Nat) : Bool :=
    let t := traced[i]!
    t.indented || (t.body?.isSome && (!runsToEnd traced i (stop i) || t.sibling.exists))
  -- The levels of the layout's blocks, by columns.
  let mut columns : Array Nat := #[]
  let mut result : Array Level := #[]
  for (t, j) in traced.zipIdx do
    while columns.back?.any (· > t.column) do columns := columns.pop
    unless columns.back? == some t.column do columns := columns.push t.column
    let written := columns.size - 1
    -- The flat scopes holding it that the rule indents.
    let held := (List.range j).countP fun i =>
      let s := traced[i]!
      s.body?.isSome && !s.indented && j < stop i && indents i
    let scope? := if t.body?.isSome then
        some { indents := indents j, stop? := traced[stop j]?.map (·.pos) }
      else none
    result := result.push { pos := t.pos, line := t.line, depth := written + held, scope? }
  return result

/-- The computed levels of every proof elaborated, by the position of each sentence; written only
when `arta.scopes.export` is set. Shared, as a proof's record is not: each proof writes only
its own sentences' positions, so proofs elaborated at once do not meet. -/
initialize exported : IO.Ref (Std.HashMap Nat Level) ← IO.mkRef {}

/-- Write the record's levels, if they are exported. -/
def exportLevels (traced : Array Traced) : CoreM Unit := do
  unless arta.scopes.export.get (← getOptions) do return
  let computed := levels traced
  exported.modify fun table => computed.foldl (init := table) fun table level =>
    table.insert level.pos.byteIdx level

/-! ## Following the goals -/

/-- Report a layout that disagrees with the rule, at `ref`: an error, or, collecting failures, a
collected warning; nothing in a text not yet respelled to the rule (`arta.scopes`). -/
def refuse (ref : Syntax) (message : MessageData) : TacticM Unit := do
  if checking (← getOptions) then reportFailure ref message

/-- How a message names the sibling a scope has. -/
def siblingText (opener : Traced) : TacticM String := do
  match opener.sibling with
  | .none => return ""
  | .of split =>
    let line ← lineOf (split.getPos?.getD 0)
    -- A scope that splits off its siblings' goals is their sibling; a split that opens no scope
    -- of its own, as an induction or a process, only makes them.
    if opensScope split then return s!"is a sibling of `{quoted split}` (line {line})"
    return s!"proves one of the goals `{quoted split}` (line {line}) splits the proof into"
  | .split => return "proves one of several goals, the others proved by its siblings"
  | .otherCase => return "supposes a case, a sibling of the argument that settled the other"

/-- Refuse the flat scope `opener`, whose scope is the lines after it to `last`: it has a
sibling, or (`proved?`) its goal is proved at `last` before the end of its block, as line
`next` shows. -/
def refuseFlat (opener : Traced) (last : Nat) (proved? : Option Nat := none)
    (continues : Bool := false) : TacticM Unit := do
  let first := (← lastLineOf opener.sentence) + 1
  if last < first then return
  let indent := linesText first last
  -- A split whose other goal the sentences after it prove as the rest of the proof, as `To show
  -- that p, …` leaves one, has no sibling there: its scope just ends before its block does.
  if opener.sibling.exists && !(continues && opener.sibling matches .split) then
    refuse opener.sentence m!"`{quoted opener.sentence}` (line {opener.line}) \
      {← siblingText opener}, and siblings are indented alike: indent {indent}"
  else if let some next := proved? then
    let blockEnd ← blockLastLine opener.pos opener.column
    refuse opener.sentence m!"`{quoted opener.sentence}` (line {opener.line}) is flat, so its \
      scope should run to line {blockEnd}, the end of its block, but its goal is proved at line \
      {last}, and line {next} acts on another: indent {indent}"

/-- Whether the flat scope `i` is inside a flat scope opened before it in its block that the rule
refuses: what is wrong there is that scope's, and is said there. -/
def insideRefused (traced : Array Traced) (opened : Array Nat) (i : Nat) : TacticM Bool := do
  let opener := traced[i]!
  for j in opened do
    let outer := traced[j]!
    unless j < i && outer.column == opener.column do continue
    if (outer.refused || outer.sibling.exists) && (← sameBlock outer opener) then return true
  return false

/-- End the flat scope `i` at `last`, the end of its block, its scope having run to it: a scope with
a sibling is refused (`refuseFlat`). Whether it was refused. -/
def endFlat (traced : Array Traced) (opened : Array Nat) (i last : Nat) : TacticM Bool := do
  let opener := traced[i]!
  if opener.refused || !opener.sibling.exists then return false
  if ← insideRefused traced opened i then return true
  refuseFlat opener last
  return true

/-- Before the sentence `next`: end each flat scope whose block has ended before `next`, or whose
goal is proved with `next` still in its block, refusing what the rule refuses. -/
def beforeSentence (next : Traced) (acted? : Option MVarId) : TacticM Unit := do
  let s ← state.get
  let mut traced := s.traced
  let mut opened := #[]
  for i in s.opened do
    let opener := traced[i]!
    if next.column > opener.column then
      -- Inside a block within the scope.
      opened := opened.push i
      continue
    let ended := !(← sameBlock opener next) || (next.beginsPart && opener.part?.isSome)
    if ended then
      -- The scope's block has ended before `next`, as a part's label ends the part before it,
      -- and the scope with it.
      let refused ← endFlat traced s.opened i (← blockLastLine opener.pos opener.column)
      let closedAt? := some traced.size
      traced := traced.modify i ({ · with closedAt?, refused := refused || opener.refused })
      continue
    let some body := opener.body? | continue
    if ← proved body then
      -- Proved before the end of its block, with `next` still in it.
      unless opener.refused || (← insideRefused traced s.opened i) do
        -- Whether `next` goes on with the rest of the proof rather than a sibling's scope.
        let branch := (acted?.bind fun g => s.splits.find? (·.1 == g)).any (·.2 == i)
        let continues := !(branch && opensScope next.sentence)
        refuseFlat opener (← lastLineOf traced.back!.sentence) (some next.line) continues
      traced := traced.modify i ({ · with closedAt? := some traced.size, refused := true })
      continue
    opened := opened.push i
  state.set { s with traced, opened }

/-- Whether the sentence `sentence` is the last of its block: no code follows it at its column. -/
def lastOfBlock (sentence : Syntax) (column : Nat) : CoreM Bool := do
  let some stop := sentence.getTailPos? | return false
  match ← nextCode stop with
  | none => return true
  | some (_, next) => return next < column

/-- After the sentence `sentence`, which met the goals `before`: record the goals a split made
together, and the scope it opens, if it opens one. -/
def afterSentence (sentence : Traced) (before : List MVarId) : TacticM Unit := do
  let after ← getUnsolvedGoals
  let made := after.filter (!before.contains ·)
  let s ← state.get
  let index := s.traced.size
  let opens := opensScope sentence.sentence
  let body? := if opens then after.head?.filter made.contains else none
  -- The goals a split made are its branches', but for a scope's own goal, which the sentences
  -- after it prove; the parts of a result are delimited by their labels instead.
  let branches := if made.length ≥ 2 && !sentence.beginsPart then
      made.filter (some · != body?) else []
  let splits := s.splits ++ branches.toArray.map (·, index)
  -- The part it is in: that of the latest sentence at its column, in its block, or its own.
  let part? ← if sentence.beginsPart then pure (some index) else do
    match (s.traced.zipIdx.toList.reverse.find? fun (t, _) => t.column ≤ sentence.column) with
    | some (t, i) =>
      if t.column == sentence.column && (← sameBlock t sentence) then
        pure (if t.beginsPart then some i else t.part?)
      else pure none
    | none => pure none
  let mut entry := { sentence with part? }
  if opens then
    let acted? := before.head?
    let sibling ← match acted?.bind fun g => s.splits.find? (·.1 == g) with
      | some (_, split) =>
        let creator := s.traced[split]!
        if ← sameBlock creator sentence then pure (Sibling.of creator.sentence)
        else pure .none
      | none => pure .none
    let sibling ← match sibling with
      | .none =>
        if !branches.isEmpty then pure .split
        else if let some acted := acted? then
          if ← supposedCase acted then pure .otherCase else pure .none
        else pure .none
      | known => pure known
    let indented := s.blockOpener? == some sentence.pos
    entry := { entry with body?, indented, sibling }
  let mut traced := s.traced.push entry
  let mut opened := if entry.body?.isSome && !entry.indented then s.opened.push index else s.opened
  -- The last sentence of its block ends the flat scopes of its block, which ran to its end.
  if ← lastOfBlock sentence.sentence sentence.column then
    let last ← lastLineOf sentence.sentence
    let mut still := #[]
    for i in opened do
      let opener := traced[i]!
      if opener.column == sentence.column && (i == index || (← sameBlock opener sentence)) then
        let refused ← endFlat traced opened i last
        let closedAt? := some (index + 1)
        traced := traced.modify i ({ · with closedAt?, refused := refused || opener.refused })
      else still := still.push i
    opened := still
  state.set { s with traced, opened, splits }
  exportLevels traced

/-- The option, never set by a text, that `trackSentence` sets to one more than the byte position
of the sentence it follows, so that it lets that sentence's own elaborators run. -/
def trackingSentenceAt : Name := `arta.scopes.trackingSentenceAt

/-- Around every sentence of a proof's block: follow the goals (`beforeSentence`,
`afterSentence`). Inside `collectSentence` while failures are collected, so that what it reports is
collected too; not in a replay, whose sentences were followed where the text gives them. Final
(`no_fallback`), so that a sentence is never elaborated twice. -/
@[no_fallback] def trackSentence : Tactic := fun stx => do
  let some here := stx.getPos? | throwUnsupportedSyntax
  let marker := here.byteIdx + 1
  let options ← getOptions
  if options.get trackingSentenceAt 0 == marker then throwUnsupportedSyntax
  -- Collecting, `collectSentence` wraps the sentence first, and this runs inside it.
  if collecting (← getEnv) options && (← read).recover &&
      options.get collectingSentenceAt 0 != marker then
    throwUnsupportedSyntax
  unless ← beginsLine stx do throwUnsupportedSyntax
  if (← Blocks.replaying.get) > 0 then throwUnsupportedSyntax
  let before ← getUnsolvedGoals
  -- A record of another proof's is not this one's.
  let s ← state.get
  let live ← match s.root? with
    | some root => Blocks.isLive root
    | none => pure false
  unless live do state.set { root? := before.head?, blockOpener? := s.blockOpener? }
  let fileMap ← getFileMap
  let position := fileMap.toPosition here
  let sentence : Traced :=
    { sentence := stx, pos := here, line := position.line, column := position.column,
      beginsPart := beginsPartOf (← getEnv) stx }
  beforeSentence sentence before.head?
  withOptions (·.set trackingSentenceAt marker) (evalTactic stx)
  afterSentence sentence before

/-! ## A scope's block -/

/-- The traced opener of the scoped sentence being elaborated, by its position. -/
def openerTraced? (pos : String.Pos.Raw) : TacticM (Option (Nat × Traced)) := do
  let traced := (← state.get).traced
  return (traced.zipIdx.toList.reverse.find? (·.1.pos == pos)).map fun (t, i) => (i, t)

/--
A sentence that opens a scope, with its block indented beneath it: the opener, then the block,
focused on the opener's goal, the one goal the block proves. A sentence of the block after that
goal is proved is indented into a closed scope; a block that ends before it is proved ends with
its goal unproved; a scope that runs to the end of its block with no sibling stays flat. Each is
refused, and the sentences then read as they would flat, so that the proof goes on.
-/
@[tactic scopedSentence] def elabScopedSentence : Tactic := fun stx => do
  let opener := stx[0]
  -- The block's items, a scope nested in it whole, so that its own layout is checked as it is
  -- written; flat, a nested scope's opener would read as flat whatever its indentation.
  let items := Blocks.itemsOf stx[1]
  let replay := (← Blocks.replaying.get) > 0
  let some at_ := opener.getPos? | do evalTactic opener; for item in items do evalTactic item
  let line ← lineOf at_
  -- The block's lines, as a message names them.
  let blockLines : TacticM String := do
    return linesText (← lineOf ((items.head?.bind (·.getPos?)).getD at_)) (← lastLineOf stx)
  let before ← getUnsolvedGoals
  state.modify ({ · with blockOpener? := some at_ })
  try evalTactic opener finally state.modify ({ · with blockOpener? := none })
  let after ← getUnsolvedGoals
  let made := after.filter (!before.contains ·)
  let some body := after.head?.filter made.contains
    | unless replay do
        refuse opener m!"`{quoted opener}` (line {line}) leaves no goal of its own, so it opens \
          no scope to indent: unindent {← blockLines}"
      for item in items do evalTactic item
  let others := after.filter (· != body)
  -- The block proves the scope's goal, and nothing else: a sentence after that goal is proved,
  -- or a goal left unproved at its end, is an error of the block as written, whatever the rule.
  -- The other goals stay after it, for the forms that read them, as a condition's supposition
  -- reads the equivalence it proves.
  setGoals (body :: others)
  let mut focused := true
  let mut previous := opener
  for item in items do
    if focused && (← proved body) then
      unless replay do
        reportFailure item m!"line {← lineOf (item.getPos?.getD 0)} is indented under \
          `{quoted opener}` (line {line}), but that scope's goal was proved at line \
          {← lastLineOf previous} (`{quoted previous}`): unindent it"
      focused := false
    evalTactic item
    previous := item
  if focused && !(← proved body) then
    let unsolved ← getUnsolvedGoals
    let inBody ← getMVars (mkMVar body)
    let left := unsolved.filter inBody.contains
    unless replay do
      reportFailure previous m!"the block under `{quoted opener}` (line {line}) ends at line \
        {← lastLineOf previous}, but its goal is not proved:\n{goalsToMessageData left}"
    -- Admitted, so that the sentences after the block act on the goals they are written for.
    for goal in left do goal.admit
    setGoals (unsolved.filter (!left.contains ·))
  if replay then return
  -- Indented, though last and lone.
  let some (index, traced) ← openerTraced? at_ | return
  state.modify fun s => { s with traced := s.traced.modify index ({ · with
    closedAt? := some s.traced.size }) }
  let some stop := stx.getTailPos? | return
  let isLast := match ← nextCode stop with
    | none => true
    | some (_, column) => column < traced.column
  if isLast && !traced.sibling.exists then
    refuse opener m!"`{quoted opener}` (line {line}) runs to the end of its block with no \
      sibling, so it stays flat: unindent {← blockLines}"
  exportLevels (← state.get).traced

-- Follow every sentence form declared so far (`trackSentence`), tried before the forms' own
-- elaborators, the goal and justification checks, and, not collecting, `collectSentence`.
run_cmd do
  for kind in (sentenceFormKinds (← getEnv)).filter (!productionKinds.contains ·) do
    Command.elabCommand (← `(attribute [tactic $(mkIdent kind)] Arta.Scopes.trackSentence))

end Arta.Scopes
