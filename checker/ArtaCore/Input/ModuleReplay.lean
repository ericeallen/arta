import ArtaCore.Input.ModuleExports
import ArtaCore.Input.HeadingProtocol

/-! Native command states from a single declaring module. A state becomes
available to the heading reader after all the module's exports have checked. -/
namespace ArtaCore.Input.ModuleReplay
open Lean Elab Language

private def compilerTrust : UInt32 := by
  run_tac (← Elab.Tactic.getMainGoal).assign (toExpr (← getEnv).header.trustLevel)

structure CommandSnapshot where
  command : Syntax
  before : Command.State
  after : Command.State
  info : Option InfoTree
  parserState : Parser.ModuleParserState

structure Replay where
  input : Parser.InputContext
  commands : Array CommandSnapshot
  /-- Names enter this index at their actual addition to the kernel environment. -/
  addedAt : NameMap Nat

private def preserveLimit (message : MessageData) : HeadingReaderM Unit := do
  if let some kind := Arta.ResourceLimit.ofMessage? message then
    throwThe HeadingFailure (.limited { kind, message := ← message.toString })

/-- Return the first error after checking whether any diagnostic carries a resource limit. -/
private def firstError? (messages : MessageLog) : HeadingReaderM (Option Message) := do
  let errors := messages.toList.filter (·.severity == .error)
  for error in errors do preserveLimit error.data
  return errors.head?

/-- Reinstall the native command's lexical scope. Queries leave its persistent
state untouched. A logged elaboration error invalidates the whole reading. -/
def atCommand {α : Type} (replay : Replay) (frame : CommandSnapshot)
    (query : Term.TermElabM α) : HeadingReaderM α := do
  let ctx : Command.Context := {
    fileName := replay.input.fileName, fileMap := replay.input.fileMap
    cmdPos := frame.command.getPos?.getD 0, snap? := none, cancelTk? := none }
  let state ← IO.mkRef {frame.before with messages := {}, traceState := {}, snapshotTasks := #[]}
  let result ← EIO.toIO' <| (Command.liftTermElabM (Term.withoutErrToSorry query)) ctx state
  if let .error e := result then preserveLimit e.toMessageData
  if let some e ← firstError? (← state.get).messages then
    throwThe IO.Error <| .userError (← e.toString)
  match result with
  | .error e => throwThe IO.Error <| .userError (← e.toMessageData.toString)
  | .ok value => return value

private partial def scopedDeclaration (cmd : Syntax) : Syntax :=
  if cmd.isOfKind ``Parser.Command.in then scopedDeclaration cmd[2] else cmd

structure DeclaringCommand where
  index : Nat
  command : Syntax
  ident : Syntax

/-- The top-level command was observed adding the constant. Its written
declaration identifier must independently name that constant. -/
def Replay.theoremCommand (replay : Replay) (target : Name) : IO DeclaringCommand := do
  let failure := IO.userError
    "the theorem's command is elaborated by library code that may change how its heading reads"
  let some index := replay.addedAt.find? target | throw failure
  let some frame := replay.commands[index]? | throw failure
  let command := scopedDeclaration frame.command
  let kind := command.getKind
  let id ← if kind == `Arta.Theorems.resultHeading then pure command[3][0]
    else if kind == `«lemma» || (kind == ``Parser.Command.declaration &&
        command[1].isOfKind ``Parser.Command.theorem) then pure command[1][1][0]
    else throw failure
  unless id.isIdent && (id.getHeadInfo matches .original ..) do throw failure
  let some info := frame.info | throw failure
  let named := info.foldInfo (init := false) fun _ entry found => Id.run do
    let .ofTermInfo t := entry | return found
    return found || (t.isBinder && t.stx == id && t.stx.getPos? == id.getPos? &&
      t.stx.getTailPos? == id.getTailPos? && t.expr.constName? == some target)
  unless named do throw failure
  return {index, command, ident := id}

private def checkMessages (mod : Name) (messages : MessageLog) : HeadingReaderM Unit := do
  if let some e ← firstError? messages then
    throwThe IO.Error <| .userError s!"the replay does not reproduce the compiled module {mod}: {← e.toString}"

/-- These source commands or proof terms explicitly run code or install
hand-written handlers. A notation command's generated declarations are checked
at their actual origin. Its original syntax is the declarative notation. -/
private def excludedKinds := #[``Parser.Command.eval, ``Parser.Command.evalBang, ``Parser.Command.exit,
    ``runCmd, ``runElab, ``runMeta, ``Parser.Command.initialize, ``Parser.Command.syntax,
    ``Parser.Command.macro,
    ``Parser.Command.macro_rules, ``Parser.Command.elab, ``Parser.Command.elab_rules,
    ``byElab, ``Parser.Tactic.runTac]

private partial def excludedSource? (node : Syntax) (quoted : Nat := 0) : Option Syntax :=
  if quoted == 0 && excludedKinds.contains node.getKind then some node else
    let depth := if node.isQuot then quoted + 1 else if node.isAntiquot then quoted - 1 else quoted
    node.getArgs.findSome? (excludedSource? · depth)

def checkCommandSource (input : Parser.InputContext) (cmd : Syntax) : IO Unit := do
  if let some excluded := excludedSource? cmd then
    let line := (input.fileMap.toPosition (excluded.getPos?.getD 0)).line
    throw <| IO.userError s!"{input.fileName}:{line}: the command {excluded.getKind} runs book code outside the trusted reader"

private partial def commandLints (tree : SnapshotTree) (source : Option Syntax)
    (seen : Array (Option Syntax × MessageLog)) : Array (Option Syntax × MessageLog) :=
  tree.children.foldl (init := seen.push (source, tree.element.diagnostics.msgLog)) fun acc child =>
    commandLints child.get (child.stx? <|> source) acc

/-- The compiler runs a command without an incremental snapshot bundle. Asking
the editor frontend to retain its full snapshots changes that input to command
elaborators. Keep the state at the command boundary instead. -/
private def runCommand (input : Parser.InputContext) (command : Syntax) (pos : String.Pos.Raw)
    (before : Command.State) : HeadingReaderM Command.State := do
  let ctx : Command.Context := {
    fileName := input.fileName, fileMap := input.fileMap, cmdPos := pos
    snap? := none, cancelTk? := some (← IO.CancelToken.new) }
  let state ← IO.mkRef {before with messages := {}, traceState := {}, snapshotTasks := #[]}
  let opts := before.scopes.head!.opts
  let (output, result) ← IO.FS.withIsolatedStreams (isolateStderr := Core.stderrAsMessages.get opts) do
    EIO.toIO' <| (Command.withLoggingExceptions (getResetInfoTrees *> Command.elabCommandTopLevel command)) ctx state
  if let .error e := result then
    preserveLimit e.toMessageData
    throwThe IO.Error <| .userError (← e.toMessageData.toString)
  let after ← state.get
  if output.isEmpty then return after
  let message : Message := {
    fileName := input.fileName, severity := .information
    pos := input.fileMap.toPosition pos, data := output }
  return {after with messages := after.messages.add message}

/-- Reproduce the declaring module using its compiled setup in its dedicated
frontend process. The prefix states include namespace, levels, local notation
and section variables, exactly as the next native command saw them. -/
def reproduce (input : Parser.InputContext) (setup : ModuleSetup) (original : System.FilePath) :
    HeadingReaderM Replay := do
  unsafe enableInitializersExecution
  for path in setup.dynlibs do loadDynlib path
  let (originalHeader, parser, messages) ← Parser.parseHeader input
  checkMessages setup.name messages
  let header : HeaderSyntax := ⟨originalHeader.raw.unsetTrailing⟩
  let opts := Elab.async.setIfNotSet (Lean.internal.cmdlineSnapshots.setIfNotSet {} true) true
  let opts := opts.mergeBy (fun _ _ value => value) setup.options.toOptions
  let (env, messages) ← Elab.processHeaderCore (leakEnv := true) header.startPos
    (setup.imports?.getD header.imports) (setup.isModule || header.isModule) opts {} input
    compilerTrust setup.plugins setup.name setup.package? setup.importArts
    (headerStx? := header) (origHeaderStx? := originalHeader)
  checkMessages setup.name messages
  let initial := Command.mkState env messages (← Language.Lean.reparseOptions opts)
  let mut before := {initial with infoState := {enabled := true}}
  let mut parserState := parser
  let mut commands := #[]
  let mut addedAt := {}
  let mut lints := #[]
  repeat
    let scope := before.scopes.head!
    unless Lean.internal.cmdlineSnapshots.get scope.opts do
      throwThe IO.Error <| .userError s!"the replay does not reproduce the compiled module {setup.name}: non-command-line snapshot mode"
    let (cmd, next, syntaxMessages) := Parser.parseCommand input
      {env := before.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls}
      parserState {}
    checkMessages setup.name syntaxMessages
    checkCommandSource input cmd
    let after ← runCommand input cmd parserState.pos before
    checkMessages setup.name after.messages
    lints := lints.push (some cmd, after.messages)
    for task in after.snapshotTasks do
      let tree := task.get
      for child in tree.getAll do checkMessages setup.name child.diagnostics.msgLog
      lints := commandLints tree task.stx? lints
    let info := after.infoState.substituteLazy.get.trees[0]?
    let previous := before.env.toKernelEnv
    addedAt := after.env.toKernelEnv.constants.foldStage2 (fun found name _ =>
      if previous.find? name |>.isSome then found else found.insert name commands.size) addedAt
    commands := commands.push {command := cmd, before, after, info, parserState := next : CommandSnapshot}
    if Parser.isTerminalCommand cmd then
      ModuleExports.verify (← Linter.recordLints input.fileMap after.env lints) original
      return {input, commands, addedAt}
    before := after
    parserState := next
  throwThe IO.Error <| .userError "the replay did not reach a terminal command"

/-- Enter the lexical scopes surrounding a declaration. Lean's native `in`
macro records the actual generated scope-opening commands in its expansion.
Run just those commands on the verified prefix state, preserving the whole
scope, including local instances, syntax, levels and options. -/
def Replay.declarationState (replay : Replay) (declaration : DeclaringCommand) : HeadingReaderM Command.State := do
  let some frame := replay.commands[declaration.index]? | throwThe IO.Error <| .userError "missing declaring command"
  if !frame.command.isOfKind ``Parser.Command.in then return frame.before
  let some tree := frame.info | throwThe IO.Error <| .userError "missing native command scope"
  let same (s t : Syntax) := s == t && s.getPos? == t.getPos? && s.getTailPos? == t.getTailPos?
  let mut command := frame.command
  let mut before := frame.before
  while command.isOfKind ``Parser.Command.in do
    let handlers := (macroAttribute.getEntries before.env command.getKind).map (·.declName)
    unless handlers == [``Command.expandInCmd] do throwThe IO.Error <| .userError "unverified declaration scope macro"
    let expansions := tree.foldInfo (init := #[]) fun _ i found =>
      match i with
      | .ofMacroExpansionInfo m => if same m.stx command then found.push m.output else found
      | _ => found
    let #[expanded] := expansions | throwThe IO.Error <| .userError "the native scope expansion was missing or ambiguous"
    let inner := command[2]
    let commands := expanded.getArgs
    let some atInner := commands.findIdx? (same · inner) | throwThe IO.Error <| .userError "the scope expansion lost its theorem"
    unless expanded.isOfKind nullKind do throwThe IO.Error <| .userError "expected a scope command sequence"
    let context : Command.Context := {
      fileName := replay.input.fileName, fileMap := replay.input.fileMap
      cmdPos := command.getPos?.getD 0, snap? := none, cancelTk? := none }
    let stateRef ← IO.mkRef {before with messages := {}, traceState := {}, snapshotTasks := #[]}
    let result ← EIO.toIO' <| ((commands.extract 0 atInner).forM Command.elabCommand) context stateRef
    if let .error e := result then
      preserveLimit e.toMessageData
      throwThe IO.Error <| .userError (← e.toMessageData.toString)
    before ← stateRef.get
    checkMessages before.env.mainModule before.messages
    for task in before.snapshotTasks do
      for snap in task.get.getAll do checkMessages before.env.mainModule snap.diagnostics.msgLog
    command := inner
  unless same command declaration.command do throwThe IO.Error <| .userError "the recorded scope belongs to a different declaration"
  return before

/-- Locate the actual declaration binders inside one invocation of a native command. -/
private partial def commandDeclares (tree : InfoTree) (command : CommandInfo → Bool)
    (names : Array Name) : Bool :=
  match tree with
  | .context _ child => commandDeclares child command names
  | .hole _ => false
  | .node info children => Id.run do
    if let .ofCommandInfo c := info then
      if command c && names.all (fun n => children.toArray.any (declares · n)) then return true
    return children.toArray.any (commandDeclares · command names)
where
  declares : InfoTree → Name → Bool
    | .context _ child, n => declares child n
    | .hole _, _ => false
    | .node i children, n =>
      (match i with
       | .ofTermInfo t => t.isBinder && t.expr.constName? == some n
       | _ => false) || children.toArray.any (declares · n)

/-- Lean notation generates both declarations in one command. ArtaReader's indexed
infix Definition instead generates its parser and macro in two commands. The
index parser has the host's raw underscore combinator. In either case the
native declaration binders must identify the particular registrations. -/
private def notationDeclares (source : Syntax) (tree : InfoTree) (kind expander : Name)
    (auxiliaries : Array Name) : Bool :=
  commandDeclares tree (fun c => c.stx.isOfKind ``Parser.Command.notation &&
    c.elaborator == ``Command.elabNotation) (#[kind, expander] ++ auxiliaries) ||
  (auxiliaries.isEmpty && source.isOfKind `Arta.Theorems.definitionHeading &&
    source[5].isOfKind `Arta.Definitions.definition &&
    [`Arta.Definitions.explicitSentence, `Arta.Definitions.uniqueSentence].contains source[5][1].getKind &&
    commandDeclares tree (fun c => c.stx.isOfKind ``Parser.Command.syntax &&
      c.elaborator == mkPrivateNameCore `Lean.Elab.Syntax `Lean.Elab.Command.elabSyntaxAux &&
      (c.stx.find? (fun s => s.isIdent && s.getId == `Arta.Definitions.rawUnderscore)).isSome) #[kind] &&
    commandDeclares tree (fun c => c.stx.isOfKind ``Parser.Command.macro_rules &&
      c.elaborator == ``Command.elabMacroRules) #[expander])

/-- A pretty-printer exported by a notation belongs to the same invocation
as its parser and expander. A Definition can introduce multiple notations. -/
def Replay.isNotationAuxiliary (replay : Replay) (kind expander decl : Name) : Bool := Id.run do
  let some i := replay.addedAt.find? kind | return false
  let some frame := replay.commands[i]? | return false
  return replay.addedAt.find? decl == some i && frame.info.any
    (notationDeclares (scopedDeclaration frame.command) · kind expander #[decl])

/-- Authenticate a generated notation in its defining module. Mixfix commands
and ArtaReader's declarative notation commands ultimately call Lean's notation
elaborator. A local notation can leave its scope before the outer command ends,
so its registration is inspected at its actual use. -/
def Replay.verifyNotationOrigin (replay : Replay) (kind expander : Name)
    (auxiliaries : Array Name := #[]) : HeadingReaderM Nat := do
  let failure := IO.userError s!"the syntax {kind} and its expander {expander} have no verified notation declaration"
  let some index := replay.addedAt.find? kind | throwThe IO.Error failure
  unless (auxiliaries.push expander).all (fun n => replay.addedAt.find? n == some index) do
    throwThe IO.Error failure
  let some frame := replay.commands[index]? | throwThe IO.Error failure
  let command := scopedDeclaration frame.command
  unless [``Parser.Command.notation, ``Parser.Command.mixfix, `Arta.Theorems.definitionHeading].contains command.getKind do
    throwThe IO.Error failure
  unless !frame.before.env.contains kind && !frame.before.env.contains expander &&
      frame.after.env.contains kind && frame.after.env.contains expander &&
      frame.info.any (notationDeclares command · kind expander auxiliaries) do throwThe IO.Error failure
  let position ← if index == 0 then pure (← Parser.parseHeader replay.input).2.1.pos else do
    let some previous := replay.commands[index - 1]? | throwThe IO.Error failure
    pure previous.parserState.pos
  let repeated ← runCommand replay.input frame.command position frame.before
  let mod := frame.after.env.mainModule
  checkMessages mod repeated.messages
  for task in repeated.snapshotTasks do
    for snap in task.get.getAll do checkMessages mod snap.diagnostics.msgLog
  let trees := repeated.infoState.substituteLazy.get.trees
  unless trees.toArray.any (notationDeclares command · kind expander auxiliaries) do throwThe IO.Error failure
  IO.FS.withTempDir fun dir => do
    let reference := dir / "notation.olean"
    writeModule frame.after.env reference (writeIR := false)
    ModuleExports.verify repeated.env reference
  return index

end ArtaCore.Input.ModuleReplay
