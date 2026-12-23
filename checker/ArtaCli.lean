import Lean
import ArtaReader.Certify.AxiomInventory
import ArtaReader.Budget
import Lake.Load.Package
import Lake.Config.InstallPath
import ArtaReader.Vocabulary
import ArtaReader.AuthorReading
import ArtaReader.CitedCheck
import ArtaReader.Spelling
import ArtaReader.Prose
import ArtaReader.Setup
import ArtaReader.Certify.Extract
import ArtaReader.Certify.Measure
import ArtaReader.Certify.Certify
import ArtaReader.Certify.KernelCheck
import ArtaReader.Certify.Tokens
import ArtaReader.Certify.RoundTrip

/-!
# The `arta-lean` command-line tool

* `arta-lean dev erase FILE` prints the ArtaReader proof: the file with every justification
  removed. Erasure works on Lean's parse tree, not on text, since `:=` can occur inside a
  claim.
* `arta-lean vocabulary` prints the vocabulary section of the specification: the claim
  words from `Arta.claimWords`, and every other sentence form from its syntax's
  docstring. The specification quotes it, and the command-line tests checks that it is current.
  It reads the built `ArtaReader` library, so build that first: `lake build ArtaReader`.
* `arta-lean check [--junk=report|fail] [--prose-strict] FILE` is the reader's check. It passes when every sentence
  that carries an obligation has a justification, every justification follows the layout
  convention, every chain's relations are aligned as a displayed equation, Lean accepts
  the file, its kernel, asked by the check itself (`ArtaReader.Certify.KernelCheck`), accepts
  every declaration that the file adds except `unsafe` and `partial` definitions, whose bodies no
  theorem can use, every declaration depends only on the standard axioms and
  cited prerequisites (`ArtaReader.Cited`), and every theorem's proof term corresponds to its ArtaReader text
  (`ArtaReader.Validate`), no registry operation occurs where its side condition is neither in
  scope nor acknowledged (`Arta.junkValueFindings`), and the file's ArtaReader text writes each
  symbol in its one spelling and never mentions a type's universe (`ArtaReader.Spelling`). With
  `--junk=report` (the default is `fail`), an unacknowledged junk value is listed before the verdict, and counted in it, instead of
  failing the file; the corpus tier runs so until the corpus rewrite sorts its findings.
A declaration the junk-value check could not read fails the file in
  either mode. Completeness and layout are read from the parse tree, never from
  messages or options, which the file itself could suppress; so are the refused spellings, but
  for the file's own `arta.spelling` and `arta.types`, its opt-outs while it is respelled;
  so is the elaborator's record of
  every obligation it drafted or admitted rather than justified
  (`Arta.unjustifiedObligations`), which finds the sentences that carry an obligation only
  sometimes. A file that declares a phase other than `native` (`set_option arta.phase`) is
  reported on stderr. The verdict and its diagnostics are on stdout. A passing check reports each cited prerequisite its
  declarations rest on, with its citation, the discharge that proves it if one is imported, and
  the declarations that use it. A file that switches one of these checks off or waives one, a
  `set_option arta.…` other than the option's default or `@[degenerate_witness "…"]`,
  `@[junk_ok "…"]`, says `passes with opt-outs` in its summary, as does every file of a project
  whose lakefile sets such an option. The report names each opt-out and its line, read from the
  parse tree (`optOutsIn`), or says that the lakefile sets it (`projectOptOuts`). Collecting
  failures (`arta.collectFailures`) is off here, wherever it is set. In a book or chunk, what its Lean setup may
  not do is refused from the parse tree too, the setup above `arta_book` included
  (`ArtaReader.Setup`). The five strict prose findings (`ArtaReader.Prose`) are warnings by
  default, errors under `arta.prose.strict`: visible `False`, reasonless closings,
  statement proof names, raw predicates with an applicable phrase and ambient-hypothesis
  definition readings. Bare imported library laws in chunks, named conditions and colliding
  phrases are separate notes. `--prose-strict` enables the option without changing the source; a
  file that then turns it off, `set_option arta.prose.strict false`, has an opt-out.

* The check of a book also judges every declaration of the file against what the book's imports
  provide (`ArtaReader.Prerequisites`, the scope guarantee): each refused constant fails the file,
  named with what it is and the import that would provide it. When it passes, each theorem that
  uses a chunk's theory or stands on registered plumbing says so on a line before the verdict.
* `arta-lean dev scope [--json] MODULE…` runs the same walk over built modules: every recorded book
  among the modules named, or below them, is judged as `arta-lean check` judges it, without
  elaborating the files again. It prints each refusal as `MODULE: DECLARATION: why`, or with
  `--json` one object a line, then the counts, and fails if any declaration is refused.
  `arta-lean dev scope --core` prints ArtaReader's core, the pinned list a test compares.

* `arta-lean dev extract FILE` extracts each ArtaReader proof's skeleton from its kernel term and checks
  the extraction (`ArtaReader.Certify`): for each theorem with a ArtaReader proof, whether the
  extraction succeeded, and whether the skeleton denotes exactly the erased term, with the first
  place it does not. It passes when every extraction checks. With `--measure`, it also reports,
  for each theorem, its leaves' sizes as trees and hash-consed, and the cost of the semantics'
  fast paths and reference definitions on them (`ArtaReader.Certify.Measure`).

* `arta-lean dev junk [--junk=report|fail] ROOT [PREFIX]` runs the junk-value check over built modules,
  every declaration of each module under `PREFIX` that `ROOT` imports, and prints its findings
  with their counts by operation ("The junk-value sweep" below).

* `arta-lean dev justifications [--parse-only] FILE` prints where each justification is, and where the
  file's comments are, as byte ranges from the parse tree, for tools that rewrite a
  justification's comments ("Justifications" below).

* `arta-lean dev tokens FILE` prints each ArtaReader proof's tokens, the source side of the certified
  check's round trip (`Arta.Certify.tokenizeCommand`), and checks that they tile it: every byte
  outside layout in exactly one token, or an optional word the normalization drops. It passes when
  every proof's tokens tile it.

* `arta-lean dev core FILE` translates each ArtaReader proof to the core text, structure only
  (`Arta.Certify.Core.text`,  of the certified check), and checks, for each, that
  `Text.print` of the translation is the source's tokens (`ArtaReader.Certify.RoundTrip`): formulas by
  their text, each implicit item from its hole's text. At the first difference it names the
  sentence, the token expected, and the token printed. Then it counts the sentences of each form,
  at any depth, by how they fared. It passes when every proof agrees. With `--elaborated` it
  fills each proof's slots from the validator's walk instead: for each theorem, how many formulas were reused, elaborated, or left unfilled, and
  whether each elaborates again to the same term; how many implicit items the walk gave; and each
  slot not filled, with the form of its sentence. Then the counts by form. It passes when every
  slot of every proof is filled and stable.

* `arta-lean dev certify FILE` assembles each ArtaReader proof's certificate, runs the compiled proved
  checker, and prints the furthest stage each theorem reaches. `checked` means the source,
  embedding, checker, independent claim dischargers and construction-source policy all passed.
  A theorem the search finds no derivation for names its deepest step without one, and why. With `--explain THEOREM` it also prints, for that theorem,
  each step the search read, the rows it tried, and why each failed. It passes when every theorem
  is checked and Lean's kernel accepts every declaration that the file adds, except `unsafe` and `partial`
  definitions, whose bodies no theorem can use. The kernel is asked last, so only the
  summary and the exit status speak for it. `--json` emits one JSON object per theorem and a final summary on stdout, keeping
  source diagnostics on stderr. The `pipeline_complete` field records whether the checker
  implements every certification stage.

The file commands elaborate with the build type's and root package's Lean options and the file's
module name; library-specific options are not inherited. `justifications --parse-only` reads the
header and command syntax without elaborating declarations. The module sweeps read built modules;
`vocabulary` reads the registered sentence descriptions. Checking fills no missing justification
and calls no model; certification may search for a bounded derivation of an existing proof.
Run the commands from the package's root through Lake,
`lake exe arta-lean …`, so that the file's imports resolve and the package's configuration is found.
-/

open Lean Elab

namespace ArtaCli

/-- Lean parses CRLF as LF. Keep its normalized source and an explicit map back to the
original file's byte boundaries for source-editing commands. A normalized newline maps to
the start of the original CRLF, so removing it removes both bytes. -/
structure SourceFile where
  raw : String
  normalized : String
  rawOffsets : Array Nat

def SourceFile.ofString (raw : String) : SourceFile := Id.run do
  let bytes := raw.toUTF8
  let mut offsets := #[]
  for i in [:bytes.size] do
    if bytes[i]! == '\r'.toUInt8 && bytes[i + 1]? == some '\n'.toUInt8 then continue
    let start := if bytes[i]! == '\n'.toUInt8 && i > 0 && bytes[i - 1]! == '\r'.toUInt8
      then i - 1 else i
    offsets := offsets.push start
  return { raw, normalized := raw.crlfToLf, rawOffsets := offsets.push bytes.size }

/-- Translate a byte boundary in Lean's normalized source to the original file. -/
def SourceFile.rawOffset (source : SourceFile) (offset : Nat) : Nat :=
  source.rawOffsets[offset]!

/-- Both Lean syntax quotations and ArtaReader sentence quotations are data. -/
def isQuotation (stx : Syntax) : Bool :=
  stx.isQuot || stx.isOfKind `Arta.Certify.Quote.quotation

/-- Anonymous declarations are discarded by Lean and cannot receive the reader's proof or
axiom checks. Descend through command wrappers, never into another declaration's quoted data. -/
partial def anonymousExamples (command : Syntax) (guarded : Bool := false) :
    Array (Syntax × Bool) :=
  if isQuotation command then #[]
  else if Arta.Theorems.isDeclaration command then
    if command[1].isOfKind ``Parser.Command.example then #[(command[1], guarded)] else #[]
  else
    let guarded := guarded || command.isOfKind `Lean.guardMsgsCmd
    command.getArgs.flatMap fun child => anonymousExamples child guarded

/-- Sentences in a quotation are data, not an anonymous proof's tactics. -/
partial def containsProofSentence (env : Environment) (stx : Syntax) : Bool :=
  if isQuotation stx then false
  else Arta.isSentenceSyntax env stx || stx.getArgs.any (containsProofSentence env)

/-- The anonymous ArtaReader proofs selected by the independent certification replay. -/
def artaExamples (env : Environment) (command : Syntax) (guarded : Bool := false) :
    Array (Syntax × Bool) :=
  (anonymousExamples command guarded).filterMap fun (decl, guarded) =>
    if containsProofSentence env decl[2] then some (decl[0], guarded) else none

/-- The junk values the file acknowledges (`junk_ok`), as `arta-lean check` lists them after its
verdict for the fidelity read, in the order found. -/
initialize acknowledgedJunk : IO.Ref (Array String) ← IO.mkRef #[]

/-- The registered conventions the file's declarations cite, each with a declaration that
cites it and a junk value it covers there (`Arta.Junk.Convention`), in the order found:
`arta-lean check` lists them with its verdict, apart from the opt-outs. -/
initialize conventionUses : IO.Ref (Array (String × Name)) ← IO.mkRef #[]

/-- The file's declarations in source order, for `reachedConventionLines`. -/
initialize fileDeclarations : IO.Ref (Array Name) ← IO.mkRef #[]

/-- Anonymous commands observed during the production reader's current command. Recording
before Lean discards them also catches examples produced by command macros. -/
initialize observedAnonymousExamples : IO.Ref (Option (Array Syntax)) ← IO.mkRef none

def observeAnonymousExample : Command.CommandElab := fun stx => do
  if stx[1].isOfKind ``Parser.Command.example then
    observedAnonymousExamples.modify (·.map (·.push stx[1][0]))
  throwUnsupportedSyntax

/-- Retain anonymous declaration syntax until certification can inspect the discarded proof. -/
def observeAnonymousArtaExample : Command.CommandElab := fun stx => do
  let decl := stx[1]
  if decl.isOfKind ``Parser.Command.example then
    observedAnonymousExamples.modify (·.map (·.push decl))
  throwUnsupportedSyntax

/-- Put one observer before imported declaration handlers, retaining every real handler and
replacing any observer already installed by either frontend. -/
private def observingAnonymousDeclarations (env : Environment) (declName : Name)
    (observe : Command.CommandElab) : Environment :=
  Command.commandElabAttribute.ext.modifyState env fun state =>
    let key := ``Parser.Command.declaration
    let observer := {
      key, declName, value := observe
      isBuiltin := true : KeyedDeclsAttribute.AttributeEntry Command.CommandElab }
    let observers := [``observeAnonymousExample, ``observeAnonymousArtaExample]
    let handlers := (state.table.findD key []).filter (!observers.contains ·.declName)
    { state with table := state.table.insert key (observer :: handlers) }

/-- Observe every anonymous declaration for the reader's proof and axiom checks. -/
def observeAnonymousDeclarations (env : Environment) : Environment :=
  observingAnonymousDeclarations env ``observeAnonymousExample observeAnonymousExample

/-- Observe anonymous declarations for certification, including command macros. -/
def observeAnonymousArtaDeclarations (env : Environment) : Environment :=
  observingAnonymousDeclarations env ``observeAnonymousArtaExample observeAnonymousArtaExample

/-- A generated example identifier inherits the keyword's source range. Spelling alone
cannot distinguish siblings; compare syntax only when neither reference has a position. -/
private def sameAnonymousReference (left right : Syntax) : Bool :=
  match left.getPos?, right.getPos? with
  | some leftPos, some rightPos =>
    leftPos == rightPos && left.getTailPos? == right.getTailPos?
  | none, none => left == right
  | _, _ => false

/-- Read discarded example proofs from the environments saved in their binder info trees.
Correlating with observed declarations avoids mistaking a named `_example` for an example.
Only a recovered proof without rules may be omitted; missing evidence fails closed. -/
private def uncertifiableAnonymousExamples (declarations : Array Syntax) :
    Command.CommandElabM (Array Syntax) := do
  if declarations.isEmpty then return #[]
  let readings := (← getInfoTrees).foldl (init := (#[] : Array (Syntax × Bool))) fun found tree =>
    tree.foldInfo (init := found) fun ctx info found =>
      match info with
      | .ofTermInfo ti =>
        match ti.isBinder, ti.expr.constName? with
        | true, some name =>
          match ctx.env.find? name with
          | some declaration =>
            found ++ declarations.filterMap fun stx =>
              if sameAnonymousReference stx[0] ti.stx then
                some (stx[0], Arta.Validate.builtFromRules declaration)
              else none
          | none => found
        | _, _ => found
      | _ => found
  return declarations.filterMap fun stx =>
    let proofs := readings.filter (sameAnonymousReference stx[0] ·.1)
    if proofs.isEmpty || proofs.any (·.2) then some stx[0] else none

/-- The syntax that carries an obligation: each link of a claim, the sentences that choose
witnesses, reduce the goal, or assume without loss of generality, and a fact a statement's preamble
notes (`Arta.Preamble.notedSentence`). Except for choices, whose consequences follow it, the
optional justification is the last argument. -/
def obligationKinds : List Name :=
  [`Arta.claimHead, `Arta.chainStep, `Arta.iffStep, `Arta.chooseSentence,
    `Arta.existSentence, `Arta.choiceMove, `Arta.eachChoose, `Arta.sufficesSentence,
    `Arta.wlogSentence, `Arta.desiredFollows,
    `Arta.definePropertiesSentence, `Arta.Preamble.notedSentence]

/-- Sentences that carry an obligation only sometimes, whose justification, when they have
one, is their last argument: `Define x : τ by …` when its type's constructor requires
something, `Suppose p` for a case, `By X, it suffices to show p` when `X` is a result, not
extensionality or the definitions, which take none, `Take t` when its existential bounds its
variable, as `∃ C > 0, P` does. Whether one without a
justification carries an obligation is known only from elaboration, which records it
(`Arta.unjustifiedObligations`). -/
def optionalObligationKinds : List Name :=
  [`Arta.defineBySentence, `Arta.defineByMove, `Arta.supposeSentence,
    `Arta.substitutionSentence, `Arta.enumeratedCases,
    `Arta.takeSentence]

/-- An obligation-bearing sentence and, if present, its justification `:= j`; and, for the
first claim of a sentence, the sentence, whose first line its justification is measured from
when the claim begins on a later line, as "By X," then the claim. -/
structure Sentence where
  stx : Syntax
  justification? : Option Syntax
  sentence? : Option Syntax := none

/-- The obligation-bearing sentences in `stx`. A justification is not searched, since
anything inside it is erased with it; nor is a quotation, `⟪Hence q := j⟫`
(`ArtaReader.Certify.Quote`), whose sentences are a term's data, not the proof's, and carry no
obligation. -/
partial def sentences (env : Environment) (stx : Syntax) : Array Sentence :=
  if isQuotation stx then #[]
  -- Native reductions carry their checked bridge in the reason rather than a written
  -- justification. The merged production is otherwise an ordinary `It suffices` move.
  else if Arta.isGeneralSentence stx &&
      (let parts := Arta.generalParts stx
       parts.move.getKind == `Arta.sufficesSentence &&
       parts.move[6].getNumArgs == 0 && parts.move[7].getNumArgs == 0 &&
       (Arta.singleByReason? parts.reasons).any (fun reason =>
         [some "definition", some "extensionality"].contains (Arta.keywordOf reason))) then #[]
  -- Each sentence of a block: its first obligation is its own claim.
  else if stx.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented then
    (stx[0].getSepArgs.flatMap Arta.scopedItems).foldl (init := #[]) fun found s =>
      let inner := sentences env s
      -- A sentence that opens a block, as `Case 0`, has no claim of its own there: the first
      -- obligation is then its block's first sentence's, already marked.
      found ++ (inner.mapIdx fun i o =>
        if i == 0 && o.sentence?.isNone then { o with sentence? := some s } else o)
  -- A chain as the elaborator reads it: a chain of equivalences begins with its whole first
  -- proposition (`Arta.regroupChain`).
  else if stx.getKind == `Arta.claimChain && Arta.regroupChainShape env stx != stx then
    (Arta.regroupChainShape env stx).getArgs.foldl (fun found child => found ++ sentences env child) #[]
  else if [`Arta.chooseSentence, `Arta.existSentence, `Arta.choiceMove].contains stx.getKind then
    let group := stx[7]
    #[{ stx, justification? := if group.getNumArgs == 1 then some group[0] else none }] ++
      stx[8].getArgs.foldl (fun found child => found ++ sentences env child) #[]
  else if obligationKinds.contains stx.getKind then
    let group := stx.getArgs.back!
    #[{ stx, justification? := if group.getNumArgs == 1 then some group[0] else none }]
  else if optionalObligationKinds.contains stx.getKind then
    let group := stx.getArgs.back!
    if group.getNumArgs == 1 then #[{ stx, justification? := some group[0] }] else #[]
  else
    stx.getArgs.foldl (fun found child => found ++ sentences env child) #[]

/-- End a command with one verdict on stderr; stdout remains its consumable output. -/
def finish (target : String) (code : UInt32) (detail : String) (optOuts : Bool := false) :
    IO UInt32 := do
  (← IO.getStdout).flush
  let status := if code != 0 then "fails" else if optOuts then "passes with opt-outs" else "passes"
  let detail := (detail.replace "\r" " ").replace "\n" " "
  IO.eprintln s!"{target}: {status}: {detail}"
  return code

/-- Report each elaboration error once, without mixing it with a command's data. -/
def printErrors (path : System.FilePath) (messages : MessageLog) : IO Nat := do
  let mut errors : Array String := #[]
  for message in messages.toList do
    if message.severity == .error then
      let text := s!"{path}: line {message.pos.line}: {← message.data.toString}"
      unless errors.contains text do errors := errors.push text
  for error in errors do IO.eprintln error
  return errors.size

/-- A place where a proof does not correspond to its text, and why. -/
abbrev Mismatch := Syntax × String

structure Validation where
  mismatches : Array Mismatch := #[]
  discardedProof : Bool := false
  limit : Option (Arta.ResourceLimit × Syntax × MessageData) := none

private def validationLimit (cmd : Syntax) (error : Exception) :
    Option (Arta.ResourceLimit × Syntax × MessageData) :=
  let ref := error.getRef
  (Arta.ResourceLimit.ofException? error).map
    (·, if ref.getPos?.isSome then ref else cmd, error.toMessageData)

/-- Admission consequences retained by the checks, but redundant when the axiom pass reports
that admission or its elaboration error. Cleared for each reader invocation. -/
initialize admissionEchoes : IO.Ref (Array Mismatch) ← IO.mkRef #[]

/-- The unacknowledged junk values `arta-lean check --junk=report` reports rather than fails on, with
the command each is in, in the order found. -/
initialize reportedJunk : IO.Ref (Array Mismatch) ← IO.mkRef #[]

/-- The refused spellings and types of the file's ArtaReader text (`Arta.Spelling.refusalsOf`),
read from each command's parse tree in its scope, in the order found. -/
initialize spellingRefusals : IO.Ref (Array Mismatch) ← IO.mkRef #[]

/-- Prose findings retain their severity from the command's live option scope. -/
initialize proseFindings : IO.Ref (Array Arta.Prose.Finding) ← IO.mkRef #[]

/-- Commands and re-parsed definition or structure text (`Arta.Spelling.readTexts`), each with
whether `arta.prose.strict` was in force where it began. -/
initialize optOutTrees : IO.Ref (Array (Bool × Syntax)) ← IO.mkRef #[]

/-- The refusals of the file's Lean setup (`Arta.Setup.refusalsOf`), read from each command's
parse tree in its scope, in the order found; which apply is known only at the end, once the file
is known to be a book or a chunk. -/
initialize setupRefusals : IO.Ref (Array Arta.Setup.Refusal) ← IO.mkRef #[]

/-- Each command of the file, with the environment it left, while a verdict is sought
(`elaborateForVerdict`): so that what Lean's kernel refuses is reported where it was added. -/
initialize commandEnvironments : IO.Ref (Option (Array (Syntax × Environment))) ← IO.mkRef none

/-- The reader checks native validation and every certification stage. -/
def certificationPipelineComplete : Bool := true

/-- Parse the next command, as `Frontend.processCommand` does, keep it among the frontend's
commands, and return it with the parser's messages. -/
def parseNextCommand : Frontend.FrontendM (Syntax × MessageLog) := do
  Frontend.updateCmdPos
  let cmdState ← Frontend.getCommandState
  let scope := cmdState.scopes.head!
  let pmctx := { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace,
                 openDecls := scope.openDecls }
  let (cmd, ps, parsed) :=
    Parser.parseCommand (← Frontend.getInputContext) pmctx (← Frontend.getParserState) {}
  modify fun s => { s with commands := s.commands.push cmd }
  Frontend.setParserState ps
  return (cmd, parsed)

/-- Diagnostics inside a guard before Lean checks and suppresses them. The observer forwards
exactly the same messages to the original guard and elaborates its command only once. -/
initialize guardedDiagnostics : IO.Ref MessageLog ← IO.mkRef {}

syntax (name := artaObservedGuard) "__arta_observed_guard" command : command

@[builtin_command_elab artaObservedGuard] def observeGuard : Command.CommandElab := fun stx => do
  -- Retaining the original guard in the wrapper makes Lean's guard special case skip
  -- the wrapper's linters. Run the original child and its linters exactly once, with
  -- its declaration/set_option syntax intact.
  Command.elabCommandTopLevel stx[1].getArgs.back!
  let logged := (← get).messages ++
    (← get).snapshotTasks.foldl (· ++ ·.get.getAll.foldl (· ++ ·.diagnostics.msgLog) .empty) .empty
  guardedDiagnostics.modify (· ++ logged)
  modify ({ · with messages := logged, snapshotTasks := #[] })

/-- Wrap only the guarded command, leaving Lean's guard implementation and syntax intact. -/
partial def observeGuards (stx : Syntax) : Syntax :=
  if stx.isOfKind `Lean.guardMsgsCmd then
    let args := stx.getArgs
    let child := observeGuards args.back!
    let original := stx.setArgs (args.set! (args.size - 1) child)
    stx.setArgs (args.set! (args.size - 1)
      (Syntax.node child.getHeadInfo ``artaObservedGuard
        #[mkAtom "__arta_observed_guard", original]))
  else if Arta.Theorems.isDeclaration stx then stx
  else stx.setArgs (stx.getArgs.map observeGuards)

/-- Parse and elaborate the next command, as `Frontend.processCommand` does, and return its
messages with whether it was the last. Collect synchronous and asynchronous diagnostics
before the next command resets the log; a later successful command cannot hide an error. -/
def processCommand (observe : Bool := false) : Frontend.FrontendM (Bool × MessageLog) := do
  let (cmd, parsed) ← parseNextCommand
  let logged ← Frontend.runCommandElabM
    (Lean.Elab.Tactic.GuardMsgs.runAndCollectMessages (if observe then observeGuards cmd else cmd))
  let env := (← Frontend.getCommandState).env
  commandEnvironments.modify (·.map (·.push (cmd, env)))
  let done := Parser.isTerminalCommand cmd
  let input ← Frontend.getInputContext
  let pos := (← Frontend.getParserState).pos
  -- A terminal command can leave source unread. Report this outside elaboration so neither
  -- a message guard nor an option can make a partial check look like a whole-file verdict.
  let logged := if done && !input.atEnd pos then
    logged.add {
      fileName := input.fileName
      pos := input.fileMap.toPosition (cmd.getPos?.getD pos)
      data := m!"processing stopped at `{(Arta.Setup.leadingKeyword cmd).getD "#exit"}` \
        before the end of the file; remove terminal commands such as `#exit` so the whole file \
        is checked" }
    else logged
  return (done, parsed ++ logged)

/-- Scope and option commands alone do not establish that a file survived a write intact.
Read syntax rather than declarations: checks and registrations can declare nothing. -/
partial def structurallyEmptyCommand (cmd : Syntax) : Bool :=
  if cmd.isOfKind ``Lean.Parser.Command.in then
    structurallyEmptyCommand cmd[0] && structurallyEmptyCommand cmd[2]
  else #[``Lean.Parser.Command.eoi, ``Lean.Parser.Command.exit, ``Lean.Parser.Command.moduleDoc,
    ``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
    ``Lean.Parser.Command.open, ``Lean.Parser.Command.universe, ``Lean.Parser.Command.variable,
    ``Lean.Parser.Command.set_option].contains cmd.getKind

/-- Process commands in their live scope. Native mismatches and certificate refusals are
returned directly, so source commands cannot hide either through messages or options.
The `certify` parameter controls whether the frontend also checks the certificate. -/
partial def processCommands (validate : Bool) (messages : IO.Ref MessageLog)
    (certify : Bool := certificationPipelineComplete)
    (bounds : Arta.Certify.Search.Bounds := {}) (junk : Arta.Junk.Mode := .fail)
    (reading? : Option (Name × System.FilePath × SourceFile × IO.Ref (IO Unit)) := none) :
    Frontend.FrontendM Validation := do
  let before : Std.HashSet Name :=
    .ofList ((← get).commandState.env.constants.map₂.toList.map (·.1))
  let strictBefore :=
    Arta.Prose.arta.prose.strict.get (← Frontend.getCommandState).scopes.head!.opts
  if validate then
    modify fun state => { state with commandState := { state.commandState with
      env := observeAnonymousDeclarations state.commandState.env } }
  observedAnonymousExamples.set (if validate then some #[] else none)
  let ((done, logged), anonymous) ← try
    let result ← processCommand
    pure (result, (← observedAnonymousExamples.get).getD #[])
  finally
    observedAnonymousExamples.set none
  messages.modify (· ++ logged)
  let found ← if !validate then pure {} else do
    let cmd := (← get).commands.back!
    optOutTrees.modify (·.push (strictBefore, cmd))
    let (validated, mismatches, failures, certified, limit) ← Frontend.runCommandElabM do
      modify ({ · with messages := {} })
      try
        let mut failures : Array Mismatch := #[]
        let mut limit : Option (Arta.ResourceLimit × Syntax × MessageData) := none
        let observer := if (← messages.get).hasErrors then none else
          reading?.map fun (name, dir, source, pending) =>
            (name, Arta.Reading.Author.observe dir source.rawOffset pending)
        let (validated, mismatches) ← try Arta.Validate.validateCommand cmd observer
          catch e =>
            if let some exhausted := validationLimit cmd e then
              limit := some exhausted
            else
              let why ← (← addMessageContext e.toMessageData).toString
              failures := failures.push (cmd, s!"the check could not validate this command: {why}")
            pure (#[], #[])
        -- One spelling per symbol, and types only by phrases, as the linter reads them, but from
        -- the parse tree, so that no `#guard_msgs` can hide a refusal from the reader.
        spellingRefusals.modify (· ++ (← Arta.Spelling.refusalsOf cmd))
        proseFindings.modify (· ++ (← Arta.Prose.findingsOf cmd))
        let trees := (← IO.wait (← getInfoState).substituteLazy).trees
        optOutTrees.modify (· ++ (Arta.Spelling.readTexts trees).map fun (ctx, stx) =>
          (Arta.Prose.arta.prose.strict.get ctx.options, stx))
        -- What the setup may not do in a book or chunk, from the parse tree, the setup above
        -- `arta_book` too, so that nothing in the file can hide it.
        setupRefusals.modify (· ++ (← Arta.Setup.refusalsOf cmd))
        -- The junk-value check, on every declaration
        -- the command adds, in the command's scope.
        let added := (← getEnv).constants.map₂.toList.filterMap fun (name, _) =>
          if before.contains name then none else some name
        fileDeclarations.modify (· ++ added.toArray.qsort (·.toString < ·.toString))
        try
          let findings : Array Arta.Junk.Finding ← Command.liftTermElabM <| Arta.junkValueFindings
            (added.toArray.qsort (·.toString < ·.toString))
          for finding in findings do
            if let some exhausted := finding.resourceLimit then
              limit := limit.or (some (exhausted, cmd, finding.messageData))
            else
              let message ← finding.messageData.toString
              if junk.fails finding.kind then failures := failures.push (cmd, message)
              else match finding.kind with
                | .convention =>
                  conventionUses.modify (· ++ finding.conventions.map (·, finding.decl))
                | .acknowledged => acknowledgedJunk.modify (·.push message)
                | _ => reportedJunk.modify (·.push (cmd, message))
        catch e =>
          if let some exhausted := validationLimit cmd e then
            limit := limit.or (some exhausted)
          else
            let why ← (← addMessageContext e.toMessageData).toString
            failures := failures.push (cmd, s!"the junk-value check could not complete this command: {why}")
        let mut certified : Array Name := #[]
        if certify then
          try
            for verdict in ← Arta.Certify.Certificates.certifyCommand cmd bounds do
              certified := certified.push verdict.name
              if let some exhausted := verdict.resourceLimit then
                limit := limit.or (some (exhausted, cmd, toMessageData verdict.why))
              else unless verdict.stage == .checked && verdict.validatorKnown && verdict.mismatches == 0 do
                let failure := (cmd,
                  s!"the certified check refused {verdict.name} at {verdict.stage.name}: {verdict.why}")
                failures := failures.push failure
                if verdict.admission then admissionEchoes.modify (·.push failure)
          catch e =>
            if let some exhausted := validationLimit cmd e then
              limit := limit.or (some exhausted)
            else
              let why ← (← addMessageContext e.toMessageData).toString
              failures := failures.push (cmd, s!"the certified check could not complete this command: {why}")
        pure (validated, mismatches, failures, certified, limit)
      finally
        messages.modify (· ++ (← get).messages)
    let mut found ← mismatches.mapM fun mismatch => do
      let ref := if mismatch.ref.getPos?.isSome then mismatch.ref else cmd
      let failure := (ref, ← mismatch.message.toString)
      if mismatch.admissionDerived then admissionEchoes.modify (·.push failure)
      return failure
    found := found ++ failures
    let sourceExamples := (anonymousExamples cmd).map fun (decl, _) => decl[0]
    let discarded := (sourceExamples ++ anonymous).toList.eraseDups
    for ref in discarded do
      let ref := if ref.getPos?.isSome then ref else cmd
      found := found.push (ref, "the check cannot validate an anonymous `example`: \
        Lean discards its proof before correspondence and axiom checking; write a named \
        `theorem` or `instance`, such as `theorem name : … := by …`")
    -- A rule proof produced by a macro must not escape either check through missing text.
    for (name, info) in (← get).commandState.env.constants.map₂.toList do
      if before.contains name || !Arta.Validate.builtFromRules info then continue
      unless validated.contains name do
        found := found.push (cmd, s!"{name} is built from ArtaReader's rules, but the check \
          found no ArtaReader text for it to validate: ArtaReader text is read in a `theorem` or a \
          named `instance`")
      if certify && !certified.contains name then
        found := found.push (cmd,
          s!"{name} is built from ArtaReader's rules, but the certified check found no certificate for it")
    pure { mismatches := found, discardedProof := !discarded.isEmpty, limit }
  if done then return found
  let later ← processCommands validate messages certify bounds junk reading?
  return {
    mismatches := found.mismatches ++ later.mismatches
    discardedProof := found.discardedProof || later.discardedProof
    limit := found.limit.or later.limit }

/-- The root package of the Lake workspace in the current directory. Reading its configuration
replaces Lean's search path, which is to be set after. -/
def rootPackage : IO Lake.Package := do
  let fail {α : Type} (why : String) : IO α := do
    throw <| .userError s!"arta-lean: cannot read the package's Lean options from the Lake \
      workspace in {← IO.currentDir}: {why}; run arta-lean from the package's root through Lake, \
      `lake exe arta-lean …`"
  let (elan?, lean?, lake?) ← Lake.findInstall?
  let (some lean, some lake) := (lean?, lake?) | fail "no Lean or Lake installation found"
  let lakeEnv ← match ← (Lake.Env.compute lake lean elan?).toBaseIO with
    | .ok env => pure env
    | .error why => fail why
  let some package ← (Lake.loadPackage { lakeEnv, wsDir := ← IO.currentDir }).toBaseIO
      { outLv := .warning }
    | fail "its configuration does not load"
  return package

/-- The build type's and `package`'s `leanOptions` (`autoImplicit` off in this package). A
library's own options are not taken, since `-K collectFailures` sets one that reports a failed
check as a warning. -/
def packageOptions (package : Lake.Package) : Options :=
  (package.buildType.leanOptions ++ package.leanOptions).toOptions

/-- `options` for re-reading a file in Lean's interpreter (`lean --run`, as `ParseTrees.lean` and
the census's `Census.lean` do), with the heartbeat limit four times the build's. Interpreted code
allocates more than the compiled elaborator, so a proof that builds within the limit can exhaust it
when re-read there (SE5's 2,200-line `decoding_strengthened`). These tools only re-read what the
build has checked, and decide nothing by the limit. -/
def interpretedOptions (options : Options) : Options :=
  maxHeartbeats.set options (4 * maxHeartbeats.get options)

/-- Where the file at `path` lies: its directory's real path, and its own name there. A symbolic link
lies where it is, not where the file it stands for is. -/
private def placeOf (path : System.FilePath) : IO System.FilePath :=
  return (← IO.FS.realPath (path.parent.getD ".")) / path.fileName.getD ""

/-- The real path of `path`, if there is a file or directory. -/
private def realPath? (path : System.FilePath) : IO (Option System.FilePath) :=
  return (← (IO.FS.realPath path).toBaseIO).toOption

/-- Whether `parts` are the names that the disk has for an entry of `directory`, for an entry of that
one, and so on. A disk that ignores letter case or Unicode form also opens other spellings. -/
private def spelledOnDisk (directory : System.FilePath) : List String → IO Bool
  | [] => return true
  | part :: parts => do
    unless (← directory.readDir).any (·.fileName == part) do return false
    spelledOnDisk (directory / part) parts

/-- The module that `package` builds from the file at `path`. A file that is no module's source is
named `_stdin`, as `lean` names it: a name read off its path could be an imported module's, whose
theorems would then pass for the file's own, and two files with one stem would share their logs
(`Arta.LogKey`).

The file is compared with a module's source as a file, never as text: a source directory can be
written `./Book`, `Book/` or `Sub/../Book`, in another letter case or as a symbolic link, and Lake
builds the same modules from it. Lake's `Package.findModuleBySrc?` compares text, and also takes
`BookXOwn.lean`, beside the source directory `Book`, for `Book/Own.lean`. Lean's
`moduleNameOfFileName` follows a file that is a symbolic link, and Lake names the link.

Lake may build one file under several names, by symbolic links. The first of these is the file's:
* The name follows the path as given, then the file's place, then its real path. It is the whole path
  below a library's source directory, the longest first. Only then is it a name that a library's
  globs start from with the path below that name's directory, since the lakefile may spell that
  name otherwise than the disk does, or that name alone, or an executable's root.
* What the path adds is spelled as the disk spells it, whatever other spellings the disk opens.
* A name with a number in it is no file's: Lean has no path for it, and panics when asked.

Libraries, and executables after them, are asked in the order in which `lake lean` asks them. One
module is not found: that of a file below a linked directory inside a library, when the path given
does not go through the link. -/
def moduleNameOf (package : Lake.Package) (path : System.FilePath) : IO Name := do
  let place ← placeOf path
  let file ← IO.FS.realPath path
  let libs := package.leanLibs.reverse
  let tops := libs.flatMap fun lib => lib.config.globs.filterMap fun
    | .one top | .submodules top | .andSubmodules top => if top.hasNum then none else some (lib, top)
  let roots := tops.filterMap (fun (lib, top) => lib.findModule? top) ++
    (package.leanExes.reverse.map (·.root)).filter (!·.name.hasNum)
  -- The modules of the libraries in `starts`, each with a name that its modules' names start with,
  -- whose names go on as `way` does below the directory of that name.
  let along (starts : Array (Lake.LeanLib × Name)) (way : System.FilePath) :
      IO (Array Lake.Module) := do
    let parts := way.components
    let cuts ← (List.range parts.length).filterMapM fun above => do
      let directory := System.mkFilePath <| if above == 0 then ["."] else parts.take above
      return (← realPath? directory).map (·, (parts.drop above).filter (!["", "."].contains ·))
    starts.flatMapM fun (lib, start) => do
      let directory ← realPath? (modToFilePath lib.srcDir start "")
      let modules ← cuts.filterMapM fun (above, below) => do
        let some module := lib.findModule? <|
          ((System.mkFilePath below).withExtension "").components.foldl .str start | return none
        unless some above == directory && !below.contains ".." do return none
        return if ← spelledOnDisk above below then some module else none
      return modules.toArray
  for (ways, locate, here) in [([path, place], placeOf, place), ([file], IO.FS.realPath, file)] do
    let whole ← ways.toArray.flatMapM (along (libs.map (·, .anonymous)))
    let below ← ways.toArray.flatMapM (along tops)
    for module in whole ++ below ++ roots do
      if let .ok source ← (locate module.leanFile).toBaseIO then
        if source == here then return module.name
  return `_stdin

/-- What Lake's configuration says of a file to read. Lake's loader is native code, so a script that
`lean --run` interprets asks `lake setup-file` for the same. -/
structure FileSetup where
  /-- The file's module (`moduleNameOf`). -/
  module : Name
  options : Options

/-- The setup of the file at `path` in the workspace in the current directory. -/
def fileSetup (path : System.FilePath) : IO FileSetup := do
  let package ← rootPackage
  return { module := ← moduleNameOf package path, options := packageOptions package }

/-- What `c` is, if it can make a source display otherwise than Lean reads it (Trojan source): a
bidirectional control, Unicode's `Bidi_Control`, which reorders the text around it, or an
invisible character, which hides a difference between two texts that look alike. -/
def displayHazard? (c : Char) : Option String :=
  let n := c.toNat
  if n == 0x061C || n == 0x200E || n == 0x200F || (0x202A ≤ n && n ≤ 0x202E) ||
      (0x2066 ≤ n && n ≤ 0x2069) then some "a bidirectional control"
  else if (0x200B ≤ n && n ≤ 0x200D) || (0x2060 ≤ n && n ≤ 0x2064) || n == 0xFEFF then
    some "an invisible character"
  else none

/-- `c`'s code point as Unicode writes it, `U+202E`. -/
def codePoint (c : Char) : String :=
  let digits := (String.ofList (Nat.toDigits 16 c.toNat)).toUpper
  "U+" ++ "".pushn '0' (4 - digits.length) ++ digits

/-- An error at each character of `inputCtx`'s text that can make it display otherwise than Lean
reads it (`displayHazard?`), naming its line, column and code point: what a reader of a checked,
erased or rendered source sees must be what Lean checked. A byte order mark that begins the file
is not part of its text. -/
def displayHazards (inputCtx : Parser.InputContext) : MessageLog := Id.run do
  let mut log : MessageLog := {}
  -- As `Position` counts: lines from 1, columns in characters from 0.
  let mut line := 1
  let mut column := 0
  for c in inputCtx.inputString.toList do
    if c == '\n' then
      line := line + 1
      column := 0
    else
      if let some kind := displayHazard? c then
        unless line == 1 && column == 0 && c == '\uFEFF' do
          let data := m!"{codePoint c}, {kind}, at column {column + 1}: it can make the text \
            display differently from what Lean reads; remove it"
          log := log.add { fileName := inputCtx.fileName, pos := ⟨line, column⟩, data }
      column := column + 1
  return log

/-- Direct imports of `header` that name shipped Almanac chunks (`ArtaReader.Almanac.*`) whose
source exists in the checker package but whose `.olean` is not built yet. Giving the exact
`lake build` command replaces Lean's raw missing-object error without building the chunks by
default. -/
private def unbuiltAlmanacChunkMessages (inputCtx : Parser.InputContext)
    (header : TSyntax ``Lean.Parser.Module.header) : IO MessageLog := do
  let checker ← match ← IO.getEnv "ARTA_LEAN_CHECKER" with
    | some dir => pure (System.FilePath.mk dir)
    | none =>
      let candidate := (← IO.appDir) / ".." / ".." / ".."
      if ← (candidate / "ArtaReader").pathExists then pure candidate else pure "."
  let mut missing : Array Name := #[]
  for imp in Elab.headerToImports header do
    let m := imp.module
    unless (`ArtaReader.Almanac).isPrefixOf m do continue
    if missing.contains m then continue
    let hasOlean ← try
        (← findOLean m).pathExists
      catch _ => pure false
    if hasOlean then continue
    if ← (modToFilePath checker m "lean").pathExists then
      missing := missing.push m
  if missing.isEmpty then return {}
  let targets := " ".intercalate (missing.toList.map toString)
  let detail :=
    if missing.size == 1 then
      s!"the shipped Almanac chunk `{missing[0]!}` is not built; run `lake build {targets}` \
        in checker/ (or `lake build` in a project that requires arta) first"
    else
      let names := ", ".intercalate (missing.toList.map (s!"`{·}`"))
      s!"the shipped Almanac chunks {names} are not built; run `lake build {targets}` \
        in checker/ (or `lake build` in a project that requires arta) first"
  let pos := (header.raw.getPos?.map inputCtx.fileMap.toPosition).getD ⟨1, 0⟩
  return ({} : MessageLog).add { fileName := inputCtx.fileName, pos, data := m!"{detail}" }

/-- A module that Lean would come to load while it is still loading that module's own imports. -/
structure ImportCycle where
  module : Name
  /-- What imports it there. -/
  importer : Name

/-- The first `ImportCycle` that loading `roots` would meet, read from the compiled modules before
Lean loads any: Lean's loader takes imports to have none, and follows one until its stack overflows.
`file?` is a source file that is yet to be compiled, the module it is and its imports, which stand
for that module's own: a compiled module of its name among them is another one, whose results would
pass for the file's. A module that cannot be read has no imports here, and loading it says why. -/
partial def importCycle? (roots : Array Name) (file? : Option (Name × Array Name) := none) :
    IO (Option ImportCycle) :=
  let importsOf (module : Name) : IO (Array Name) := do
    if let some (file, imports) := file? then
      if file == module then return imports
    try return (← readModuleData (← findOLean module)).1.imports.map (·.module)
    catch _ => return #[]
  let rec visit (loading : NameSet) (importer module : Name) :
      StateT NameSet IO (Option ImportCycle) := do
    if loading.contains module then return some { module, importer }
    if (← get).contains module then return none
    for imported in ← importsOf module do
      if let some cycle ← visit (loading.insert module) module imported then return some cycle
    modify (·.insert module)
    return none
  (roots.findSomeM? fun root => visit {} root root).run' {}

/-- Why nothing that rests on `cycle` can be checked, naming the files on both sides. `file?` is as
for `importCycle?`, with the file's path. -/
def ImportCycle.message (cycle : ImportCycle) (file? : Option (Name × System.FilePath) := none) :
    IO String := do
  let compiled (module : Name) : IO String := do
    try return s!"`{module}` (`{← findOLean module}`)" catch _ => return s!"`{module}`"
  let isFile (module : Name) := file?.any (·.1 == module)
  let importer ← if isFile cycle.importer then pure "it imports," else
    pure s!"its import {← compiled cycle.importer} loads,"
  let subject := match file? with
    | some (module, path) => if module == cycle.module then s!"the file `{path}`"
        else s!"the module `{cycle.module}`"
    | none => s!"the module `{cycle.module}`"
  return s!"{subject} bears the name of a module that {importer} {← compiled cycle.module}: Arta \
    cannot tell the results of one from those of the other. Rename one of them, or rebuild the \
    import without it"

/-- Marks the error of a file that `importCycle?` refuses, for `check` to report by its own code. -/
def ambiguousModule : Name := `Arta.ambiguousModule

/-- `log` with every message among its unreported ones, the only ones that `MessageLog.toList` gives.
Lean marks a message as reported when it has shown it. Lean code in a file can mark an error that
nothing has shown, and `MessageLog.hasErrors` counts that one too. A task of Lean's starts with
marked copies of its command's messages. The marked ones come last here, so a reader that prints
each error once prints it in its place. -/
def everyMessage (log : MessageLog) : MessageLog :=
  { log with reported := {}, unreported := log.unreported ++ log.reported }

/-- Parse and elaborate `path` as `lake build` would, as the module and with the options of `setup`
(`fileSetup`), keeping command syntax and every message (`everyMessage`), the header's (a missing
import) and each command's, processing the commands with `commands`, and returning what it returns.
`input?` replays transformed source while retaining the original path and module identity.
A source whose header does not parse, that holds a character that can make it display otherwise than
Lean reads it (`displayHazards`), or that bears the name of a module its imports load
(`importCycle?`) is not read past those errors. -/
def elaborateWith {α : Type} (path : System.FilePath) (setup : FileSetup)
    (commands : IO.Ref MessageLog → Frontend.FrontendM α) (input? : Option String := none) :
    IO (Frontend.State × MessageLog × α) := do
  -- Lean's CLI enables asynchronous elaboration by default, including in guarded commands.
  let options := Elab.async.setIfNotSet setup.options true
  let input ← match input? with
    | some input => pure input
    | none => IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let messages := messages ++ displayHazards inputCtx
  let messages ← if messages.hasErrors then pure messages
    else do pure (messages ++ (← unbuiltAlmanacChunkMessages inputCtx header))
  let messages ← if messages.hasErrors then pure messages else do
    let imports := (Elab.headerToImports header).map (·.module)
    match ← importCycle? #[setup.module] (some (setup.module, imports)) with
    | none => pure messages
    | some cycle =>
      let why ← cycle.message (some (setup.module, path))
      pure <| messages.add {
        fileName := inputCtx.fileName, pos := ⟨1, 0⟩, data := .tagged ambiguousModule m!"{why}" }
  -- A header that does not parse lists no imports: `HeaderSyntax.imports`, which `processHeader`
  -- calls, panics on it (a file of carriage returns, or of whitespace with a tab). As `lean`
  -- does, read no import and no command after it, and none in a source refused above:
  -- the commands see the end of the file, in an empty environment, as after a missing import, and
  -- each reports the errors as the file's.
  let (env, messages, parserState) ← if messages.hasErrors then do
      let env ← mkEmptyEnvironment
      pure (env.setMainModule setup.module, messages, { parserState with pos := inputCtx.endPos })
    else do
      let (env, messages) ← processHeader header options messages inputCtx
        (mainModule := setup.module)
      pure (env, messages, parserState)
  -- As `lean` does, once the imports have declared their options: each is given its type, and
  -- a `weak.` one, which `lean` sets only where it is declared, loses its prefix or is dropped.
  let options ← Language.Lean.reparseOptions options
  let log ← IO.mkRef messages
  let state : Frontend.State :=
    { commandState := Command.mkState (Arta.deciding env) {} options, parserState,
      cmdPos := parserState.pos }
  let (found, state) ← ((commands log).run { inputCtx }).run state
  return (state, everyMessage (← log.get), found)

/-- Parse and elaborate `path` as `lake build` would (`elaborateWith`), and with `validate`, the
correspondence mismatches. These are returned directly, never through messages or options, which
the file itself could suppress. -/
def elaborate (path : System.FilePath) (setup : FileSetup) (validate : Bool := false)
    (certify : Bool := certificationPipelineComplete)
    (bounds : Arta.Certify.Search.Bounds := {}) (junk : Arta.Junk.Mode := .fail) :
    IO (Frontend.State × MessageLog × Validation) :=
  elaborateWith path setup
    (processCommands validate (certify := certify) (bounds := bounds) (junk := junk))

/-- The byte offset of the start of the line containing `pos`. -/
def lineStart (bytes : ByteArray) (pos : Nat) : Nat := Id.run do
  let mut i := pos
  while i > 0 && bytes[i - 1]! != '\n'.toUInt8 do
    i := i - 1
  return i

/-- Whether `bytes[start, stop)` is all spaces. -/
def blank (bytes : ByteArray) (start stop : Nat) : Bool :=
  (List.range (stop - start)).all fun k => bytes[start + k]! == ' '.toUInt8

/--
The bytes a justification occupies. When `:=` begins its own line, the range starts at
the newline before that line, so the erased text has no empty line; otherwise it starts
at the spaces before `:=`.
-/
def justificationRange (bytes : ByteArray) (justification : Syntax) : Nat × Nat :=
  let start := (justification[0].getPos?.getD 0).byteIdx
  let stop := (justification.getTailPos?.getD 0).byteIdx
  let line := lineStart bytes start
  if blank bytes line start then (line - 1, stop)
  else
    let spaces := (List.range start).reverse.find? (fun i => bytes[i]! != ' '.toUInt8)
    ((spaces.map (· + 1)).getD start, stop)

/-- `source` with the byte ranges `ranges` removed. -/
def remove (source : String) (ranges : Array (Nat × Nat)) : String := Id.run do
  let bytes := source.toUTF8
  let mut kept := ByteArray.empty
  let mut next := 0
  for (start, stop) in ranges.qsort (·.1 < ·.1) do
    kept := kept ++ bytes.extract next start
    next := stop
  kept := kept ++ bytes.extract next bytes.size
  return String.fromUTF8! kept

/-- The line and column of a byte offset. -/
def position (fileMap : FileMap) (byte : Nat) : Position :=
  fileMap.toPosition ⟨byte⟩

/-- One-based inclusive lines in the input. A missing location is never inferred from prose. -/
structure Span where
  line : Nat
  endLine : Nat
  deriving BEq, ToJson, FromJson

structure Diagnostic where
  code : String
  message : String
  span : Option Span
  deriving BEq, ToJson

def atLine (code : String) (line : Nat) (message : String) : Diagnostic :=
  ⟨code, message, if line == 0 then none else some ⟨line, line⟩⟩

inductive Outcome where
  | accepted | defective | unsupported | inconclusive
  deriving BEq

def Outcome.status : Outcome → String
  | .accepted => "accepted"
  | .defective => "defective"
  | .unsupported => "unsupported"
  | .inconclusive => "inconclusive"

def Outcome.exitCode : Outcome → UInt32
  | .accepted => 0
  | .defective => 1
  | .unsupported => 2
  | .inconclusive => 3

inductive Mode where
  | author | indexed

def Mode.key : Mode → String
  | .author => "F"
  | .indexed => "M"

def Mode.label : Mode → String
  | .author => "author file"
  | .indexed => "indexed manuscript"

/-- Both renderers use this record. Scope describes only the selected file or theorem. -/
structure CheckResult where
  mode : Mode
  target : String
  scope : String
  stages : List (String × String)
  qualifications : List String
  reasons : List Diagnostic
  outcome : Outcome
  summary : String

def exhaustedCheck (mode : Mode) (target : String) (stages : List (String × String))
    (limit : Arta.ResourceLimit) (reason : Diagnostic) : CheckResult :=
  ⟨mode, target, "no verdict", stages ++ [(limit.code, "failed")], [],
    [{ reason with code := limit.code }], .inconclusive, "The check reached a resource limit."⟩

def CheckResult.emit (r : CheckResult) (json : Bool) : IO UInt32 := do
  if json then
    IO.println (json% {
      "schemaVersion": 1, "track": "arta-lean", "trust": "cooperative",
      "mode": $(r.mode.key), "scope": $(r.scope), "target": $(r.target),
      "stages": $(Json.mkObj (r.stages.map fun (name, value) => (name, toJson value))),
      "qualifications": $(r.qualifications), "reasons": $(r.reasons),
      "status": $(r.outcome.status), "summary": $(r.summary)
    }).compress
  else
    IO.println s!"Arta Lean · {r.mode.label} · {r.scope}"
    IO.println s!"{r.target}: {r.outcome.status} — {r.summary}"
    for line in r.qualifications do IO.println line
    for reason in r.reasons do
      let place := match reason.span with
        | some s => if s.endLine == s.line then s!"line {s.line}: " else s!"lines {s.line}–{s.endLine}: "
        | none => ""
      IO.println s!"  {place}{reason.message}"
    unless r.reasons.isEmpty do IO.println "See checker/README.md for the proof rules and examples."
  return r.outcome.exitCode

/-- Both the linter and the independent reader identify strict findings by occurrence.
Keep the column in the diagnostic so distinct findings on one line cannot collapse. -/
def proseFailure (pos : Position) (message : String) : Diagnostic :=
  atLine "prose" pos.line s!"{message} (column {pos.column + 1})"

/-- The line a justification's layout is measured from, and its indentation: a sentence's own
claim is measured from the sentence's first line; a later link or a consequence, which begins its
own line, from that line. `lines` are the file's. -/
def layoutBase (fileMap : FileMap) (lines : List String) (sentence : Syntax)
    (enclosing? : Option Syntax := none) : Nat × Nat :=
  let from_ := match enclosing? with
    | some s => if s.getPos?.isSome then s else sentence
    | none => sentence
  let line := (position fileMap (from_.getPos?.getD 0).byteIdx).line
  (line, (lines[line - 1]!.toList.takeWhile (· == ' ')).length)

/--
Layout violations of a justification: `:=` must begin its own line, and every line of the
justification must be indented more deeply than its sentence.
-/
def layoutProblems (source : String) (sentence : Syntax) (justification : Syntax)
    (enclosing? : Option Syntax := none) : List Diagnostic := Id.run do
  let bytes := source.toUTF8
  let fileMap := FileMap.ofString source
  let lines := source.splitOn "\n"
  let (_, column) := layoutBase fileMap lines sentence enclosing?
  let start := (justification[0].getPos?.getD 0).byteIdx
  let stop := (justification.getTailPos?.getD 0).byteIdx
  let at_ := position fileMap start
  let mut problems := []
  unless blank bytes (lineStart bytes start) start do
    problems := problems ++ [atLine "layout" at_.line "`:=` does not begin its own line"]
  for line in [at_.line : (position fileMap stop).line + 1] do
    let text := lines[line - 1]!.toList
    let indent := (text.takeWhile (· == ' ')).length
    if !text.all Char.isWhitespace && indent ≤ column then
      problems := problems ++
        [atLine "layout" line "justification is not indented more deeply than its sentence"]
  return problems

/-- The lines that violate chain alignment, as used by the annotation oracle. -/
def misalignedChains (env : Environment) (fileMap : FileMap) (stx : Syntax) : Array Nat :=
  (chainAlignmentProblems env fileMap stx).map ChainAlignmentProblem.line

/-- What the declarations of a file rest on (`ArtaReader.Cited`): each with the axioms it uses beyond
the standard three, which fail the check, and each theorem with what its statement says it rests
on, its cited parameters and the conjectures it supposes, and the discharges its proof uses. -/
structure Standings where
  /-- Each declaration with the axioms it uses beyond the standard ones. -/
  nonstandard : Array (Name × Array Name) := #[]
  /-- Each theorem with the imported chunk theorems its proof uses. -/
  chunks : Array (Name × Array Name) := #[]
  /-- Each theorem or instance that rests on a cited result or a conjecture, in order of name, with
  its standing and the discharges it uses, each with the cited result it proves. -/
  theorems : Array (Name × Arta.Cited.Standing × Array (Name × Name)) := #[]
  /-- In a book, each declaration with what the scope guarantee found in it: what it is refused
  for, and the theories and plumbing it uses (`Arta.Prerequisites.Scope.judgeModule`). -/
  scope : Array (Name × Arta.Prerequisites.Judgement) := #[]
  /-- The descriptions of the theories and plumbing of the book's scope, by index, and each
  refusal's message. -/
  theories : Array Arta.Prerequisites.Theory := #[]
  plumbing : Array Arta.Prerequisites.Plumbing := #[]
  refusals : Array (Name × String) := #[]
  /-- Each numbered result of the file that uses a later one, or the library's version of one,
  against the counterparts its imports declare (`ArtaReader.Counterparts`). -/
  order : Array Arta.Counterparts.Violation := #[]

/-- Whether `name` is a declaration whose standing `arta-lean check` reports: a theorem or an
instance of the file, private or not, not a generated one and not a cited class's field, which
states the citation. -/
def reportedDeclaration (env : Environment) (name : Name) (info : ConstantInfo) : MetaM Bool := do
  if Arta.Prerequisites.isGeneratedAuxiliary env name then return false
  if let some structure_ := env.getProjectionStructureName? name then
    if Arta.Cited.isCitedClass env structure_ then return false
  return info matches .thmInfo _ || (← Meta.isInstance name)

/-- What the declarations of this file rest on (`Standings`). Read from each theorem's type: its
cited parameters and supposed conjectures, which replace the axioms a cited result once was. -/
def standings (env : Environment) : IO Standings := do
  let ctx : Core.Context := { fileName := "arta-lean", fileMap := default }
  let run {α : Type} (x : MetaM α) : IO α := do
    let ((a, _), _) ← (x.run {} {}).toIO ctx { env }
    return a
  let mut found : Standings := {}
  let local_ := (env.constants.map₂.toList.map (·.1)).toArray.qsort Name.lt
  for (name, axioms) in Arta.axiomInventory env local_ do
    -- Visibility and compiler naming affect presentation, never the file's axiom audit.
    let extra := axioms.filter (!Arta.Cited.standardAxioms.contains ·)
    unless extra.isEmpty do
      found := { found with nonstandard := found.nonstandard.push (name, extra.qsort Name.lt) }
    let some info := env.find? name | continue
    unless ← run (reportedDeclaration env name info) do continue
    let chunks ← run (Arta.Prerequisites.chunkTheoremsUsed name)
    unless chunks.isEmpty do
      found := { found with chunks := found.chunks.push (name, chunks) }
    let standing ← run (Arta.Cited.standingOf info.type)
    let discharges := Arta.Cited.dischargesUsed env name
    if standing != {} || !discharges.isEmpty then
      found := { found with theorems := found.theorems.push (name, standing, discharges) }
  -- The scope guarantee, in a book: every declaration judged against what its imports provide.
  let (judged, theories, plumbing, refusals) ← run do
    let scope ← Arta.Prerequisites.scope
    let judged ← scope.judgeModule
    let refusals ← judged.flatMapM fun (decl, judgement) =>
      judgement.refusals.mapM fun refusal => do
        let what := Arta.Identification.reportedName env decl
        let message ← scope.refusalMessage m!"`{what}`" #[refusal]
        return (decl, ← message.toString)
    -- An adoption's equations share its sentence, so one refusal of theirs is reported once.
    let refusals := refusals.foldl (init := #[]) fun kept (decl, message) =>
      if kept.any (·.2 == message) then kept else kept.push (decl, message)
    return (judged, scope.theories, scope.plumbing, refusals)
  let order ← run (Arta.Counterparts.violations fun name => (env.getModuleIdxFor? name).isNone)
  return { found with scope := judged, theories, plumbing, refusals, order }

/-- `n` things, named in the singular `one`: "1 theorem", "2 theorems". -/
def countOf (n : Nat) (one : String) : String :=
  s!"{n} {one}{if n == 1 then "" else "s"}"

/-- The judgements of `judged` under the names a report gives them
(`Arta.Identification.reportedName`), in order of first appearance: an adoption's equations,
each an internal declaration, are reported together under the sentence that adopts it. -/
def reportedJudgements (env : Environment)
    (judged : Array (Name × Arta.Prerequisites.Judgement)) :
    Array (String × Arta.Prerequisites.Judgement) :=
  judged.foldl (init := #[]) fun merged (name, judgement) =>
    let label := Arta.Identification.reportedName env name
    match merged.findIdx? (·.1 == label) with
    | some i => merged.modify i fun (_, earlier) => (label, earlier.union judgement)
    | none => merged.push (label, judgement)

/-- The lines before the verdict of a book that say what each declaration uses beyond its imports'
results: the theories, plumbing and identification conventions it relies on. -/
def scopeLines (env : Environment) (found : Standings) : List String :=
  (reportedJudgements env found.scope).toList.filterMap fun (label, judgement) =>
    let theories := judgement.theories.toList.mergeSort.filterMap fun i =>
      found.theories[i]?.map fun t =>
        let procedures := if t.procedures.isEmpty then "" else
          s!"{", ".intercalate (t.procedures.toList.map toString)}; "
        s!"{t.description} ({procedures}{t.chunk})"
    let plumbing := judgement.plumbing.toList.mergeSort.filterMap fun i =>
      found.plumbing[i]?.map fun p => s!"{p.description} ({p.chunk})"
    let identifications := Arta.Identification.adoptionDescriptions env
      judgement.identifications
    let clauses := (if theories.isEmpty then [] else [s!"uses {", ".intercalate theories}"]) ++
      (if plumbing.isEmpty then [] else [s!"rests on {", ".intercalate plumbing}"]) ++
      (if identifications.isEmpty then [] else
        [s!"under identifications {", ".intercalate identifications}"])
    if clauses.isEmpty then none
    else some s!"  {label}: {"; ".intercalate clauses}"

/-- What the passes line says of what the file's theorems rest on, after the axioms, and the lines
before it, one for each theorem that rests on a cited result or a conjecture: what it cites, with
each citation, what it supposes, and each discharge its proof uses, with what it proves. -/
def standingLines (env : Environment) (found : Standings) : String × List String :=
  let citing := found.theorems.filter (!·.2.1.cited.isEmpty)
  let supposing := found.theorems.filter (!·.2.1.conjectures.isEmpty)
  let proved := found.theorems.filter (!·.2.2.isEmpty)
  -- "1 theorem rests on …", "2 theorems rest on …".
  let part (n : Nat) (verb rest : String) : List String :=
    if n == 0 then [] else [s!"{countOf n "theorem"} {verb}{if n == 1 then "s" else ""} {rest}"]
  let parts := part citing.size "rest" "on cited results" ++
    part supposing.size "suppose" "conjectures" ++ part proved.size "use" "proved citations" ++
    part found.chunks.size "use" "chunk theorems"
  let summary := if parts.isEmpty then "" else "; " ++ ", ".intercalate parts
  let cited (cls : Name) : String :=
    let text := (Arta.Cited.citation? env cls).map (fun c =>
      s!" ({c.text}{if c.data then ", a notion" else ""})") |>.getD ""
    s!"{cls}{text}"
  let line (name : Name) (standing : Arta.Cited.Standing) (discharges : Array (Name × Name)) :=
    let clauses :=
      (if standing.cited.isEmpty then [] else
        [s!"cites {", ".intercalate (standing.cited.toList.map cited)}"]) ++
      (if standing.conjectures.isEmpty then [] else
        [s!"supposes {", ".intercalate (standing.conjectures.toList.map toString)}"]) ++
      (if discharges.isEmpty then [] else
        [s!"uses {", ".intercalate (discharges.toList.map fun (cls, inst) =>
          s!"{cited cls}, proved by {inst}")}"])
    s!"  {privateToUserName name}: {"; ".intercalate clauses}"
  (summary, (found.theorems.toList.map fun (name, standing, discharges) =>
    line name standing discharges) ++
    (found.chunks.toList.map fun (name, chunks) =>
      s!"  {privateToUserName name}: uses chunk theorems \
        {", ".intercalate (chunks.toList.map toString)}") ++
    scopeLines env found)

/-- What the passes line says of the file's transcriptions that state their library result at an
instance of their universe parameters, more generally than it (`Arta.Transcription.Instantiation`),
and a line for each, with that instance. -/
def instantiationLines (env : Environment) : String × List String :=
  let found := Arta.Transcription.instantiations.getState env
  let summary := if found.isEmpty then "" else
    s!"; {countOf found.size "transcription"} more general than {if found.size == 1 then "its"
      else "their"} source"
  let instance_ (levels : List (Name × Level)) : String :=
    ", ".intercalate (levels.map fun (param, level) => s!"{param} := {level}")
  (summary, found.toList.map fun i =>
    s!"  {privateToUserName i.decl}: transcribes {privateToUserName i.result}, its statement at \
      {instance_ i.levels}")

def erase (path : System.FilePath) (setup : FileSetup) : IO UInt32 := do
  let source := SourceFile.ofString (← IO.FS.readFile path)
  let (state, messages, _) ← elaborate path setup
  let errors ← printErrors path messages
  if errors > 0 then return ← finish path.toString 1 s!"{countOf errors "error"}; no erasure written"
  let bytes := source.normalized.toUTF8
  let ranges := state.commands.flatMap (sentences state.commandState.env) |>.filterMap fun s =>
    s.justification?.map fun justification =>
      let (start, stop) := justificationRange bytes justification
      (source.rawOffset start, source.rawOffset stop)
  IO.print (remove source.raw ranges)
  finish path.toString 0 s!"{countOf ranges.size "justification"} erased"

/-- Where a justification is, as byte offsets into its file: its `:=`, the end of the `:=`, where
its text begins, and the end of its last token, where its text ends. -/
structure Extent where
  assign : Nat
  body : Nat
  stop : Nat

/-- The extent of `justification`, a `:= j` node. -/
def Extent.of (justification : Syntax) : Extent :=
  { assign := (justification[0].getPos?.getD 0).byteIdx
    body := (justification[0].getTailPos?.getD 0).byteIdx
    stop := (justification.getTailPos?.getD 0).byteIdx }

/-- The phases the file's commands declare, `set_option arta.phase "…"` alone or around a
command, in order and without repeats, read from the parse tree. -/
partial def declaredPhases (commands : Array Syntax) : Array String :=
  commands.foldl (init := #[]) fun found command => go command found
where
  /-- The phases `stx` declares, after `found`: a `set_option` of the phase, or one of the
  commands of `set_option … in`. -/
  go (stx : Syntax) (found : Array String) : Array String :=
    if stx.isOfKind ``Lean.Parser.Command.set_option &&
        stx[1].getId.eraseMacroScopes == `arta.phase then
      match stx[3].isStrLit? with
      | some phase => if found.contains phase then found else found.push phase
      | none => found
    else if stx.isOfKind ``Lean.Parser.Command.in then
      stx.getArgs.foldl (fun found child => go child found) found
    else found

/-- Text, a docstring or a justification, as one line. -/
def oneLine (doc : String) : String :=
  " ".intercalate ((doc.split Char.isWhitespace).toList.map (·.toString) |>.filter (!·.isEmpty))

/-- The value an `optionValue` node writes, as an option's value: a string, a number, or a
Boolean. -/
def optionValueOf? (value : Syntax) : Option DataValue :=
  match value.isStrLit?, value.isNatLit? with
  | some s, _ => some (.ofString s)
  | _, some n => some (.ofNat n)
  | _, _ => match (value.find? Syntax.isAtom).map (·.getAtomVal) with
    | some "true" => some (.ofBool true)
    | some "false" => some (.ofBool false)
    | _ => none

/-- Whether `value?` is the default of the option `name`, as it is declared. -/
def isDefaultValue (name : Name) (value? : Option DataValue) : IO Bool := do
  let decls ← getOptionDecls
  let some decl := decls.find? name | return false
  return value? == some decl.defValue

/-- The options of `arta` that are no opt-out whatever their value: under none of them does a check
pass what it refuses at the default. -/
def neutralOptions : List Name := [
  -- The check uses no cached result.
  `arta.cache,
  -- These only write down what the reader did.
  `arta.costLog, `arta.syntaxDump, `arta.names.trace, `arta.scopes.export, `arta.structures.trace,
  `arta.certify.progress, `arta.draftDiagnose,
  -- A sentence without a justification is refused, whatever a draft finds for it.
  `arta.draftHeartbeats, `arta.draftSearchHeartbeats,
  -- The search for a witness has at least its default to spend, and with more it refuses more.
  `arta.junkWitnessHeartbeats,
  -- A walk that reaches this limit gives no verdict.
  `arta.junkValueWalkHeartbeats,
  -- A verdict counts every failure as one, so none is collected (`Arta.deciding`).
  `arta.collectFailures]

/-- Whether setting the option `name` to `value?` opts out of a check: any option of `arta` but the
`neutralOptions`, at a value other than its default. Strict prose only adds checks, so turning it on
is no opt-out, and turning it off is one where it is in force (`strictHere`), although `false` is its
default. -/
def isOptOut (name : Name) (value? : Option DataValue) (strictHere : Bool) : IO Bool := do
  if !(`arta).isPrefixOf name || neutralOptions.contains name then return false
  if name == `arta.prose.strict then
    return value? != some (.ofBool true) && (strictHere || value? != some (.ofBool false))
  return !(← isDefaultValue name value?)

/-- The opt-outs among `options`, those the project sets for every file, as a verdict names them. -/
def projectOptOuts (options : Options) : IO (Array String) := do
  let mut found := #[]
  for (name, value) in options do
    if ← isOptOut name (some value) (strictHere := false) then found := found.push (name, value)
  return (found.qsort fun a b => a.1.toString < b.1.toString).map fun (name, value) =>
    let shown := match value with
      | .ofString text => text.quote
      | value => toString value
    s!"  opt-out, set by the lakefile: {name} = {shown}"

/-- The opt-outs a file declares, each with its line and its source as written: every
`set_option arta.…` that is one (`isOptOut`), as a command, around a command, inside a proof, or
inside re-parsed definition and structure text (`Arta.Spelling.readTexts`); and every waiver of a
check given as an attribute, `@[degenerate_witness "…"]` or `@[junk_ok "…"]`. Read from the parse
trees, so that no message guard hides one; `arta-lean check` names each one with its verdict. An
option set any other way is missed, as by Mathlib's `sudo set_option` or by an imported macro.
Strict prose is in force under `--prose-strict` or the project's own option (`proseStrict`), or in
an enclosing strict scope. -/
partial def optOutsIn (source : String) (fileMap : FileMap) (commands : Array Syntax)
    (proseStrict : Bool := false) (scopedTrees : Array (Bool × Syntax) := #[]) :
    IO (Array (Nat × String)) := do
  let found : IO.Ref (Array (Nat × Nat × String)) ← IO.mkRef #[]
  let text (stx : Syntax) : String :=
    match stx.getPos?, stx.getTailPos? with
    | some start, some stop => oneLine (String.Pos.Raw.extract source start stop)
    | _, _ => toString stx
  let posOf (stx : Syntax) : Nat := (stx.getPos?.getD 0).byteIdx
  let line (stx : Syntax) : Nat := (position fileMap (posOf stx)).line
  let record (pos ln : Nat) (shown : String) : IO Unit :=
    found.modify fun items =>
      if items.any (fun (p, _, s) => p == pos && s == shown) then items
      else items.push (pos, ln, shown)
  let rec go (strictHere : Bool) (stx : Syntax) : IO Unit := do
    if stx.isOfKind ``Lean.Parser.Command.set_option || stx.isOfKind ``Lean.Parser.Tactic.set_option ||
        stx.isOfKind ``Lean.Parser.Term.set_option then
      let name := stx[1].getId.eraseMacroScopes
      if ← isOptOut name (optionValueOf? stx[3]) (proseStrict || strictHere) then
        let shown := if stx.isOfKind ``Lean.Parser.Command.set_option then stx
          else mkNullNode (stx.getArgs.extract 0 4)
        record (posOf stx) (line stx) (text shown)
    if stx.isOfKind ``Lean.Parser.Term.attrInstance then
      let attr := stx[1]
      if attr.isOfKind ``Arta.degenerateWitnessAttr || attr.isOfKind ``Arta.junkOkAttr then
        record (posOf stx) (line stx) s!"@[{text stx}]"
    if stx.isOfKind ``Lean.Parser.Command.in &&
        stx[0].isOfKind ``Lean.Parser.Command.set_option then
      go strictHere stx[0]
      let next := (Arta.Prose.scopedStrict? stx).map (·.1) |>.getD strictHere
      go next stx[2]
    else if stx.isOfKind ``Lean.Parser.Term.set_option ||
        stx.isOfKind ``Lean.Parser.Tactic.set_option then
      let args := stx.getArgs
      let next := (Arta.Prose.scopedStrict? stx).map (·.1) |>.getD strictHere
      for child in args.pop do go strictHere child
      if h : args.size > 0 then go next args[args.size - 1]
    else
      for child in stx.getArgs do go strictHere child
  let roots := if scopedTrees.isEmpty then commands.map (proseStrict, ·) else scopedTrees
  for (strictHere, tree) in roots do go strictHere tree
  let items := (← found.get).qsort fun (p₁, l₁, _) (p₂, l₂, _) =>
    p₁ < p₂ || (p₁ == p₂ && l₁ < l₂)
  return items.map fun (_, ln, s) => (ln, s)

/-- The failures for the obligations that elaboration discharged without a justification
(`Arta.unjustifiedObligations`): one for each place, in the order of the source, with the
justification a draft found there, if any; except where the parse tree already shows the
sentence, one of `missing`, to have no justification. -/
def unjustifiedFailures (fileMap : FileMap) (missing : Array Syntax)
    (recorded : Array Arta.UnjustifiedObligation) : Array Diagnostic := Id.run do
  let within (position : String.Pos.Raw) (stx : Syntax) : Bool :=
    match stx.getPos?, stx.getTailPos? with
    | some start, some stop => start.byteIdx ≤ position.byteIdx && position.byteIdx < stop.byteIdx
    | _, _ => false
  let reported (o : Arta.UnjustifiedObligation) : Bool :=
    o.position?.any fun p => missing.any (within p)
  let places := (recorded.filter (!reported ·)).map (·.position?)
  let places := places.toList.eraseDups.toArray.qsort fun a b =>
    (a.map (·.byteIdx)).getD 0 < (b.map (·.byteIdx)).getD 0
  return places.map fun place =>
    let line := (place.map fun p => (position fileMap p.byteIdx).line).getD 0
    let where_ := if place.isSome then "this obligation" else "an obligation without a place in the source"
    atLine "obligation" line <| match recorded.findSome? fun o => if o.position? == place then o.draft? else none with
    | some draft => s!"{where_} is not justified: `{oneLine draft}` proves it"
    | none => s!"{where_} is not justified"

/-- `, ` and the convention's defining equation, as a report shows it; empty if none is registered. -/
def conventionEquationText (env : Environment) (name : String) : IO String := do
  let ctx : Core.Context := { fileName := "arta-lean check", fileMap := default }
  match Arta.Junk.findConvention? env name with
  | some c =>
    let shown : MetaM String := do
      return toString (← Meta.ppExpr (← getConstInfo c.equation).type)
    let (text, _) ← (shown.run').toIO ctx { env }
    return s!", {text}"
  | none => return ""

/-- The lines `arta-lean check` gives the registered conventions the file cites, `uses` (with
the declarations citing each, `conventionUses`): each convention, its defining equation, and the
declarations that rely on it, in the order first found. -/
def conventionLines (env : Environment) (uses : Array (String × Name)) : IO (List String) := do
  (uses.map (·.1)).toList.eraseDups.mapM fun name => do
    let convention? := Arta.Junk.findConvention? env name
    -- The defining equation cites its own convention; it is shown as the equation, not a use.
    let decls := (uses.filter fun (n, d) => n == name && convention?.all (·.equation != d)).map
      (fun (_, d) => toString (privateToUserName d))
    let equation ← conventionEquationText env name
    let relying := if decls.isEmpty then "" else
      s!"; relied on by {", ".intercalate decls.toList.eraseDups}"
    return s!"  convention: {name}{equation}{relying}"

/-! ## Conventions reached

A registered convention a declaration does not cite can still stand behind it: its statement or
proof reaches, through book helpers and chunk results, chunk theorems' proofs included, a declaration
that cites the convention. The walk is a dependency walk, so it over-approximates reliance: a proof
that applies a lemma only at ordinary values reaches the lemma's convention all the same. -/

/-- A registered convention a declaration reaches: the constant its shortest route goes through
next, and the route's length. A declaration citing the convention has neither. -/
structure ReachedConvention where
  name : String
  next? : Option Name := none
  steps : Nat := 0
  deriving Inhabited

/-- What each constant reaches, for one file. Constants do not change once declared, so entries
stay valid as the file's environment grows. -/
abbrev ConventionReach := Std.HashMap Name (Array ReachedConvention)

initialize conventionReach : IO.Ref ConventionReach ← IO.mkRef {}

/-- The constants `info`'s statement and proof mention. An inductive type's statement includes its
constructors', and a constructor's or recursor's is read from its type, so the walk has no cycle. -/
def statementAndProofConstants (env : Environment) (info : ConstantInfo) : Array Name :=
  match info with
  | .ctorInfo v => #[v.induct]
  | .recInfo v => v.all.toArray
  | .inductInfo v =>
    let types := (v.all.toArray.filterMap env.find?).flatMap fun family =>
      match family with
      | .inductInfo w =>
        #[family.type] ++ (w.ctors.toArray.filterMap env.find?).map (·.type)
      | _ => #[family.type]
    (types.flatMap (·.getUsedConstants)).filter (!v.all.contains ·)
  | _ =>
    info.type.getUsedConstants ++
      ((info.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])

/-- `found` with `reached`, keeping each convention's shorter route. -/
def ReachedConvention.mergeInto (reached : ReachedConvention) (found : Array ReachedConvention) :
    Array ReachedConvention :=
  match found.findIdx? (·.name == reached.name) with
  | none => found.push reached
  | some i => if reached.steps < found[i]!.steps then found.set! i reached else found

/-- Every registered convention `name` reaches. The walk reads this file's declarations and those of
imported books and chunks; it stops at any other module, where no convention can be cited. -/
partial def conventionsReached (env : Environment) (name : Name) :
    StateM ConventionReach (Array ReachedConvention) := do
  if let some known := (← get)[name]? then return known
  let cited := (Arta.Junk.citedConventions env name).filterMap fun convention =>
    (Arta.Junk.findConvention? env convention).map fun _ => { name := convention }
  let some info := env.find? name | return cited
  let followed := match env.getModuleIdxFor? name with
    | none => true
    | some index =>
      (Arta.Prerequisites.libraries.getState env).contains env.header.moduleNames[index.toNat]!
  unless followed do return cited
  modify (·.insert name cited)
  let found ← (statementAndProofConstants env info).foldlM (init := cited) fun found used => do
    let through ← conventionsReached env used
    return through.foldl (init := found) fun found reached =>
      ReachedConvention.mergeInto { reached with next? := some used, steps := reached.steps + 1 } found
  modify (·.insert name found)
  return found

/-- The conventions `decl` reaches and does not itself cite. -/
def conventionsReachedUncited (env : Environment) (decl : Name) :
    StateM ConventionReach (Array ReachedConvention) :=
  return (← conventionsReached env decl).filter (·.steps > 0)

/-- Run `walk` on this file's memo, keeping what it learned. -/
def withConventionReach {α : Type} (walk : StateM ConventionReach α) : IO α := do
  let (result, memo) := walk.run (← conventionReach.get)
  conventionReach.set memo
  return result

/-- How a report names a constant on a route, omitting generated auxiliaries except an adoption's
equation, which is named by its sentence. Source names are displayed regardless of spelling. -/
def routeStepName? (env : Environment) (name : Name) : Option String :=
  if Arta.Prerequisites.isGeneratedAuxiliary env name &&
      (Arta.Identification.adoptionFor? env name).isNone
  then none
  else some (Arta.Identification.reportedName env name)

/-- The constants after `from_` on its recorded route to `convention`. -/
def routeTo (memo : ConventionReach) (convention : String) : Nat → Name → List Name
  | 0, _ => []
  | fuel + 1, from_ =>
    match ((memo[from_]?).getD #[]).find? (·.name == convention) with
    | some { next? := some next, .. } => next :: routeTo memo convention fuel next
    | _ => []

/-- The lines `arta-lean check` gives the registered conventions the file's declarations reach and do
not cite: for each, one route, from the first declaration in the file that reaches it. -/
def reachedConventionLines (env : Environment) (declarations : Array Name) : IO (List String) := do
  let readers := declarations.filter fun decl => (routeStepName? env decl).isSome
  let firstReachers ← withConventionReach <| readers.foldlM (init := #[]) fun found decl => do
    let reached ← conventionsReachedUncited env decl
    return reached.foldl (init := found) fun found convention =>
      if found.any (·.1.name == convention.name) then found else found.push (convention, decl)
  let memo ← conventionReach.get
  firstReachers.toList.mapM fun (convention, decl) => do
    let steps := (routeTo memo convention.name convention.steps decl).filterMap (routeStepName? env)
    let through := if steps.isEmpty then "" else s!" through {", then ".intercalate steps}"
    return s!"  convention reached: {convention.name}{← conventionEquationText env convention.name}; \
      by {Arta.Identification.reportedName env decl}{through}"

/-- `x` run in `env`, without a heartbeat limit. -/
def runMetaIn {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "arta-lean", fileMap := default, maxHeartbeats := 0 }
  let ((a, _), _) ← (x.run {} {}).toIO ctx { env }
  return a

/-- The line where `decl` is declared, or 0. -/
def declarationLine (env : Environment) (decl : Name) : IO Nat :=
  runMetaIn env do
    let ranges ← findDeclarationRanges? decl
    return ranges.map (·.range.pos.line) |>.getD 0

/-- `elaborateWith`, for a command that gives a verdict on the file. If nothing failed, Lean's kernel
is asked again about every declaration that the file adds (`Arta.KernelCheck.refusals`), and what
it does not accept joins the messages as an error, at the declaration or else at the command that
added it. -/
def elaborateForVerdict {α : Type} (path : System.FilePath) (setup : FileSetup)
    (commands : IO.Ref MessageLog → Frontend.FrontendM α) (input? : Option String := none) :
    IO (Frontend.State × MessageLog × α) :=
  elaborateWith path setup (input? := input?) fun messages => do
    let imports := (← Frontend.getCommandState).env
    commandEnvironments.set (some #[])
    let (found, environments) ← try
      let found ← commands messages
      pure (found, (← commandEnvironments.get).getD #[])
    finally
      commandEnvironments.set none
    unless (← messages.get).hasErrors do
      let final := (← Frontend.getCommandState).env
      let { fileName, fileMap, .. } ← Frontend.getInputContext
      for refusal in ← Arta.KernelCheck.refusals imports environments final do
        let line ← (refusal.declaration?.map (declarationLine final)).getD (pure 0)
        let pos := if line != 0 then ⟨line, 0⟩
          else fileMap.toPosition (refusal.command.getPos?.getD 0)
        messages.modify (·.add { fileName, pos, data := refusal.message })
    return found

/-- A linter and the independent reader can report the same refusal. Keep the
reader's code at the original position, even if the linter ran more than once. -/
private def recordRefusal (failures : Array Diagnostic) (refusal : Diagnostic) : Array Diagnostic :=
  let generic := { refusal with code := "frontend" }
  if failures.contains generic then
    failures.map fun d => if d == generic then refusal else d
  else failures.push refusal

def check (path : System.FilePath) (setup : FileSetup)
    (certify : Bool := certificationPipelineComplete) (junk : Arta.Junk.Mode := .fail)
    (notABook : Bool := false) : IO CheckResult := do
  let raw ← IO.FS.readFile path
  let source := raw.crlfToLf
  let pending ← IO.mkRef (pure () : IO Unit)
  let reading? ← match ← IO.getEnv "ARTA_READING_THEOREM", ← IO.getEnv "ARTA_READING_DIR" with
    | some name, some dir => pure (some (name.toName, System.FilePath.mk dir, SourceFile.ofString raw, pending))
    | _, _ => pure none
  Arta.unjustifiedObligations.set (some #[])
  acknowledgedJunk.set #[]
  conventionUses.set #[]
  fileDeclarations.set #[]
  conventionReach.set {}
  reportedJunk.set #[]
  spellingRefusals.set #[]
  proseFindings.set #[]
  optOutTrees.set #[]
  setupRefusals.set #[]
  admissionEchoes.set #[]
  -- The reader's check depends on the artifact alone, never on results computed before it.
  Arta.cacheDisabled.set true
  let (state, messages, validation) ←
    elaborateForVerdict path setup (input? := some raw)
      (processCommands true (certify := certify) (junk := junk) (reading? := reading?))
  let fileMap := FileMap.ofString source
  -- Command checks also run on Lean's recovery terms. Only a complete frontend
  -- supplies the author's whole file to validation and scope.
  let frontendPassed := !messages.hasErrors
  if frontendPassed then (← pending.get)
  let exhaustedFrontend := messages.toList.findSome? fun msg =>
    if msg.severity == .error then (Arta.ResourceLimit.ofMessage? msg.data).map (·, msg) else none
  if let some (limit, message) := exhaustedFrontend then
    return exhaustedCheck .author path.toString
      [("frontend", "failed"), ("validation", "unreached"), ("scope", "unreached")]
      limit (atLine limit.code message.pos.line (← message.data.toString))
  if let some message := messages.toList.find? (·.data.hasTag (· == ambiguousModule)) then
    return {
      mode := .author, target := path.toString, scope := "scope unchecked", qualifications := []
      stages := [("frontend", "failed"), ("validation", "unreached"), ("scope", "unreached")]
      reasons := [atLine "ambiguous-module" message.pos.line (← message.data.toString)]
      outcome := .defective, summary := countOf 1 "error" }
  let validationLimit := if frontendPassed then validation.limit else none
  if let some (limit, ref, message) := validationLimit then
    let line := (position fileMap (ref.getPos?.getD 0).byteIdx).line
    return exhaustedCheck .author path.toString
      [("frontend", "passed"), ("validation", "failed"), ("scope", "unreached")]
      limit (atLine limit.code line (← message.toString))
  let mut validationFailed := !validation.mismatches.isEmpty
  let unjustified := (← Arta.unjustifiedObligations.get).getD #[]
  let phases := declaredPhases state.commands
  unless phases.all (· == Arta.Phase.native.name) do
    IO.eprintln s!"{path}: phase: {", ".intercalate phases.toList}"
  let all := state.commands.flatMap (sentences state.commandState.env)
  let mut failures : Array Diagnostic := #[]
  let noDeclarations := state.commandState.env.constants.map₂.isEmpty
  for s in all do
    let line := (position fileMap (s.stx.getPos?.getD 0).byteIdx).line
    match s.justification? with
    | none =>
      validationFailed := true
      failures := failures.push <| atLine "obligation" line "sentence has no justification"
    | some j =>
      let problems := layoutProblems source s.stx j s.sentence?
      unless problems.isEmpty do validationFailed := true
      failures := failures ++ problems.toArray
  -- An obligation a sentence carries only sometimes is known from elaboration, which records
  -- the ones it drafted or admitted, outside every message and option the file could suppress.
  unless unjustified.isEmpty do validationFailed := true
  failures := failures ++ unjustifiedFailures fileMap
    ((all.filter (·.justification?.isNone)).map (·.stx)) unjustified
  for issue in state.commands.flatMap (chainAlignmentProblems state.commandState.env fileMap) do
    validationFailed := true
    failures := failures.push <| atLine "alignment" issue.line issue.message
  for message in messages.toList do
    if message.severity == .error then
      let detail ← message.data.toString
      let prose := detail.startsWith "prose:"
      let failure := if prose then proseFailure message.pos detail
        else if message.data.hasTag (· == Arta.KernelCheck.refusal) then
          atLine "kernel" message.pos.line detail
        else atLine "frontend" message.pos.line detail
      unless prose && failures.contains failure do failures := failures.push failure
  -- Prose warnings are reader output; strict errors survive guards and appear only once.
  for finding in ← proseFindings.get do
    let pos := position fileMap (finding.ref.getPos?.getD 0).byteIdx
    let detail := s!"line {pos.line}: {finding.message}"
    if !finding.rule.isError then
      IO.eprintln s!"  note: {detail}"
    else if finding.strict then
      validationFailed := true
      let detail := proseFailure pos finding.message
      unless failures.contains detail do failures := failures.push detail
    else
      IO.eprintln s!"  warning: {detail}"
  -- The reader sees refusals even inside guards and above the book declaration.
  for (ref, why) in ← spellingRefusals.get do
    validationFailed := true
    let failure := atLine "spelling" (position fileMap (ref.getPos?.getD 0).byteIdx).line why
    failures := recordRefusal failures failure
  let env := state.commandState.env
  let kind := Arta.Prerequisites.libraryKindOf env
  if let some kind := kind then
    for refusal in ← setupRefusals.get do
      unless refusal.appliesTo kind do continue
      validationFailed := true
      let line := (position fileMap (refusal.ref.getPos?.getD 0).byteIdx).line
      failures := recordRefusal failures (atLine "setup" line refusal.message)
  let found ← standings env
  unless found.nonstandard.isEmpty do validationFailed := true
  let missingBook := kind.isNone && !notABook
  let hasAdmission := found.nonstandard.any (·.2.contains ``sorryAx)
  let scopeStage :=
    if !frontendPassed || hasAdmission || validation.discardedProof then "unreached"
    else if missingBook || !found.refusals.isEmpty || !found.order.isEmpty then "failed"
    else if kind == some .book then "passed" else "unchecked"
  let echoes ← admissionEchoes.get
  for (ref, why) in validation.mismatches do
    if hasAdmission && echoes.contains (ref, why) then continue
    let line := (position fileMap (ref.getPos?.getD 0).byteIdx).line
    let direct := why.startsWith "the check could not validate this command:" ||
      why.startsWith "the check cannot validate an anonymous `example`:" ||
      why.startsWith "the certified check " || why.startsWith "junk value:" ||
      why.startsWith "the junk-value check "
    -- The native validator can independently find exactly the elaborator's error.
    unless failures.any (fun d => d.span.any (·.line == line) && d.message == why) do
      let detail := if direct then why else s!"the proof does not correspond to its text: {why}"
      failures := failures.push (atLine "validation" line detail)
  -- ArtaReader text is a book's: outside one it would
  -- be held to no scope, and its verdict would claim nothing about what its proofs use. A test or
  -- a draft that is not a book says so with `--not-a-book`, and its verdict says the scope was not
  -- checked.
  if missingBook then
    failures := failures.push <| atLine "book-required" 1 "this file is missing a book declaration: declare `arta_book` in \
      its namespace, or check it with `--not-a-book`, which labels the draft scope unchecked"
  -- A cited result is a parameter, never an axiom: any axiom beyond the standard three fails.
  for (name, extra) in found.nonstandard do
    let other := extra.filter (· != ``sorryAx)
    unless other.isEmpty do
      failures := failures.push <| atLine "axioms" (← declarationLine env name) s!"{privateToUserName name} depends on nonstandard axioms {other}"
    if extra.contains ``sorryAx then
      -- Only Lean's synthetic recovery admission, with a root error in this declaration,
      -- is an echo. An explicit or hidden admission always keeps its own refusal.
      let recovered ← runMetaIn env do
        let info ← getConstInfo name
        let value := (info.value? (allowOpaque := true)).getD info.type
        let some ranges ← findDeclarationRanges? name | return false
        -- A referenced admitted result is independent of this declaration's recovery error.
        for dependency in info.type.getUsedConstants ++ value.getUsedConstants do
          if dependency != ``sorryAx && (← collectAxioms dependency).contains ``sorryAx then
            return false
        return !info.type.hasNonSyntheticSorry && !value.hasNonSyntheticSorry &&
          (info.type.hasSyntheticSorry || value.hasSyntheticSorry) &&
          messages.toList.any (fun m => m.severity == .error &&
            ranges.range.pos.line ≤ m.pos.line && m.pos.line ≤ ranges.range.endPos.line)
      unless recovered do
        let line ← declarationLine env name
        failures := failures.push <| atLine "admission" line s!"{privateToUserName name}: the actual source proof contains an admission; finish the proof"
  -- The scope guarantee: each declaration of a book uses only what its imports provide.
  for (decl, message) in found.refusals do
    let line ← declarationLine env decl
    failures := failures.push (atLine "scope" line message)
  -- Book order: a numbered result uses no later one, nor the library's version of one.
  for violation in found.order do
    let line ← declarationLine env violation.result
    failures := failures.push (atLine "order" line violation.text)
  -- With `--junk=report`, the unacknowledged junk values, which do not decide the verdict.
  let reported ← (← reportedJunk.get).mapM fun (ref, why) => do
    let line := (position fileMap (ref.getPos?.getD 0).byteIdx).line
    return s!"  reported, not failed (--junk=report): line {line}: {why}"
  let reportedSummary := match reported.size with
    | 0 => ""
    | 1 => "; 1 junk value reported (--junk=report)"
    | n => s!"; {n} junk values reported (--junk=report)"
  -- Every opt-out and waiver of the project and of the file, named with the verdict, which then
  -- says so.
  let projectOptions ← Language.Lean.reparseOptions setup.options
  let proseStrict := Arta.Prose.arta.prose.strict.get projectOptions
  let optOuts := (← projectOptOuts projectOptions) ++
    (← optOutsIn source fileMap state.commands proseStrict (← optOutTrees.get)).map
      fun (line, text) => s!"  opt-out, line {line}: {text}"
  let emptyFile := frontendPassed && state.commands.all structurallyEmptyCommand
  if emptyFile then
    validationFailed := true
    failures := failures.push (atLine "empty" 0 "no declarations to check")
  let scope := match kind with
    | some .book => "book"
    | some .chunk => "chunk, scope unchecked"
    | none => "scope unchecked"
  let validationStage :=
    if !frontendPassed then "unreached" else if validationFailed then "failed" else "passed"
  let stages := [("frontend", if frontendPassed then "passed" else "failed"),
    ("validation", validationStage), ("scope", scopeStage)]
  -- A stage that did not pass has given its reasons above. If one has not, the file is refused still.
  if failures.isEmpty then
    for (stage, result) in stages do
      if result == "failed" || result == "unreached" then
        failures := failures.push <| atLine stage 0 s!"the {stage} stage \
          {if result == "failed" then "failed" else "was not reached"}, and no error says why. \
          This is a defect in Arta Lean"
  let qualifications := optOuts.toList ++ reported.toList
  if failures.isEmpty then
    let (summary, lines) := standingLines env found
    let (general, instances) := instantiationLines env
    -- A registered convention is no opt-out: a file that relies only on conventions passes.
    let conventions ← conventionLines env (← conventionUses.get)
    let conventionSummary := match conventions.length with
      | 0 => ""
      | 1 => "; 1 convention"
      | n => s!"; {n} conventions"
    -- A convention reached is no opt-out either, and no citation: it has its own count and lines.
    let reachedConventions ← reachedConventionLines env (← fileDeclarations.get)
    let reachedSummary := match reachedConventions.length with
      | 0 => ""
      | 1 => "; 1 convention reached"
      | n => s!"; {n} conventions reached"
    let status := if noDeclarations then "no declarations; " else ""
    let checked := if noDeclarations then "commands checked" else
      s!"{countOf all.size "sentence"} justified, proofs correspond to their text, standard axioms only"
    let acknowledged := (← acknowledgedJunk.get).toList.map (fun line => s!"  {line}")
    let notes := qualifications ++ conventions ++ reachedConventions ++ lines ++ instances ++ acknowledged
    let optOut := if optOuts.isEmpty then "" else "passes with opt-outs; "
    return ⟨.author, path.toString, scope, stages, notes, [], .accepted,
      s!"{optOut}{status}{checked}{summary}{general}{conventionSummary}{reachedSummary}{reportedSummary}"⟩
  let reasons := failures.toList.eraseDups
  return ⟨.author, path.toString, scope, stages, qualifications, reasons, .defective,
    countOf reasons.length "error"⟩

/-! ## Justifications

`arta-lean dev justifications FILE` prints where each justification is, from the parse tree that `check`
reads, for tools that rewrite a justification or its comments: one JSON object a line, byte offsets
into the file throughout. A justification's line gives the sentence that carries it (its line, form,
and bytes, and where the sentence it begins, if any, begins), the line its layout is measured from
with that line's indentation, and its extent (`Extent`). A trivia line gives the bytes of the
whitespace between two tokens, where it holds a comment or ends a line (`lineTrivia`): Lean keeps
comments in the whitespace after each token, so every comment of the file is in one of them, except
one before its first token, and a line ends there exactly where it ends outside a token.

With `--parse-only`, the file's declarations are parsed but not elaborated; every other command is
elaborated, since an `open`, a `notation` or a `namespace` changes how the rest of the file parses,
and a declaration never does. The parse tree, and so every line printed, is the same, in a
fraction of the time. A file that does not parse, or whose imports do not load, fails, with its
errors. -/

/-- Whether `stx` contains a declaration, as `theorem`, `def`, or `instance`, perhaps under
`set_option … in`, `open … in`, or `mutual`. -/
partial def declares (stx : Syntax) : Bool :=
  Arta.Theorems.isDeclaration stx || stx.getArgs.any declares

/-- Parse the file's commands one at a time, as `processCommands` does, keeping the parser's
messages in `messages`, and elaborating each command, or with `parseOnly` each command that
contains no declaration. Each command's background tasks (its asynchronous proofs and linters)
are finished before the next command, as `processCommand` finishes them, their messages kept with
the command's: left to process exit, a linter task blocked on the lazily elaborated info trees
forever. -/
partial def readCommands (parseOnly : Bool) (messages : IO.Ref MessageLog) :
    Frontend.FrontendM Unit := do
  let (cmd, parsed) ← parseNextCommand
  messages.modify (· ++ parsed)
  unless parseOnly && declares cmd do
    let logged ← Frontend.runCommandElabM (Lean.Elab.Tactic.GuardMsgs.runAndCollectMessages cmd)
    Frontend.setMessages logged
  unless Parser.isTerminalCommand cmd do readCommands parseOnly messages

/-- The byte ranges of the whitespace in `stx`, before and after each token, that holds a comment
or ends a line: every comment is in one, and so is every line's end outside a token. -/
partial def lineTrivia : Syntax → Array (Nat × Nat)
  | .node _ _ args => args.flatMap lineTrivia
  | .atom info _ | .ident info .. => match info with
    | .original leading _ trailing _ =>
      #[leading, trailing].filterMap fun trivia =>
        if trivia.toString.all (fun c => c == ' ' || c == '\t' || c == '\r') then none
        else some (trivia.startPos.byteIdx, trivia.stopPos.byteIdx)
    | _ => #[]
  | .missing => #[]

/-- A justification of `sentence`, as `arta-lean dev justifications` prints it. -/
def justificationJson (source : SourceFile) (fileMap : FileMap) (lines : List String) (s : Sentence)
    (justification : Syntax) : Json :=
  let { assign, body, stop } := Extent.of justification
  let (baseLine, indent) := layoutBase fileMap lines s.stx s.sentence?
  json% {
    "kind": "justification",
    "line": $((position fileMap (s.stx.getPos?.getD 0).byteIdx).line),
    "form": $(s.stx.getKind.toString),
    "sentence": [$(source.rawOffset (s.stx.getPos?.getD 0).byteIdx),
      $(source.rawOffset (s.stx.getTailPos?.getD 0).byteIdx)],
    "opens": $(source.rawOffset
      (s.sentence?.bind (·.getPos?) |>.getD (s.stx.getPos?.getD 0)).byteIdx),
    "base_line": $(baseLine), "indent": $(indent),
    "assign": $(source.rawOffset assign), "body": $(source.rawOffset body),
    "stop": $(source.rawOffset stop) }

def justificationsCommand (path : System.FilePath) (setup : FileSetup) (parseOnly : Bool) :
    IO UInt32 := do
  let source := SourceFile.ofString (← IO.FS.readFile path)
  let (state, messages, _) ← elaborateWith path setup (readCommands parseOnly)
  -- The messages kept are the imports' and the parser's, whose errors leave the parse tree
  -- incomplete; elaboration's are the file's own, which `check` reports.
  let errors := messages.toList.filter (·.severity == .error)
  unless errors.isEmpty do
    discard <| printErrors path messages
    return ← finish path.toString 1 "does not parse"
  let (header, _, _) ← Parser.parseHeader (Parser.mkInputContext source.raw path.toString)
  let fileMap := FileMap.ofString source.normalized
  let lines := source.normalized.splitOn "\n"
  for s in state.commands.flatMap (sentences state.commandState.env) do
    if let some j := s.justification? then
      IO.println (justificationJson source fileMap lines s j).compress
  for (start, stop) in (#[header] ++ state.commands).flatMap lineTrivia do
    IO.println (json% {"kind": "trivia", "start": $(source.rawOffset start),
      "stop": $(source.rawOffset stop)}).compress
  finish path.toString 0 "justification ranges extracted"

/-! ## Extraction -/

/-- The theorems `env`'s main module declares with a ArtaReader proof, built from the rules, in the
order of their declarations: a private one too, but no auxiliary lemma. -/
def artaTheorems (env : Environment) : Array (Name × TheoremVal) := Id.run do
  let mut found := #[]
  for (name, info) in env.constants.map₂.toList do
    let .thmInfo t := info | continue
    -- Source evidence includes internal names; ordinary names also include the proofs ArtaReader
    -- adds with addDecl, without declaration ranges.
    unless (declRangeExt.find? env name).isSome ||
        !(privateToUserName name).isInternalDetail do continue
    unless Arta.Validate.builtFromRules info do continue
    found := found.push (name, t)
  let line (n : Name) : Nat := (declRangeExt.find? env n).map (·.range.pos.line) |>.getD 0
  return found.qsort fun a b => line a.1 < line b.1 || (line a.1 == line b.1 && a.1.lt b.1)

/-- The kinds of a skeleton's nodes, each with how many times it occurs. -/
def kindCounts (kinds : List String) : String :=
  let distinct := kinds.eraseDups.toArray.qsort (· < ·)
  ", ".intercalate (distinct.toList.map fun k => s!"{k} {kinds.count k}")

/-- `arta-lean dev extract FILE`: elaborate the file as `check` does, then extract each ArtaReader proof's
skeleton and check it (`Arta.Certify.check`), one line for each, then a summary. Native
correspondence refusals stop extraction before it reports checked proofs. The file's errors
are printed too, and fail it. With `measure`, each theorem's leaves are measured as well
(`ArtaReader.Certify.Measure`): their sizes as trees and hash-consed, and what the semantics' fast
paths and reference definitions cost on them. -/
unsafe def extractCommand (path : System.FilePath) (setup : FileSetup) (measure := false) :
    IO UInt32 := do
  let (state, messages, validation) ← elaborate path setup (validate := true) (certify := false)
  let env := state.commandState.env
  let failed := (← printErrors path messages) > 0
  unless validation.mismatches.isEmpty do
    for (_, why) in validation.mismatches do IO.eprintln s!"  {oneLine why}"
    return ← finish path.toString 1 "proof extraction refused by the reader's check"
  let theorems := artaTheorems env
  -- Each theorem's check has a declaration's budget (`maxHeartbeats`, counted from its start by
  -- `toIO`); one that runs out does not extract. The measurement, an instrument, is unbounded.
  let ctx : Core.Context := { fileName := path.toString, fileMap := default, options := setup.options }
  let mut (checked, refused, mismatched) := (0, 0, 0)
  for (name, t) in theorems do
    let verdict : Arta.Certify.Verdict ← try
        pure (← (Arta.Certify.check t.type t.value).run' |>.toIO ctx { env }).1
      catch e => pure (.refused s!"the check did not finish: {e}")
    match verdict with
    | .checks kinds =>
      checked := checked + 1
      IO.println s!"  {name}: checks: {kinds.length} nodes ({kindCounts kinds})"
    | .refused why =>
      refused := refused + 1
      IO.eprintln s!"  {name}: does not extract: {oneLine why}"
    | .mismatch kinds why =>
      mismatched := mismatched + 1
      IO.eprintln s!"  {name}: extracts, but does not check: {oneLine why} ({kindCounts kinds})"
    if measure then
      let (leaves?, _) ← (Arta.Certify.Measure.measure t.type t.value).run'
        |>.toIO { ctx with maxHeartbeats := 0 } { env }
      if let some leaves := leaves? then IO.println (Arta.Certify.Measure.report name leaves)
    (← IO.getStdout).flush
  finish path.toString (if failed || checked != theorems.size then 1 else 0)
    s!"{theorems.size} ArtaReader proofs: {checked} check, {refused} do not extract, {mismatched} do not check"

/-! ## Tokens -/

/-- Process the file's commands one at a time, as `processCommands` does, tokenizing each
command's ArtaReader proofs right after it, in its scope, where names resolve. -/
partial def tokenizeCommands (messages : IO.Ref MessageLog) :
    Frontend.FrontendM (Array Arta.Certify.ProofTokens) := do
  let (done, logged) ← processCommand
  messages.modify (· ++ logged)
  let cmd := (← get).commands.back!
  let proofs ← Frontend.runCommandElabM (Command.liftCoreM (Arta.Certify.tokenizeCommand cmd))
  if done then return proofs else return proofs ++ (← tokenizeCommands messages)

/-- `arta-lean dev tokens FILE`: elaborate the file as `check` does, then print each ArtaReader proof's
tokens and whether they tile it (`Arta.Certify.tokenizeCommand`), then a summary. The file's
errors are printed too, and fail it. -/
def tokensCommand (path : System.FilePath) (setup : FileSetup) : IO UInt32 := do
  let (_, messages, proofs) ← elaborateWith path setup tokenizeCommands
  let failed := (← printErrors path messages) > 0
  for proof in proofs do
    for line in proof.report do
      if proof.failures.isEmpty then IO.println s!"  {line}" else IO.eprintln s!"  {line}"
  let untiled := proofs.filter (!·.failures.isEmpty)
  finish path.toString (if failed || !untiled.isEmpty then 1 else 0)
    s!"{proofs.size} ArtaReader proofs: {proofs.size - untiled.size} tile, {untiled.size} do not tile"

/-! ## The core text -/

/-- Process the file's commands one at a time, as `processCommands` does, translating each
command's ArtaReader proofs to the core text right after it, in its scope. -/
partial def coreCommands (messages : IO.Ref MessageLog) :
    Frontend.FrontendM (Array Arta.Certify.RoundTrip.ProofReport) := do
  let (done, logged) ← processCommand
  messages.modify (· ++ logged)
  let cmd := (← get).commands.back!
  let reports ← Frontend.runCommandElabM
    (Command.liftCoreM (Arta.Certify.RoundTrip.coreCommand cmd))
  if done then return reports else return reports ++ (← coreCommands messages)

/-- The table by form: for each form, in the order of its name, how many of its sentences agree,
differ of their own or within, and are refused of their own, for a gap or unread, or within. -/
def formTable (reports : Array Arta.Certify.RoundTrip.ProofReport) : List String :=
  let records := reports.flatMap (·.forms)
  let kinds := (records.map (·.kind)).toList.eraseDups.toArray.qsort (·.toString < ·.toString)
  kinds.toList.map fun kind =>
    let of := records.filter (·.kind == kind) |>.map (·.outcome)
    let count (o : Arta.Certify.RoundTrip.Outcome) : Nat := (of.filter (· == o)).size
    s!"  {kind}: {of.size}: {count .agrees} agree, {count .differs} differ, \
      {count .differsWithin} differ within, {count (.refused .gap)} gap, \
      {count (.refused .unread)} unread, {count .refusedWithin} refused within"

/-- `arta-lean dev core FILE`: elaborate the file as `check` does, then translate each ArtaReader proof to
the core text and compare its print with the source's tokens, one verdict for each, then a summary,
and the table by form. The file's errors are printed too, and fail it. -/
def coreTextCommand (path : System.FilePath) (setup : FileSetup) : IO UInt32 := do
  let source := (← IO.FS.readFile path).crlfToLf
  let fileMap := FileMap.ofString source
  let (_, messages, reports) ← elaborateWith path setup coreCommands
  let failed := (← printErrors path messages) > 0
  for report in reports do
    for line in report.verdictLines fileMap do
      if report.verdict matches .agrees _ then IO.println s!"  {line}"
      else IO.eprintln s!"  {line}"
  let count (p : Arta.Certify.RoundTrip.Verdict → Bool) : Nat :=
    (reports.filter (p ·.verdict)).size
  let agreeing := count (· matches .agrees _)
  IO.println "forms:"
  for line in formTable reports do IO.println line
  finish path.toString (if failed || agreeing != reports.size then 1 else 0)
    s!"{reports.size} ArtaReader proofs: {agreeing} agree, \
      {count (· matches .differs _)} differ, {count (· matches .refused .gap ..)} refused for a gap \
      in the core, {count (· matches .refused .unread ..)} unread by the translator, \
      {count (· matches .untiled)} do not tile"

/-! ## Slots -/

/-- Process the file's commands one at a time, as `processCommands` does, filling the slots of each
command's ArtaReader proofs right after it, in its scope (`ArtaReader.Certify.Slots`). Each proof's
report is printed as it is reached. -/
partial def slotsCommands (reports : IO.Ref (Array Arta.Certify.Slots.ProofSlots))
    (messages : IO.Ref MessageLog) : Frontend.FrontendM Unit := do
  let (done, logged) ← processCommand
  messages.modify (· ++ logged)
  let cmd := (← get).commands.back!
  let found ← Frontend.runCommandElabM do
    let found ← Arta.Certify.Slots.slotsCommand cmd
    found.mapM fun r => return (r, ← Command.liftCoreM r.problemLines)
  for (r, problems) in found do
    IO.println s!"  {r.summary}"
    (← IO.getStdout).flush
    for line in problems do IO.eprintln s!"    {line}"
  reports.modify (· ++ found.map (·.1))
  unless done do slotsCommands reports messages

/-- `arta-lean dev core --elaborated FILE`: elaborate the file as `check` does, filling each ArtaReader
proof's slots from the walk right after its command: one
report for each theorem, each slot not filled listed with its form, then the counts, and the
table by form. Passes when every slot of every proof is filled and stable, and the file has no
errors. -/
def coreSlotsCommand (path : System.FilePath) (setup : FileSetup) : IO UInt32 := do
  let reports ← IO.mkRef #[]
  let (_, messages, _) ← elaborateWith path setup (slotsCommands reports)
  let failed := (← printErrors path messages) > 0
  let reports ← reports.get
  let complete := (reports.filter (·.complete)).size
  let forms := Arta.Certify.Slots.formCounts reports
  let total := forms.foldl (fun total (_, c) => total + c) {}
  IO.println "forms:"
  for (form, c) in forms do IO.println s!"  {c.line form}"
  finish path.toString (if failed || complete != reports.size then 1 else 0)
    s!"{reports.size} ArtaReader proofs: {complete} fill every slot; \
      {(reports.filter (·.refused?.isSome)).size} refused by the translator, \
      {(reports.filter (·.failed?.isSome)).size} failed; {total.formulas} formulas, \
      {total.unfilled} unfilled, {total.unstable} unstable; {total.implicits} implicit, \
      {total.deferred} deferred"

/-! ## Certify -/

/-- A validator verdict is known only once the certificate's walk ran. Extraction and core
translation can stop before it; a default mismatch count of zero is not acceptance then. -/
def validatorVerdict (v : Arta.Certify.Certificates.Verdict) : String :=
  if !v.validatorKnown then "unknown" else
  if v.mismatches > 0 then "refused" else "accepted"

/-- An optional observed count table; absence is distinct from a measured empty table. -/
def observedCountsJson : Option (List (String × Nat)) → Json
  | none => Json.null
  | some entries => Json.mkObj (entries.map fun (kind, count) => (kind, toJson count))

/-- Locate a theorem's original block by its declaration range, including private names and
multiple declarations inside command wrappers. Unknown source evidence stays unknown. -/
partial def certificateBlock? (env : Environment) (fileMap : FileMap) (place : Position)
    (cmd : Syntax) : Option Syntax :=
  if let some (_, block) := Arta.Validate.theoremBlockIn? env cmd then
    let start := fileMap.toPosition (cmd.getPos?.getD 0)
    let stop := fileMap.toPosition (cmd.getTailPos?.getD 0)
    if !place.lt start && !stop.lt place then some block else none
  else cmd.getArgs.findSome? (certificateBlock? env fileMap place)

/-- Premises of reader acceptance, independent of the correspondence walk and certificate.
A guard's mere presence is never a reason to excuse a certificate refusal. -/
def certificateSourceEvidence (cmd : Syntax) (name : Name) : Command.CommandElabM Json := do
  let env ← getEnv
  let fileMap ← getFileMap
  let some range := declRangeExt.find? env name | return Json.null
  let some block := certificateBlock? env fileMap range.range.pos cmd | return Json.null
  let within (p : String.Pos.Raw) : Bool :=
    (block.getPos?.getD 0).byteIdx ≤ p.byteIdx &&
      p.byteIdx < (block.getTailPos?.getD 0).byteIdx
  let missing := (sentences env block).filter (·.justification?.isNone)
  let recorded := (← Arta.unjustifiedObligations.get).getD #[]
  let unfilled := recorded.any fun o => o.position?.any within
  let axioms ← collectAxioms name
  let admitted := axioms.contains ``sorryAx
  let errors := (← guardedDiagnostics.get).toList.filter fun m =>
    m.severity == .error && !m.pos.lt range.range.pos && !range.range.endPos.lt m.pos
  return json% {"missing_justifications": $(missing.size),
    "unjustified_obligation": $(unfilled), "admitted": $(admitted),
    "guarded_errors": $(errors.length)}

/-- Core moves and source syntax forms are distinct. Only the checker's diagnostic coordinates
are supplied here; unobserved coordinates and claim timings remain null. -/
def certificateJson (path : System.FilePath) (v : Arta.Certify.Certificates.Verdict) : Json :=
  json% {"kind": "theorem", "file": $(path.toString), "name": $(v.name.toString),
    "stage": $(v.stage.name), "why": $(v.why), "validator": $(validatorVerdict v),
    "validator_mismatches": $(v.mismatches), "steps": $(v.stepCount),
    "claims": $(Json.mkObj (v.claims.map fun (kind, count) => (kind, toJson count))),
    "rows_tried": $(v.tried), "notes": $(v.notes), "noted_facts": $(v.noted),
    "identifications": $(v.identifications.map (·.toString)),
    "claim_millis": $(if v.claimMeasured then toJson v.claimMillis else Json.null),
    "row_counts": $(observedCountsJson v.rowCounts?),
    "core_form_counts": $(observedCountsJson v.coreFormCounts?),
    "failure_row": $(v.failure?.map (·.row)), "failure_form": null,
    "failure_core_form": $(v.failure?.bind (·.coreForm?)),
    "failure_path": $(v.failure?.bind (·.sourcePath?)),
    "failure_row_witness": $(v.failure?.map (·.rowWitness)),
    "pipeline_complete": $(certificationPipelineComplete)}

/-- Process the file's commands one at a time, as `processCommands` does, certifying each
command's ArtaReader proofs right after it, in its scope (`Arta.Certify.Certificates`). Each verdict
is printed as it is reached. -/
partial def certifyCommands (verdicts : IO.Ref (Array Arta.Certify.Certificates.Verdict))
    (messages : IO.Ref MessageLog) (explain? : Option String) (path : System.FilePath)
    (json : Bool) : Frontend.FrontendM Unit := do
  guardedDiagnostics.set {}
  let before := (← get).commandState.env.constants.map₂
  modify fun state => { state with commandState := { state.commandState with
    env := observeAnonymousArtaDeclarations state.commandState.env } }
  observedAnonymousExamples.set (some #[])
  let ((done, logged), anonymous) ← try
    let result ← processCommand (observe := true)
    pure (result, (← observedAnonymousExamples.get).getD #[])
  finally
    observedAnonymousExamples.set none
  messages.modify (· ++ logged)
  let cmd := (← get).commands.back!
  let found ← Frontend.runCommandElabM do
    -- Compare with elaboration's additions, so missing source text cannot shrink a passing census.
    let added := (← getEnv).constants.map₂.toList.filterMap fun (name, _) =>
      if before.contains name then none else some name
    let verdicts ← Arta.Certify.Certificates.certifyCommand cmd (explain? := explain?)
    let env ← getEnv
    let verdicts := Arta.Certify.Certificates.reconcileInventory env added.toArray verdicts
    -- Lean discards examples, so environment reconciliation cannot account for them.
    -- Observe elaborated commands too: a macro's anonymous proof has no source declaration.
    let syntactic := anonymous.filterMap fun decl =>
      if containsProofSentence env decl[2] then some decl[0] else none
    let examples := ((artaExamples env cmd).map (·.1)) ++ syntactic ++
      (← uncertifiableAnonymousExamples anonymous)
    let examples := examples.foldl (init := #[]) fun found ref =>
      if found.any (sameAnonymousReference ref) then found else found.push ref
    let verdicts := examples.zipIdx.foldl (init := verdicts)
      fun verdicts (_, index) => verdicts.push {
        name := .num `_example index
        stage := .operational
        why := "certification cannot validate an anonymous `example`: Lean discards its proof \
          before correspondence and axiom checking; write a named `theorem` or `instance`" }
    verdicts.mapM fun v => return (v, ← certificateSourceEvidence cmd v.name,
      Arta.Junk.citedConventions env v.name,
      (← withConventionReach (conventionsReachedUncited env v.name)).map (·.name))
  for (v, evidence, conventions, reached) in found do
    if json then
      IO.println ((((certificateJson path v).setObjVal! "source_evidence" evidence).setObjVal!
        "conventions" (toJson conventions)).setObjVal! "reached_conventions" (toJson reached)).compress
    else
      if v.stage == .checked then IO.println s!"  {v.line}" else IO.eprintln s!"  {v.line}"
      for line in v.notes do IO.println s!"    {line}"
      unless conventions.isEmpty do
        IO.println s!"    under the conventions {", ".intercalate conventions.toList}"
      unless reached.isEmpty do
        IO.println s!"    reaching the conventions {", ".intercalate reached.toList}"
      unless v.identifications.isEmpty do
        IO.println s!"    under the identifications \
          {", ".intercalate (v.identifications.toList.map toString)}"
    (← IO.getStdout).flush
  verdicts.modify (· ++ found.map (·.1))
  unless done do certifyCommands verdicts messages explain? path json

/-- `arta-lean dev certify FILE`: elaborate the file as `check` does, certifying each ArtaReader proof
right after its command: one line for each theorem, the
stage it was refused at or `checked`, then the counts by stage. Passes when every theorem is
checked. -/
def certifyFileCommand (path : System.FilePath) (setup : FileSetup)
    (explain? : Option String := none) (json : Bool := false)
    (input? : Option String := none)
    (onElaborated : Frontend.State → IO Unit := fun _ => pure ()) : IO UInt32 := do
  -- Certification, like the reader's check, depends only on this artifact's source and fills.
  Arta.cacheDisabled.set true
  Arta.unjustifiedObligations.set (some #[])
  conventionReach.set {}
  let verdicts ← IO.mkRef #[]
  let (state, messages, _) ← elaborateForVerdict path setup (input? := input?) fun messages => do
    certifyCommands verdicts messages explain? path json
    return ()
  -- Consumers may inspect this exact frontend result without elaborating the source again.
  -- Run before the final summary so a failed inspection cannot leave a complete report.
  onElaborated state
  let errors ← printErrors path messages
  let noDeclarations := state.commandState.env.constants.map₂.isEmpty
  let verdicts ← verdicts.get
  let emptyFile := errors == 0 && verdicts.all (·.stage == .checked) &&
    state.commands.all structurallyEmptyCommand
  if emptyFile then IO.eprintln s!"{path}: no declarations to check"
  let errors := errors + if emptyFile then 1 else 0
  let stages := (verdicts.map (·.stage.name)).toList.eraseDups
  let counts := stages.map fun st => s!"{(verdicts.filter (·.stage.name == st)).size} {st}"
  if json then
    IO.println (json% {"kind": "summary", "schema": 1, "file": $(path.toString),
      "proofs": $(verdicts.size), "error_count": $(errors),
      "stages": $(Json.mkObj (stages.map fun st =>
        (st, toJson (verdicts.filter (·.stage.name == st)).size))),
      "pipeline_complete": $(certificationPipelineComplete)}).compress
  let summary := s!"{verdicts.size} ArtaReader proofs: {", ".intercalate counts}; \
    {countOf errors "error"}"
  -- The count is for the reader. Any error in the log refuses the file, and so does any proof that
  -- did not reach the last stage.
  let refused := messages.hasErrors || errors > 0 || verdicts.any (·.stage != .checked)
  finish path.toString (if refused then 1 else 0)
    (if emptyFile then s!"no declarations to check; {summary}"
     else if noDeclarations && errors == 0 && verdicts.all (·.stage == .checked) then
       s!"no declarations; {summary}"
     else summary)

/-- The order in which the specification lists sentence forms, by module. -/
def moduleOrder : List Name :=
  [`ArtaReader.Sentence, `ArtaReader.Structure, `ArtaReader.Words, `ArtaReader.Cases, `ArtaReader.Conditions,
    `ArtaReader.Similarly, `ArtaReader.Formulas, `ArtaReader.Properties, `ArtaReader.Operations,
    `ArtaReader.RealizeCases, `ArtaReader.Theorems, `ArtaReader.Theories, `ArtaReader.Standing,
    `ArtaReader.Identifications,
    `ArtaReader.Transcription]

/-- The reserved words, from the ArtaReader environment (`ArtaReader/Reserved.lean`): ArtaReader's
keywords, its stop phrases by slot, and Lean's keywords its forms use. -/
def reservedMarkdown (env : Environment) : IO String := do
  let code (words : List String) := ", ".intercalate (words.map (s!"`{·}`"))
  let mut out := "\n### Reserved words\n\nA word is reserved where Lean code cannot use it as a \
    name. The table lists Arta's reserved words.\n\nArta's English prose \
    vocabulary, as `Theorem`, `Proof`, `Throughout`, `is`, `of`, `such`, `means` and `and`, is not \
    reserved, since a form reads its words only where it expects them, so ordinary identifiers \
    stay usable. Its directives, the commands that address the machine rather than the reader, a \
    snake_case command word such as `arta_book` or a `#` command, are keywords.\n\n"
  out := out ++ s!"**Keywords**, reserved wherever ArtaReader is imported: \
    {code (← Arta.artaKeywords env)}.\n\n"
  out := out ++ "**Stop phrases**, each reserved only in its slot, outside brackets, where it \
    ends the slot's formula:\n\n| Slot | Ends before |\n|---|---|\n"
  for slot in Arta.StopSlot.all do
    out := out ++ s!"| {slot.description} | \
      {code (slot.phrases.map Arta.StopSlot.phraseText)} |\n"
  out := out ++ s!"\n**Lean's keywords** that ArtaReader's forms use, reserved by Lean itself: \
    {code (← Arta.leanKeywordsUsed env)}.\n"
  return out

/-- The spelling table (`Arta.Spelling.table`): each token ArtaReader text refuses, where, what to
write instead and how VS Code types it, and the option of its check. -/
def spellingMarkdown : String := Id.run do
  let cell (text : String) : String := text.replace "|" "\\|"
  let mut out := "\n### Symbols: one spelling each\n\nArta text writes each symbol one way, the \
    one the page shows, and never mentions a type's universe (\"One spelling per symbol\" and \
    \"Types only by phrases\", under \"The artifact\"). Each token below is refused in ArtaReader \
    text where the table says, under its option; elsewhere, and in Lean code, it keeps its \
    meaning.\n\n| Refused | Where | Write | VS Code | Option |\n|---|---|---|---|---|\n"
  for row in Arta.Spelling.table do
    let where_ := if row.context.isEmpty then "everywhere" else row.context
    let shortcut := if row.shortcut.isEmpty then "" else
      s!"`{row.shortcut}`{if row.artaInput then " (Arta input method)" else ""}"
    out := out ++ s!"| `{cell row.refused}` | {cell where_} | {cell row.write} | {shortcut} | \
      `{row.check.option}` |\n"
  return out

/-- The vocabulary section of the specification, from the ArtaReader environment. -/
def vocabularyMarkdown (env : Environment) : IO String := do
  let mut out := "<!-- Generated by `lake exe arta-lean vocabulary` from the word table and the \
    sentences' docstrings. -->\n\n"
  out := out ++ "## Arta Lean vocabulary\n\nAuthor files use the forms below, including Lean terms and `by` tactics. " ++
    "Indexed manuscripts use the restricted grammar in [the guide](checker/README.md). " ++
    "They accept terms, tuples and nine closers. Use `arta-lean theorems` to list targets. " ++
    "Citable names depend on the selected interface.\n\n"
  out := out ++ "### Leads and reason words\n\nA sentence may begin with a lead, a phrase of \
    the first row, which asserts nothing, then reasons, among them the phrases of the other \
    rows, each asserting what the proof of the move's obligations uses, then its move (the \
    general sentence). Any phrase may be followed by a comma. A bracketed word is optional.\n\n\
    | Phrases | What the phrase asserts |\n|---|---|\n"
  for (word, phrases) in Arta.claimWords do
    out := out ++ s!"| {", ".intercalate phrases} | {word.assertion} |\n"
  out := out ++ "\n### Other sentences\n\nEach form is shown on one line, a justification as \
    `:= j` after it. In a proof the justification begins a line of its own, indented more deeply \
    than its sentence (\"Layout convention\", under \"The artifact\").\n\n"
  let mut documented : Array (Nat × Nat × String) := #[]
  -- The forms the tokenizer must read, each a clause there.
  for kind in ← Arta.Certify.vocabularyKinds env do
    let some doc ← findDocString? env kind | continue
    let module := (env.getModuleIdxFor? kind).bind (env.header.moduleNames[·]?) |>.getD .anonymous
    let line := (declRangeExt.find? env kind).map (·.range.pos.line) |>.getD 0
    let rank := moduleOrder.idxOf module
    documented := documented.push (rank, line, oneLine doc)
  for (_, _, doc) in documented.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)) do
    out := out ++ s!"- {doc}\n"
  out := out ++ "\n### Formula phrases\n\n| Form | Meaning |\n|---|---|\n\
    | `x is not P`, `xs are not P` | `Not (c args)` for the declared `x is P` or `xs are P`, \
    automatically, with the same holes and scope |\n\
    | `x does not divide y`, `x does not have P` | Automatic negations of singular verb phrases; \
    `does not` followed by the base derived from the declared verb |\n\
    | `xs do not commute with ys` | Automatic negation of the declared base/plural verb phrase \
    `xs commute with ys`, with the same holes and scope |\n"
  out := out ++ "\nThe negative words derive from the declared first word; the rest of the phrase \
    and its argument order stay the same. Examples from the same spelling rule as the reader:\n\n\
    | Declared verb | Derived negative words |\n|---|---|\n"
  for verb in ["is", "are", "has", "does", "makes", "acts", "tends", "spans", "lies", "holds",
      "divides", "converges", "commutes", "crosses", "washes", "matches", "mixes", "buzzes",
      "goes", "applies", "dies", "ties", "commute"] do
    let negative := " ".intercalate (Arta.Phrases.negativeVerbWords verb).toList
    out := out ++ s!"| `{verb}` | `{negative}` |\n"
  return out ++ (← reservedMarkdown env) ++ spellingMarkdown


/-! ## The junk-value sweep

`arta-lean dev junk [--junk=report|fail] ROOT [PREFIX]` runs the junk-value check
(`Arta.junkValueFindings`) over the built modules: it imports `ROOT` and reads every declaration
of each module whose name begins with `PREFIX` (by default, `ROOT` itself), as `arta-lean check` reads
them after each command, without elaborating the files again. It prints each finding as
`MODULE:LINE: message`, acknowledged ones included, then the counts by operation and side. A
declaration the check could not read (an exception, or a walk it could not finish) is counted apart,
as unread, and is never a finding: it fails the sweep in either mode. With `--junk=fail`, the
default, the sweep also fails when any finding is unacknowledged; with `--junk=report` it reports
them and passes, as the corpus tier runs it until the corpus rewrite sorts them. Progress goes to
standard error. The search path is Lean's (`LEAN_PATH`), so that `lake env` points
it at a checkout's build, and another checkout's build can come first. -/

/-- The declarations of the modules under `pfx`, the junk-value check reads, by module and line. -/
def junkDeclarations (env : Environment) (pfx : Name) : CoreM (Array (Name × Name × Nat)) := do
  let mut found := #[]
  for (name, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some module := env.header.moduleNames[idx.toNat]? | continue
    unless pfx.isPrefixOf module && Arta.Junk.isRead env name do continue
    let line := (← findDeclarationRanges? name).map (·.range.pos.line) |>.getD 0
    found := found.push (module, name, line)
  return found.qsort fun (m₁, n₁, l₁) (m₂, n₂, l₂) =>
    m₁.toString < m₂.toString || (m₁ == m₂ && (l₁ < l₂ || (l₁ == l₂ && n₁.toString < n₂.toString)))

def junkCommand (root : Name) (pfx : Name) (mode : Arta.Junk.Mode := .fail) : IO UInt32 := do
  let env ← importModules #[{ module := root }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "arta-lean dev junk", fileMap := default }
  let (decls, _) ← (junkDeclarations env pfx).toIO ctx { env }
  let stderr ← IO.getStderr
  stderr.putStrLn s!"arta-lean dev junk: {decls.size} declarations under {pfx}"
  stderr.flush
  let start ← IO.monoMsNow
  let mut unacknowledged := 0
  let mut acknowledged := 0
  let mut conventions := 0
  let mut unusedCitations := 0
  let mut unread := 0
  let mut requiredDomains := 0
  let mut counts : Std.HashMap String (Nat × Nat × Nat × Nat) := {}
  -- The declaration whose walk spent the most, and how much: how near the walk's budget it came.
  let mut heaviest : Name × Nat := (.anonymous, 0)
  for h : i in [:decls.size] do
    let (module, name, line) := decls[i]
    let before ← IO.getNumHeartbeats
    let findings : Array Arta.Junk.Finding ← try
        let (findings, _) ← ((Arta.Junk.findings name).run').run' |>.toIO ctx { env }
        pure findings
      catch e =>
        -- A failure to read, as the walk's own (`Junk.findings`), never a finding about the text.
        let unreadable : Arta.Junk.Finding := {
          decl := name, label := "the junk-value check", junk := "", side := .definition,
          occurrence := toString name, missing := "", acknowledged := none,
          unfinished := some (toString e) }
        pure #[unreadable]
    let spent := ((← IO.getNumHeartbeats) - before) / 1000
    if spent > heaviest.2 then heaviest := (name, spent)
    for f in findings do
      let message ← f.messageData.toString
      if mode.fails f.kind then IO.eprintln s!"{module}:{line}: {message}"
      else IO.println s!"{module}:{line}: {message}"
      match f.kind with
      | .unread =>
        unread := unread + 1
        continue
      | .convention =>
        conventions := conventions + 1
        continue
      | .unusedConvention =>
        unusedCitations := unusedCitations + 1
        continue
      | .requiredDomain => requiredDomains := requiredDomains + 1
      | .acknowledged => acknowledged := acknowledged + 1
      | .unacknowledged => unacknowledged := unacknowledged + 1
      let (h, d, c, a) := counts.getD f.label (0, 0, 0, 0)
      counts := counts.insert f.label <| match f.acknowledged, f.side with
        | some _, _ => (h, d, c, a + 1)
        | none, .hypothesis => (h + 1, d, c, a)
        | none, .definition => (h, d + 1, c, a)
        | none, .conclusion => (h, d, c + 1, a)
    if (i + 1) % 200 == 0 || i + 1 == decls.size then
      stderr.putStrLn s!"arta-lean dev junk: {i + 1}/{decls.size} declarations, {unacknowledged} \
        findings, {unread} unread, {((← IO.monoMsNow) - start) / 1000} s"
      stderr.flush
  IO.println s!"arta-lean dev junk: {decls.size} declarations under {pfx}, {unacknowledged} findings, \
    {acknowledged} acknowledged, {conventions} under cited conventions, {unusedCitations} cited \
    conventions unused, {unread} declarations the check could not read"
  IO.println "  operation: hypothesis, definition, conclusion, acknowledged"
  let rows := counts.toArray.qsort fun (a, (h₁, d₁, c₁, _)) (b, (h₂, d₂, c₂, _)) =>
    h₁ + d₁ + c₁ > h₂ + d₂ + c₂ || (h₁ + d₁ + c₁ == h₂ + d₂ + c₂ && a < b)
  for (label, (h, d, c, a)) in rows do
    IO.println s!"  {label}: {h}, {d}, {c}, {a}"
  -- What the closers cost, to standard error: an instrument for the check's order and budget.
  stderr.putStrLn s!"arta-lean dev junk: heaviest walk: {heaviest.1}, {heaviest.2} thousand heartbeats"
  stderr.putStrLn "arta-lean dev junk: closers: attempts, closures, seconds"
  let costs := (← Arta.Junk.closerCosts.get).toArray.qsort fun a b => a.2.2.2 > b.2.2.2
  for (label, (n, k, ms)) in costs do
    stderr.putStrLn s!"  {label}: {n}, {k}, {ms / 1000}"
  let fails := requiredDomains > 0 || (unread > 0 && mode.fails .unread) ||
    (unacknowledged > 0 && mode.fails .unacknowledged) ||
    (unusedCitations > 0 && mode.fails .unusedConvention)
  finish "arta-lean dev junk" (if fails then 1 else 0)
    s!"{decls.size} declarations under {pfx}, {unacknowledged} findings, {unread} unread, \
      {unusedCitations} unused conventions, {requiredDomains} missing application domains \
      (--junk={if mode == .report then "report" else "fail"})"

/-! ## The book's citations

`arta-lean dev citations ROOT [PREFIX]` checks that a book discharges every citation of itself
(`ArtaReader.CitedCheck`): it imports `ROOT` and reads the modules whose names begin with `PREFIX` (by
default, `ROOT` itself), as `arta-lean dev junk` does, since a forward reference is cited in one module
and discharged in another and no single file's check can see both. It prints the book's in-book
and external citations, with what proves each and the theorems that rest on the external ones,
then each theorem's cited hypotheses and those left once the book's discharges apply, confirmed by
instance synthesis. It fails when an in-book citation has no discharge in the book, when a
discharge rests on the citation it discharges, directly or through other citations, when a
discharge's proof uses an axiom beyond the standard three, or when instance synthesis disagrees. The search path is Lean's (`LEAN_PATH`), as for `arta-lean dev junk`. -/

def citationsCommand (root : Name) (pfx : Name) : IO UInt32 := do
  let env ← importModules #[{ module := root }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "arta-lean dev citations", fileMap := default }
  let ((report, _), _) ← ((Arta.CitedCheck.check pfx).run {} {}).toIO ctx { env }
  for line in report.lines env (includeVerdict := false) do
    if line.startsWith "error: " then IO.eprintln line else IO.println line
  finish "arta-lean dev citations" (if report.failures.isEmpty then 0 else 1) report.summary

/-! ## The scope guarantee over built modules

`arta-lean dev scope [--json] MODULE…` imports the modules named and judges every recorded book among
them, or below them, as `arta-lean check` judges a book (`ArtaReader.Prerequisites`): each declaration
against what the book's own imports provide. It prints each refusal, then the counts; it fails if
any declaration is refused. `--json` prints one object a line, for the migration script
(`scripts/c2/scope_migrate.py`). `arta-lean dev scope --core` prints ArtaReader's core. -/

/-- The chunks of `scope` whose imports declare the constant `name`, the ones that import least
first: those that could vouch for it, the first most narrowly. `closures` caches each chunk's
imports, by module index. -/
def providers (scope : Arta.Prerequisites.Scope) (closures : IO.Ref (Std.HashMap Nat (Std.HashSet Nat)))
    (name : Name) : MetaM (Array Name) := do
  let some index := scope.env.getModuleIdxFor? name | return #[]
  let byName := Arta.Prerequisites.moduleIndices scope.env
  let mut found : Array (Name × Nat) := #[]
  for (chunk, kind) in scope.libraries do
    unless kind == .chunk do continue
    let some chunkIndex := byName.get? chunk | continue
    let closure ← match (← closures.get).get? chunkIndex with
      | some closure => pure closure
      | none => do
        let closure := Arta.Prerequisites.importClosure scope.env byName chunkIndex
        closures.modify (·.insert chunkIndex closure)
        pure closure
    if closure.contains index.toNat then found := found.push (chunk, closure.size)
  return (found.qsort fun a b => a.2 < b.2).map (·.1)

/-- The JSON of one refusal of `decl` in `module`. -/
def refusalJson (scope : Arta.Prerequisites.Scope) (closures : IO.Ref (Std.HashMap Nat (Std.HashSet Nat)))
    (module decl : Name) (refusal : Arta.Prerequisites.Refusal) (message : String) :
    MetaM Json := do
  let subject := match refusal.reason with
    | .site _ source => source
    | _ => refusal.constant
  let base := [("module", toJson module.toString), ("decl", toJson (privateToUserName decl).toString),
    ("constant", toJson refusal.constant.toString), ("message", toJson message),
    ("providers", toJson ((← providers scope closures subject).map (·.toString)))]
  let extra : List (String × Json) ← match refusal.reason with
    | .outside kind from_ => do
      let kindName := match kind with
        | .proof => "proof" | .proofData => "proofData" | .eliminator _ => "eliminator"
        | .typeFormer => "typeFormer" | .notion => "notion"
        | .nonstandardAxiom => "axiom" | .standardAxiom => "standardAxiom" | .admitted => "sorry"
      let ind := match kind with
        | .eliminator ind => [("inductive", toJson ind.toString)]
        | _ => []
      let inst ← Meta.isInstance refusal.constant
      -- The class its type concludes in, or the eliminator's type, with the chunks that import it.
      let cls ← match kind with
        | .eliminator ind => pure (some ind)
        | _ => do
          let some info := scope.env.find? refusal.constant | pure none
          let head ← Arta.Prerequisites.classOfInstanceType info.type
          pure (head.filter (isClass scope.env ·))
      let clsInfo ← match cls with
        | some c => pure [("classModule", toJson (scope.moduleOf c).toString),
            ("isClass", toJson (isClass scope.env c)),
            ("patternOk", toJson ((← Arta.Prerequisites.patternRefusal c).isNone)),
            ("classProviders", toJson ((← providers scope closures c).map (·.toString)))]
        | none => pure []
      pure ([("reason", toJson "outside"), ("kind", toJson kindName), ("from", toJson from_.toString),
        ("instance", toJson inst), ("class", toJson (cls.map (·.toString)))] ++ ind ++ clsInfo)
    | .nonstandardAxiom => pure [("reason", toJson "axiom")]
    | .transcribedOutside library => pure [("reason", toJson "transcribedOutside"),
        ("library", toJson library.toString)]
    | .site eliminator source => pure [("reason", toJson "site"),
        ("eliminator", toJson eliminator.toString), ("source", toJson source.toString),
        ("from", toJson (scope.moduleOf source).toString)]
    | .unknownSite eliminator => pure [("reason", toJson "unknownSite"),
        ("eliminator", toJson eliminator.toString)]
    | .procedureLemma _ => pure [("reason", toJson "procedureLemma")]
    | .procedure name => pure [("reason", toJson "procedure"), ("procedure", toJson name.toString)]
    | .setup module => pure [("reason", toJson "setup"), ("module", toJson module.toString)]
  return Json.mkObj (base ++ extra)

def scopeCommand (roots : List Name) (json : Bool) (assumed : Array Name := #[]) : IO UInt32 := do
  if let some cycle ← importCycle? (roots.toArray ++ assumed) then
    let message ← cycle.message
    if json then
      IO.println (Json.mkObj [("module", toJson cycle.module.toString), ("decl", Json.null),
        ("constant", Json.null), ("reason", toJson "ambiguousModule"),
        ("message", toJson message)]).compress
    return ← finish "arta-lean dev scope" 1 message
  let env ← importModules ((roots.toArray ++ assumed).map ({ module := · })) {} (loadExts := true)
  let stderr ← IO.getStderr
  let libraries := Arta.Prerequisites.libraries.getState env
  let books := (env.header.moduleNames.zipIdx.filter fun (module, _) =>
    libraries.get? module == some .book &&
      roots.any fun root => root.isPrefixOf module || module.toString.startsWith root.toString).qsort
      fun a b => a.1.toString < b.1.toString
  let mut refused := 0
  let mut declarations := 0
  let start ← IO.monoMsNow
  let closures ← IO.mkRef ({} : Std.HashMap Nat (Std.HashSet Nat))
  for (module, index) in books do
    let (lines, count, judgedCount) ← runMetaIn env do
      let scope ← Arta.Prerequisites.scopeIn env (some index) assumed
      let judged ← scope.judgeModule
      let mut lines : Array String := #[]
      let mut count := 0
      -- JSON remains the refusal stream consumed by the migration tool. Human-readable
      -- scope reports also name the adoption statements on which accepted proofs rely, each
      -- once, by its sentence.
      unless json do
        for (label, judgement) in reportedJudgements env judged do
          unless judgement.identifications.isEmpty do
            let descriptions := Arta.Identification.adoptionDescriptions env
              judgement.identifications
            lines := lines.push s!"{module}: {label}: under identifications \
              {", ".intercalate descriptions}"
      let mut reported : Std.HashSet String := {}
      for (decl, judgement) in judged do
        for refusal in judgement.refusals do
          let what := Arta.Identification.reportedName env decl
          let message ← (← scope.refusalMessage m!"`{what}`" #[refusal]).toString
          if !json && reported.contains message then continue
          reported := reported.insert message
          count := count + 1
          if json then
            lines := lines.push (← refusalJson scope closures module decl refusal message).compress
          else lines := lines.push s!"{module}: {message}"
      pure (lines, count, judged.size)
    for line in lines do
      if json then IO.println line else IO.eprintln line
    refused := refused + count
    declarations := declarations + judgedCount
    stderr.putStrLn s!"arta-lean dev scope: {module}: {judgedCount} declarations, {count} refusals \
      ({((← IO.monoMsNow) - start) / 1000} s)"
    stderr.flush
  finish "arta-lean dev scope" (if refused == 0 then 0 else 1)
    s!"{books.size} books, {declarations} declarations, {refused} refusals"

/-- `arta-lean dev scope --index MODULE…`: `ArtaReader/ScopeIndex.lean`, the theories the chunks among the
modules and their imports declare, from which a refusal names the chunk that would provide what it
refuses. the command-line tests compares it with the file. -/
def scopeIndexCommand (modules : List Name) : IO UInt32 := do
  let env ← importModules (modules.toArray.map ({ module := · })) {} (loadExts := true)
  let theories := (Arta.Prerequisites.theoryExtension.getState env).qsort fun a b =>
    a.chunk.toString < b.chunk.toString ||
      (a.chunk == b.chunk && a.description < b.description)
  let names (list : Array Name) : String :=
    let sorted := (list.qsort fun a b => a.toString < b.toString).toList.eraseDups
    s!"[{", ".intercalate (sorted.map fun n => s!"`{n}")}]"
  let wrap (field : String) (list : Array Name) : String :=
    -- One name a line beyond the first few, so that the file stays under 100 columns.
    if list.size ≤ 3 then s!"{field} := {names list}" else
      let sorted := (list.qsort fun a b => a.toString < b.toString).toList.eraseDups
      s!"{field} := [\n      {",\n      ".intercalate (sorted.map fun n => s!"`{n}")}]"
  -- Each decision a chunk registers by name: a constant whose type concludes in `Decidable`.
  let decisions := ((Arta.Prerequisites.plumbingExtension.getState env).flatMap fun p =>
      let constants := match p.rule with
        | .names cs | .sources cs => cs
        | .classes .. => #[]
      constants.filterMap fun c =>
        (env.find? c).bind fun info =>
          if info.type.getForallBody.getAppFn.constName? == some ``Decidable then some (c, p.chunk)
          else none).qsort (fun a b => a.1.toString < b.1.toString)
  -- The theory chunks each theory chunk imports, directly or not: importing it imports them.
  let closure (module : Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut pending := [module]
    while !pending.isEmpty do
      let m := pending.head!
      pending := pending.tail!
      if seen.contains m then continue
      seen := seen.insert m
      if let some i := env.getModuleIdx? m then
        pending := env.header.moduleData[i.toNat]!.imports.toList.map (·.module) ++ pending
    return seen
  let nested (t : Arta.Prerequisites.Theory) : Array Name :=
    let within := closure t.chunk
    (theories.map (·.chunk)).filter fun c => c != t.chunk && within.contains c
  let entry (t : Arta.Prerequisites.Theory) : String :=
    s!"  \{ chunk := `{t.chunk}, description := {repr t.description},\n    \
      {wrap "procedures" t.procedures},\n    {wrap "modules" t.modules},\n    \
      {wrap "lemmas" t.constants},\n    {wrap "within" (nested t)} }"
  IO.println "import Lean

/-!
# The Almanac's theories, for the scope guarantee's messages

Generated by `lake exe arta-lean dev scope --index` over the Almanac's chunks.
The reader uses this table to name the chunk that would supply a missing declaration.
-/

namespace Arta.ScopeIndex

open Lean

/-- A theory a chunk of the Almanac declares: the chunk, what the theory is, its
procedures, the modules of its lemmas, its lemmas named outside those modules, and the theory
chunks the chunk imports (theories nest). -/
structure Theory where
  chunk : Name
  description : String
  procedures : List Name
  modules : List Name
  lemmas : List Name
  within : List Name := []

/-- The Almanac's theories. -/"
  IO.println s!"def theories : List Theory := [\n{",\n".intercalate (theories.toList.map entry)}]"
  IO.println "\n/-- Each decision a chunk of the Almanac registers by name, with the chunk. -/"
  IO.println s!"def decisions : List (Name × Name) := [\n{",\n".intercalate (decisions.toList.map
    fun (c, chunk) => s!"  (`{c}, `{chunk})")}]"
  IO.println "\nend Arta.ScopeIndex"
  finish "arta-lean dev scope" 0 s!"{theories.size} {if theories.size == 1 then "theory" else "theories"} indexed"

/-- `arta-lean dev scope --core`: ArtaReader's core, as `ArtaReader.ScopeRegistry` pins it: Lean's logic modules, ArtaReader's core modules each with the proofs it
declares, and the named constants. -/
def scopeCoreCommand : IO UInt32 := do
  let env ← importModules #[{ module := `ArtaReader }] {} (loadExts := true)
  let arta := Arta.Prerequisites.artaModules env
  IO.println "Lean's logic modules:"
  for module in Arta.Prerequisites.coreLogicModules do IO.println s!"  {module}"
  IO.println "ArtaReader's core modules, with the proofs each declares:"
  let lines ← runMetaIn env do
    let mut lines := #[]
    for module in Arta.Prerequisites.artaCoreModules do
      lines := lines.push s!"  {module}{if arta.contains module then "" else " (not ArtaReader's own here)"}"
      let some index := env.getModuleIdx? module | continue
      let mut names := #[]
      for name in env.header.moduleData[index.toNat]!.constNames do
        if Arta.Prerequisites.isAuxiliary name then continue
        if (Arta.Prerequisites.generatedBase? env name).isSome then continue
        -- The proofs: a book's proof may cite each of them. (The modules' data, parsers and
        -- elaborators among it, are notions or meta-level, which no proof's value hides.)
        if (← Arta.Prerequisites.kindOf name) == .proof then
          names := names.push s!"    {name}"
      lines := lines ++ names.qsort (· < ·)
    return lines
  for line in lines do IO.println line
  IO.println "Named constants:"
  for name in Arta.Prerequisites.coreConstants do IO.println s!"  {name}"
  finish "arta-lean dev scope" 0 "core listed"

def vocabulary : IO UInt32 := do
  let env ← importModules #[{ module := `ArtaReader }] {} (loadExts := true)
  IO.print (← vocabularyMarkdown env)
  finish "arta-lean vocabulary" 0 "vocabulary listed"

end ArtaCli
