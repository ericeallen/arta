import Lean
import ArtaRender.Document
import ArtaEngine.Modules.Digest
import ArtaReader.Certify.AxiomInventory
import ArtaReader.Budget
import ArtaCli.Project
import Std.Async.Timer
import ArtaReader.Vocabulary
import ArtaReader.AuthorReading
import ArtaReader.CitedCheck
import ArtaReader.Spelling
import ArtaReader.Obligations
import ArtaReader.Prose
import ArtaReader.Setup
import ArtaReader.Structures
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
  every declaration that the file adds except what is declared `unsafe`, an axiom among them, and
  `partial` definitions, which no theorem can use, every declaration depends only on the standard axioms and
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
  the declarations that use it. A file for which one of these checks is relaxed or waived, by its option
  or by `@[degenerate_witness "…"]` or `@[junk_ok "…"]`, says `passes with opt-outs` in its summary. The
  check itself says that its option is not at the default (`Arta.checkOption`), however it was set, and the
  report names each opt-out with its line, or says that the lakefile sets it (`optOutsNoted`). Collecting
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
  elaborating the files again, and in a process of its own, so that no other module named can
  change its verdict. It prints each refusal as `MODULE: DECLARATION: why`, or with
  `--json` one object a line, then the counts, and fails if any declaration is refused, or if a
  module named is no book and has none below it.
  `arta-lean dev scope --core` prints ArtaReader's core, the list in `ArtaReader.ScopeRegistry`.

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

* `arta-lean dev certify FILE` judges the file as `check` does, with the same flags, and prints the
  certificate of each ArtaReader proof as it is reached: the furthest stage that the compiled proved
  checker reaches. `checked` means the source,
  embedding, checker, independent claim dischargers and construction-source policy all passed.
  A theorem the search finds no derivation for names its deepest step without one, and why. With `--explain THEOREM` it also prints, for that theorem,
  each step the search read, the rows it tried, and why each failed. It passes only what `check`
  accepts, and exits as `check` does. A certificate is one part of that verdict: only the summary and
  the exit status speak for the rest, which comes after it. A `THEOREM` that names
  no proof of the file is an error. `--json` emits one JSON object per certificate and a final summary on
  stdout. What the file's own code prints goes to stderr with the diagnostics, with or without
  `--json`. A run that is cut short leaves the certificates already reached and no summary. The
  `pipeline_complete` field records whether the checker implements every certification stage.

The file commands elaborate with the build type's and root package's Lean options and the file's
module name; library-specific options are not inherited. `justifications --parse-only` reads the
header and command syntax without elaborating declarations. The module sweeps read built modules;
`vocabulary` reads the registered sentence descriptions. Checking fills no missing justification
and calls no model; certification may search for a bounded derivation of an existing proof.
A command that reads a file works in the Lake project that holds the file, wherever it is called from. It stops
before the file's first command if what the file imports is not built from its present source (`ArtaCli.Project`).
-/

open Lean Elab
open Arta.Obligations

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

/-- Single-read snapshot of raw file bytes, FIPS 180-4 SHA-256 digest (`ArtaEngine.Modules.Digest`),
    and CRLF-to-LF byte offset mapping. Shared across classification, checking, conformance reading,
    and Render Document emission. -/
structure SourceSnapshot where
  rawBytes : ByteArray
  sha256 : String
  sourceFile : SourceFile

def SourceSnapshot.ofBytes (rawBytes : ByteArray) : Except String SourceSnapshot := do
  let some raw := String.fromUTF8? rawBytes
    | throw "file is not valid UTF-8"
  let sha256 := (ArtaEngine.Modules.Digest.ofBytes rawBytes).hex
  return { rawBytes, sha256, sourceFile := SourceFile.ofString raw }

def SourceSnapshot.ofString (raw : String) : SourceSnapshot :=
  let rawBytes := raw.toUTF8
  let sha256 := (ArtaEngine.Modules.Digest.ofBytes rawBytes).hex
  { rawBytes, sha256, sourceFile := SourceFile.ofString raw }

def SourceSnapshot.read (path : System.FilePath) : IO SourceSnapshot := do
  let rawBytes ← IO.FS.readBinFile path
  match SourceSnapshot.ofBytes rawBytes with
  | .ok snap => return snap
  | .error msg => throw <| IO.userError s!"{path}: {msg}"

/-- Resolved citation targets at one normalized byte span `[start, stop)`, captured directly from
    `Arta.ProseReason.resolveIn` and `Arta.Prerequisites.Scope.moduleOf`. -/
structure ResolvedCitationSpan where
  start : Nat
  stop : Nat
  targets : Array ArtaRender.ResolvedTarget
  deriving Inhabited

/-- Per-command parser/elaborator snapshot captured during `processCommands` for Render Document
    emission (active parser scopes, command-local inner environment for `... in <cmd>`, namespace,
    standing binders, re-parsed definition/structure texts, resolved citations, and adaptor target). -/
structure CommandSnapshot where
  cmd : Syntax
  postEnv : Environment
  innerEnv : Environment
  activeScopes : Array Name
  currNamespace : Name
  openDecls : List OpenDecl
  standingBinders : Array Name
  readTexts : Array (ContextInfo × Syntax)
  infoTrees : PersistentArray InfoTree
  resolvedCitations : Array ResolvedCitationSpan := #[]
  provedBy? : Option (Name × String) := none
  recordedAdaptor? : Option Arta.Theories.RecordedAdaptor := none
  structureCarrier? : Option Arta.Structures.CarrierSpan := none
  recordedPatterns : Array Arta.Definitions.RecordedPattern := #[]
  recordedPreambles : Array Arta.Theorems.RecordedPreamble := #[]
  /-- The constant the elaborator declared under this command's name (`declaredName?`). -/
  declaredName? : Option Name := none

/-- Collect every active scoped-extension namespace on Lean's parser extension stack. -/
def activeParserScopesOf (env : Environment) : Array Name := Id.run do
  let st := Parser.parserExtension.ext.getState env
  let mut out : Array Name := #[]
  for layer in st.stateStack do
    for s in layer.activeScopes do
      unless out.contains s do out := out.push s
  return out

/-- Collect outer `Lean.Parser.Command.in` prefixes (`<cmd> in`) and the innermost wrapped command. -/
partial def splitCommandIn (stx : Syntax) : Array Syntax × Syntax :=
  if stx.isOfKind ``Lean.Parser.Command.in && stx.getNumArgs ≥ 3 then
    let (restPrefixes, inner) := splitCommandIn stx[2]
    let pfx := mkNullNode #[stx[0], stx[1]]
    (#[pfx] ++ restPrefixes, inner)
  else (#[], stx)

/-- Peel nested `Lean.Parser.Command.in` wrappers to reach the wrapped command. -/
def unwrapCommandIn (stx : Syntax) : Syntax :=
  (splitCommandIn stx).2

/-- Locate the `ContextInfo.env` recorded by Lean when elaborating the inner command of `... in`. -/
partial def findInnerCommandEnv? (targetPos : Option String.Pos.Raw) (ctx? : Option ContextInfo)
    (tree : InfoTree) : Option Environment :=
  match tree with
  | .context ctx sub => findInnerCommandEnv? targetPos (ctx.mergeIntoOuter? ctx?) sub
  | .hole _ => none
  | .node info children =>
    let ctx? := info.updateContext? ctx?
    let here := match info, ctx? with
      | .ofCommandInfo ci, some ctx =>
        if ci.stx.getPos? == targetPos then some ctx.env else none
      | _, _ => none
    here.orElse fun _ => children.toList.findSome? (findInnerCommandEnv? targetPos ctx?)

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

/-- What a verdict names of a file besides its options and what its results rest on: the command, what
kind of thing it holds, and what the text means by it. -/
structure Disclosure where
  ref : Syntax
  kind : String
  text : String

/-- Each name that an `open … renaming` in the text `stx` gives: after `open Nat renaming succ → pred`, the
text writes `pred` for `Nat.succ`. -/
partial def renamingsIn (stx : Syntax) : Array Disclosure :=
  if stx.isOfKind ``Lean.Parser.Command.openRenaming then
    stx[2].getSepArgs.map fun item =>
      { ref := stx, kind := "renaming", text := s!"`{item[2].getId}` is `{stx[0].getId ++ item[0].getId}`" }
  else stx.getArgs.flatMap renamingsIn

/-- The library's names that the last command, `cmd`, hides, with a definition among `added`, the constants
it added, or with an `export`, which gives a constant another name: where the text writes the name it
means the file's own. `before` is the environment it began in. Lean looks for a name in the namespace at
hand first, and then at the root and in the namespaces that are open. What comes with a definition, as its
constructor does, is not named too. -/
def hiddenNames (before : Environment) (cmd : Syntax) (added : List Name) :
    Command.CommandElabM (Array Disclosure) := do
  let env ← getEnv
  let options ← getOptions
  let here ← getCurrNamespace
  let opens ← getOpenDecls
  let definitions := added.filter fun name => !(env.constants.find? name).any (·.isTheorem)
  let exported := (aliasExtension.getEntries env).take
    ((aliasExtension.getEntries env).length - (aliasExtension.getEntries before).length)
  let taken := (definitions.map privateToUserName ++ exported.map (·.1)).toArray.qsort fun a b =>
    a.getNumParts < b.getNumParts || (a.getNumParts == b.getNumParts && a.toString < b.toString)
  let meanings (inside : Name) (name : Name) : List Name :=
    (ResolveName.resolveGlobalName env options inside opens name).filterMap fun (constant, fields) =>
      if fields.isEmpty then some constant else none
  let mut found : Array (Name × Name × Name) := #[]
  for whole in taken do
    for holder in enclosing here do
      let name := whole.replacePrefix holder .anonymous
      if !holder.isPrefixOf whole || name.isAnonymous || found.any (·.1.isPrefixOf name) then continue
      let own :: _ := meanings here name | continue
      let others := (meanings .anonymous name).filter fun constant =>
        constant != own && Arta.Prerequisites.isLibraryConstant env constant
      if let library :: _ := others then found := found.push (name, own, library)
  return found.map fun (name, own, library) =>
    { ref := (Arta.Setup.declaredIdent? cmd).getD cmd, kind := "hidden name"
      text := s!"`{name}` is `{own}`, not the library's `{library}`" }
where
  /-- A namespace and those that hold it. -/
  enclosing : Name → List Name
    | .anonymous => []
    | inner@(.str outer _) | inner@(.num outer _) => inner :: enclosing outer

/-- What the verdict names of the last command, `cmd`, read in `before`, whose texts are `texts`
(`Arta.ReadText.textsOf`) and which added the constants `added`: see each kind. -/
def disclosuresOf (before : Environment) (cmd : Syntax) (texts : Array Syntax) (added : List Name) :
    Command.CommandElabM (Array Disclosure) := do
  let proofs := (← Arta.Setup.dataProvedIn before cmd).map fun name =>
    { ref := (Arta.Setup.declaredIdent? cmd).getD cmd, kind := "proof in Lean"
      text := s!"`{privateToUserName name}` holds one, which its text does not show" : Disclosure }
  let mut stated : Array Disclosure := #[]
  for part in Arta.Validate.commandsIn cmd do
    if let some heading := Arta.Theorems.Heading.ofSyntax? part then
      if heading.kind == .conjecture then
        stated := stated.push { ref := heading.name, kind := "conjecture"
                                text := s!"`{heading.name.getId}` is stated, and not proved" }
    if part.isOfKind ``Arta.Prerequisites.artaBook && Arta.Prerequisites.inBookIn before &&
        !Arta.Prerequisites.inBookNamespace before (← getCurrNamespace) then
      stated := stated.push { ref := part, kind := "another book"
                              text := s!"`{← getCurrNamespace}` is a second book in this file" }
  return texts.flatMap renamingsIn ++ (← hiddenNames before cmd added) ++ proofs ++ stated

/-- What the verdict names of the file (`disclosuresOf`), in the order of its commands. -/
initialize fileDisclosures : IO.Ref (Array Disclosure) ← IO.mkRef #[]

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

/-- Observe every anonymous declaration for the reader's proof and axiom checks: the one observer stands
before the imported declaration handlers, every one of which is kept. -/
def observeAnonymousDeclarations (env : Environment) : Environment :=
  Command.commandElabAttribute.ext.modifyState env fun state =>
    let key := ``Parser.Command.declaration
    let observer := {
      key, declName := ``observeAnonymousExample, value := observeAnonymousExample
      isBuiltin := true : KeyedDeclsAttribute.AttributeEntry Command.CommandElab }
    let handlers := (state.table.findD key []).filter (·.declName != observer.declName)
    { state with table := state.table.insert key (observer :: handlers) }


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

/-- A place where a check stopped without an answer. -/
structure Stop where
  why : Arta.Unanswered
  ref : Syntax
  message : MessageData

/-- Where `error` stopped the check of the command `cmd`; `says` tells which check that was. -/
def Stop.ofException (cmd : Syntax) (says : String) (error : Exception) : Command.CommandElabM Stop := do
  let ref := error.getRef
  return {
    why := .ofException error, ref := if ref.getPos?.isSome then ref else cmd
    message := ← addMessageContext m!"{says}: {error.toMessageData}" }

/-- `log` with every message among its unreported ones, the only ones that `MessageLog.toList` gives.
Lean marks a message as reported when it has shown it. Lean code in a file can mark an error that
nothing has shown, and `MessageLog.hasErrors` counts that one too. A task of Lean's starts with
marked copies of its command's messages. The marked ones come last here, so a reader that prints
each error once prints it in its place. -/
def everyMessage (log : MessageLog) : MessageLog :=
  { log with reported := {}, unreported := log.unreported ++ log.reported }

/-- The errors in `log`, those that Lean has marked as shown last (`everyMessage`). -/
def errorsIn (log : MessageLog) : List Message :=
  (everyMessage log).toList.filter (·.severity == .error)

/-- The first of `errors` that says why there is no answer, and why: Lean did not elaborate the command to its end. -/
def stopAmong? (errors : List Message) : Option (Arta.Unanswered × Message) :=
  errors.findSome? fun error => (Arta.Unanswered.ofMessage? error.data).map (·, error)

/-- What was found in the commands before the first that Lean did not elaborate to its end. What that one would have
declared is missing after it, so what is found from there on can follow from that stop. This cannot. -/
structure BeforeStop where
  /-- Where the command that stopped begins. -/
  start : String.Pos.Raw
  errors : List Message
  mismatches : Array Mismatch := #[]

structure Validation where
  mismatches : Array Mismatch := #[]
  discardedProof : Bool := false
  /-- The first place where a check stopped. An observed defect decides before it. -/
  stop : Option Stop := none
  /-- What was found before the first command that Lean did not elaborate to its end, if there is one. -/
  beforeStop? : Option BeforeStop := none
  /-- What the certified check says of each proof that it was given. -/
  certificates : Array Arta.Certify.Certificates.Verdict := #[]

/-- What a check does with the certificates that it makes, beside judging by them. -/
structure Certifying where
  /-- The theorem whose search is reported step by step. -/
  explain? : Option String := none
  /-- Takes each certificate as it is reached, in the environment that its command left. -/
  observe : Environment → Arta.Certify.Certificates.Verdict → IO Unit := fun _ _ => pure ()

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

/-- Every text of the file, its commands and what they keep and read later (`Arta.ReadText.textsOf`). -/
initialize fileTexts : IO.Ref (Array Syntax) ← IO.mkRef #[]

/-- An option that a text sets, its value as `set_option` writes it, and the bytes of all that is written to
set it. -/
structure Setting where
  option : Name
  value : String
  start : Nat
  stop : Nat

/-- The reader's options that a command of the file changed for what follows it, each with the command, whatever
way it took: `set_option`, a macro or an elaborator of the file's own. -/
initialize scopeSettings : IO.Ref (Array Setting) ← IO.mkRef #[]

/-- Whether some of the file was not read: its commands, after an error in its header or its
imports; what the parser skipped at a syntax error; an item of a definition's list, which its
command reads itself; or what follows a terminal command, such as `#exit`. Cleared for each reader
invocation. -/
initialize textLeftUnread : IO.Ref Bool ← IO.mkRef false

/-- What the check of the file's Lean setup knows from its commands so far (`Arta.Setup.Known.after`), each
read from its parse tree in its scope, once one was read. Which of the refusals apply is known only at the end,
once the file is known to be a book, a chunk or a draft (`Arta.Setup.Refusal.appliesTo`). -/
initialize setupKnown : IO.Ref (Option Arta.Setup.Known) ← IO.mkRef none

/-- The refusals of the file's Lean setup, in the order found. -/
def setupRefusals : IO (Array Arta.Setup.Refusal) :=
  return (← setupKnown.get).elim #[] (·.refusals)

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
  if parsed.hasErrors then textLeftUnread.set true
  return (cmd, parsed)

/-- Report a terminal command (`#exit`) that leaves unread source after it (`textLeftUnread`). -/
def terminalCommandError? (cmd : Syntax) : Frontend.FrontendM (Option Message) := do
  if Parser.isTerminalCommand cmd then
    let input ← Frontend.getInputContext
    let pos := (← Frontend.getParserState).pos
    if !input.atEnd pos then
      textLeftUnread.set true
      return some {
        fileName := input.fileName
        pos := input.fileMap.toPosition (cmd.getPos?.getD pos)
        data := m!"processing stopped at `{(Arta.Setup.leadingKeyword cmd).getD "#exit"}` \
          before the end of the file; remove terminal commands such as `#exit` so the whole file \
          is checked" }
  return none

/-- Elaborate `cmd`, which `parseNextCommand` returned with the messages `parsed`, as
`Frontend.processCommand` does, and return its messages with whether it was the last. Collect
synchronous and asynchronous diagnostics before the next command resets the log; a later successful
command cannot hide an error.
When `keepElabMessages` is false (used by `--unchecked` rendering), elaboration still runs on
syntactically valid commands so scopes, options, notations, and `readTexts` stay live, while only
parser and premature end-of-input errors are returned in the message log. -/
def elaborateCommand (cmd : Syntax) (parsed : MessageLog) (keepElabMessages : Bool := true) :
    Frontend.FrontendM (Bool × MessageLog) := do
  let logged ←
    if keepElabMessages || !parsed.hasErrors then
      Frontend.runCommandElabM
        (Lean.Elab.Tactic.GuardMsgs.runAndCollectMessages cmd)
    else pure {}
  let env := (← Frontend.getCommandState).env
  commandEnvironments.modify (·.map (·.push (cmd, env)))
  let done := Parser.isTerminalCommand cmd
  let mut out := if keepElabMessages then parsed ++ logged else parsed
  -- A terminal command can leave source unread. Report this outside elaboration so neither
  -- a message guard nor an option can make a partial check look like a whole-file verdict.
  if let some err ← terminalCommandError? cmd then
    out := out.add err
  return (done, out)

/-- Parse (`parseNextCommand`) and elaborate (`elaborateCommand`) the next command. -/
def processCommand (keepElabMessages : Bool := true) : Frontend.FrontendM (Bool × MessageLog) := do
  let (cmd, parsed) ← parseNextCommand
  elaborateCommand cmd parsed keepElabMessages

private def localTargetName (name : Name) : String :=
  match name.eraseMacroScopes with
  | .str .anonymous s => s
  | n => n.toString

/-- Collect written positional/word citations (`this`, `the equation above`, `the induction
    hypothesis`) owned directly by `stx` so `ProseReason.resolveIn` resolves them alongside
    `CitationReading.origins` while preserving each item's exact source span. -/
private partial def citedWordOrigins (sentence : Syntax → Bool) (stx : Syntax) :
    Array Arta.CitationOrigin :=
  walk true stx
where
  walk (top : Bool) (node : Syntax) : Array Arta.CitationOrigin :=
    if node.isOfKind ``Arta.justification || Arta.Spelling.isQuotation node ||
        (!top && (sentence node || node.isOfKind ``Arta.claimHead)) then #[]
    else if node.isOfKind ``Arta.citedList then
      (Arta.citedListItems node).foldl (init := #[]) fun acc item =>
        match Arta.citedWord? item with
        | some .latest | some .equation =>
          acc.push { written := item, resolved := item }
        | some .induction =>
          acc.push { written := item, resolved := mkNode ``Arta.inductionHypotheses #[] }
        | _ => acc
    else
      node.getArgs.foldl (fun acc child => acc ++ walk false child) #[]

private def insertResolvedTarget (entries : Array ResolvedCitationSpan)
    (start stop : Nat) (target : ArtaRender.ResolvedTarget) : Array ResolvedCitationSpan :=
  match entries.findIdx? fun e => e.start == start && e.stop == stop with
  | some i =>
    let prev := entries[i]!
    if prev.targets.contains target then entries
    else entries.set! i { prev with targets := prev.targets.push target }
  | none => entries.push { start, stop, targets := #[target] }

/-- Resolve every citation recorded in `trees` through `Arta.ProseReason.resolveIn` and
    `Arta.Prerequisites.Scope.moduleOf` in its exact elaboration context. -/
private def captureCitationTargets (trees : PersistentArray InfoTree)
    (prereqScope : Arta.Prerequisites.Scope) : Command.CommandElabM (Array ResolvedCitationSpan) := do
  let env ← getEnv
  let sentence := Arta.Spelling.isSentence (NameSet.ofList (Arta.sentenceFormKinds env))
  let reasons := Arta.Prose.reasonReadings trees
  let mut out : Array ResolvedCitationSpan := #[]
  let recordResolved (lctx : LocalContext) (resolved : Arta.ProseReason.Resolved)
      (acc : Array ResolvedCitationSpan) : Array ResolvedCitationSpan := Id.run do
    let mut entries := acc
    for ref in resolved.references do
      let (some pStart, some pStop) := (ref.written.getPos?, ref.written.getTailPos?) | continue
      let lo := pStart.byteIdx
      let hi := pStop.byteIdx
      if !(lo < hi) then continue
      let head := (Arta.ProseReason.citationValue ref.expr).getAppFn.consumeMData
      let target? : Option ArtaRender.ResolvedTarget :=
        if let some declName := head.constName? then
          let modName := prereqScope.moduleOf declName
          let modStr := if modName.isAnonymous then "_stdin" else modName.toString
          some { kind := .decl, name := declName.toString, module? := some modStr }
        else if head.isFVar then
          let id := head.fvarId!
          let nm := (lctx.find? id).map (fun d => localTargetName d.userName) |>.getD "this"
          let tKind : ArtaRender.TargetKind := match ref.kind with
            | .equationAbove | .number => .localDisplay
            | _ => .localHyp
          some { kind := tKind, name := nm, module? := none }
        else none
      if let some target := target? then
        entries := insertResolvedTarget entries lo hi target
    return entries
  for reading in reasons do
    let baseOrigins := reading.reading.origins
    let wordOrigins := (citedWordOrigins sentence reading.ref).filter fun w =>
      !baseOrigins.any fun o =>
        o.written.getPos? == w.written.getPos? && o.written.getTailPos? == w.written.getTailPos?
    for origins in #[baseOrigins, wordOrigins] do
      if origins.isEmpty then continue
      let parsed : Arta.ProseReason.Parsed := { items := origins.map (·.written) }
      let resolved? ← try
          some <$> liftM (Arta.ProseReason.resolveIn reading.ctx reading.reading.lctx parsed
            reading.reading.localInstances (native := true) (origins := origins)
            (goal? := some reading.reading.goal))
        catch _ => pure none
      if let some resolved := resolved? then
        out := recordResolved reading.reading.lctx resolved out
      else
        -- Per-origin fallback only when a draft contains an unresolved sibling citation.
        for origin in origins do
          let one? ← try
              some <$> liftM (Arta.ProseReason.resolveIn reading.ctx reading.reading.lctx
                { items := #[origin.written] } reading.reading.localInstances (native := true)
                (origins := #[origin]) (goal? := some reading.reading.goal))
            catch _ => pure none
          if let some resolved := one? then
            out := recordResolved reading.reading.lctx resolved out
  return out.qsort fun a b => a.start < b.start || (a.start == b.start && a.stop > b.stop)

/-- The constant a command declared under its name, as the elaborator attached it, with root
qualification and private names: the name of an Arta heading, a numbered theorem or
an ordinary declaration through `Arta.DeclarationNames.declarationName?`; for an ordinary
declaration without a name, as `instance : C T` or `private instance : C T`, the one constant whose
declaration range lies in the command, excluding helpers by user-facing name while retaining the
original constant. -/
def declaredName? (cmd : Syntax) : Command.CommandElabM (Option Name) := do
  let inner := unwrapCommandIn cmd
  let id? : Option Syntax :=
    match Arta.Theorems.Heading.ofSyntax? inner with
    | some h => some h.name
    | none =>
      match Arta.Theorems.numberedTheoremParts? inner with
      | some nt => some nt.name
      | none => (Arta.Setup.declarationHeader? inner).bind (·.2.2.2)
  match id? with
  | some id => if id.isIdent then Arta.DeclarationNames.declarationName? id else pure none
  | none =>
    unless inner.isOfKind ``Lean.Parser.Command.declaration do return none
    let some cmdRange ← getDeclarationRange? inner | return none
    let le (a b : Position) : Bool := a.line < b.line || (a.line == b.line && a.column ≤ b.column)
    let env ← getEnv
    let inside := env.constants.map₂.toList.filterMap fun (name, _) =>
      match declRangeExt.find? env name with
      | some r =>
        if !(privateToUserName name).isInternal &&
            le cmdRange.pos r.range.pos && le r.range.endPos cmdRange.endPos then
          some name
        else none
      | none => none
    match inside with
    | [name] => return some name
    | _ => return none

/-- Keep of the command `cmd`, once it is elaborated, what the end of the file needs: its texts (`fileTexts`), which
it gives, whether an item of a definition's list was left unread (`textLeftUnread`), the reader's options that it
changes for what follows (`scopeSettings`), where it gives up strict prose (`Arta.relaxes`), and, for a document, a
snapshot of it. `before` is the scopes that it was read in. `checkCore` and `uncheckedDocument` both keep it. -/
def captureCommandState (before : List Command.Scope) (cmd : Syntax)
    (snapshots? : Option (IO.Ref (Array CommandSnapshot))) :
    Command.CommandElabM (Array Arta.ReadText.Text) := do
  let trees := (← IO.wait (← getInfoState).substituteLazy).trees
  let texts ← Arta.ReadText.textsOf cmd trees
  fileTexts.modify (· ++ texts.map (·.stx))
  let readLater := texts.filterMap fun text => text.readIn?.map (·, text)
  -- An error in the command can come before it reads the items of its list.
  for item in cmd.topDown do
    if item.isOfKind ``Arta.LabelledLists.labelledItem &&
        !readLater.any (·.2.stx.getPos? == item[1].getPos?) then textLeftUnread.set true
  let isStrict := Arta.Prose.arta.prose.strict.get
  let wasStrict := before.head?.any (isStrict ·.opts)
  let after := (← get).scopes
  -- Where a scope ends, what held around it holds again: that is no change of the command's.
  let held? := (before.drop (before.length - after.length)).head?
  for (option, value) in ((after.head?.map (·.opts)).getD {}) do
    if (`arta).isPrefixOf option && held?.bind (·.opts.find? option) != some value then
      scopeSettings.modify (·.push {
        option, value := Arta.optionText value
        start := (cmd.getPos?.getD 0).byteIdx, stop := (cmd.getTailPos?.getD 0).byteIdx })
  let turnsOff := held?.any (isStrict ·.opts) && !after.head?.any (isStrict ·.opts)
  let relaxed := (if turnsOff then #[cmd] else #[]) ++ Arta.Prose.strictGivenUp wasStrict cmd ++
    readLater.flatMap fun (_, text) => (if wasStrict && !isStrict text.options then #[text.stx] else #[]) ++
      Arta.Prose.strictGivenUp (isStrict text.options) text.stx
  for ref in relaxed do Arta.relaxes Arta.Prose.arta.prose.strict false ref
  if let some snapRef := snapshots? then
    let postEnv ← getEnv
    let innerCmd := unwrapCommandIn cmd
    let innerEnv :=
      if cmd.isOfKind ``Lean.Parser.Command.in then
        (trees.toList.findSome? (findInnerCommandEnv? innerCmd.getPos? none)).getD postEnv
      else postEnv
    let scope ← Command.getScope
    let standingBinders := (← Arta.Standing.sectionVariables).map (·.1)
    let prereqScope ← Command.liftTermElabM Arta.Prerequisites.scope
    let resolvedCitations ← captureCitationTargets trees prereqScope
    let recordedAdaptor? := (Arta.Theories.recordedAdaptors trees).back?
    let provedBy? := recordedAdaptor?.map fun r =>
      let modStr := if r.module.isAnonymous then "_stdin" else r.module.toString
      (r.proof, modStr)
    let structureCarrier? := (Arta.Structures.recordedCarriers trees).back?
    let recordedPatterns := Arta.Definitions.recordedPatterns trees
    let recordedPreambles := Arta.Theorems.recordedPreambles trees
    let declaredName? ← declaredName? cmd
    snapRef.modify (·.push {
      cmd
      postEnv
      innerEnv
      activeScopes := activeParserScopesOf postEnv
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls
      standingBinders
      readTexts := readLater.map fun (ctx, text) => (ctx, text.stx)
      infoTrees := trees
      resolvedCitations
      provedBy?
      recordedAdaptor?
      structureCarrier?
      recordedPatterns
      recordedPreambles
      declaredName?
    })
  return texts

/-- Scope and option commands alone do not establish that a file survived a write intact, and nor does
the marker of a book. Read syntax rather than declarations: checks and registrations can declare
nothing. An `export` is none of these, for whoever imports the file reads the names that it gives, and
nor is the marker of a chunk, which may hold its imports alone, as `ArtaReader.Almanac.Calculation` does. -/
partial def structurallyEmptyCommand (cmd : Syntax) : Bool :=
  if cmd.isOfKind ``Lean.Parser.Command.in then
    structurallyEmptyCommand cmd[0] && structurallyEmptyCommand cmd[2]
  else #[``Lean.Parser.Command.eoi, ``Lean.Parser.Command.exit, ``Lean.Parser.Command.moduleDoc,
    ``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
    ``Lean.Parser.Command.open, ``Lean.Parser.Command.universe, ``Lean.Parser.Command.variable,
    ``Lean.Parser.Command.include, ``Lean.Parser.Command.omit, ``Lean.Parser.Command.set_option,
    ``Arta.Standing.throughout, ``Arta.Prerequisites.artaBook].contains cmd.getKind

/-- Process commands in their live scope. Native mismatches and certificate refusals are
returned directly, so source commands cannot hide either through messages or options.
The `certify` parameter controls whether the frontend also checks the certificate, which `certifying`
then takes, with what the other checks of its command found. -/
partial def processCommands (validate : Bool) (messages : IO.Ref MessageLog)
    (certify : Bool := certificationPipelineComplete)
    (bounds : Arta.Certify.Search.Bounds := {}) (junk : Arta.Junk.Mode := .fail)
    (reading? : Option (Name × System.FilePath × SourceFile × IO.Ref (IO Unit)) := none)
    (snapshots? : Option (IO.Ref (Array CommandSnapshot)) := none) (keepElabMessages : Bool := true)
    (certifying : Certifying := {}) : Frontend.FrontendM Validation := do
  let environment := (← get).commandState.env
  let before : Std.HashSet Name := .ofList (environment.constants.map₂.toList.map (·.1))
  let scopes := (← get).commandState.scopes
  if validate then
    modify fun state => { state with commandState := { state.commandState with
      env := observeAnonymousDeclarations state.commandState.env } }
  observedAnonymousExamples.set (if validate then some #[] else none)
  let ((done, logged), anonymous) ← try
    let result ← processCommand (keepElabMessages := keepElabMessages)
    pure (result, (← observedAnonymousExamples.get).getD #[])
  finally
    observedAnonymousExamples.set none
  let earlier := errorsIn (← messages.get)
  messages.modify (· ++ logged)
  let found ← if !validate then do
      if snapshots?.isSome && (keepElabMessages || !logged.hasErrors) then
        let cmd := (← get).commands.back!
        discard <| Frontend.runCommandElabM <| captureCommandState scopes cmd snapshots?
      pure {}
    else do
    let cmd := (← get).commands.back!
    -- Each check stands at the command, unless it says more nearly what it reads.
    -- Neither the validator nor the certified check has read a theorem of a command where it stopped.
    let (validated?, mismatches, failures, certified?, certificates, stop) ←
        Frontend.runCommandElabM <| withRef cmd do
      modify ({ · with messages := {} })
      try
        let mut failures : Array Mismatch := #[]
        let mut stop : Option Stop := none
        let observer := if (← messages.get).hasErrors then none else
          reading?.map fun (name, dir, source, pending) =>
            (name, Arta.Reading.Author.observe dir source.rawOffset pending)
        let (validated?, mismatches) ← try
            let (validated, mismatches) ← Arta.Validate.validateCommand cmd observer
            pure (some validated, mismatches)
          catch e =>
            stop := some (← Stop.ofException cmd "the check could not validate this command" e)
            pure (none, #[])
        -- One spelling per symbol, and types only by phrases, as the linter reads them, but from
        -- the parse tree, so that no `#guard_msgs` can hide a refusal from the reader.
        spellingRefusals.modify (· ++ (← Arta.Spelling.refusalsOf cmd))
        proseFindings.modify (· ++ (← Arta.Prose.findingsOf cmd))
        let texts ← captureCommandState scopes cmd snapshots?
        -- What the setup may not do, from the parse tree, the setup above `arta_book` too, so that
        -- nothing in the file can hide it.
        let known := (← setupKnown.get).getD (.start environment)
        setupKnown.set (← known.after environment cmd)
        -- The junk-value check, on every declaration
        -- the command adds, in the command's scope.
        let added := (← getEnv).constants.map₂.toList.filterMap fun (name, _) =>
          if before.contains name then none else some name
        fileDeclarations.modify (· ++ added.toArray.qsort (·.toString < ·.toString))
        fileDisclosures.modify (· ++ (← disclosuresOf environment cmd (texts.map (·.stx)) added))
        try
          let findings : Array Arta.Junk.Finding ← Command.liftTermElabM <| Arta.junkValueFindings
            (added.toArray.qsort (·.toString < ·.toString))
          for finding in findings do
            let message ← finding.messageData.toString
            match junk.effectOf finding with
            | .refuses => failures := failures.push (cmd, message)
            | .stops why => stop := stop.or (some { why, ref := cmd, message := finding.messageData })
            | .passes => match finding.kind with
              | .convention =>
                conventionUses.modify (· ++ finding.conventions.map (·, finding.decl))
              | .acknowledged => acknowledgedJunk.modify (·.push message)
              | _ => reportedJunk.modify (·.push (cmd, message))
        catch e =>
          stop := stop.or (some (← Stop.ofException cmd "the junk-value check could not complete this command" e))
        let mut certified? : Option (Array Name) := some #[]
        let mut certificates : Array Arta.Certify.Certificates.Verdict := #[]
        if certify then
          let found := mismatches.size + failures.size
          let env ← getEnv
          let verdicts ← try
              Arta.Certify.Certificates.certifyCommand cmd bounds (explain? := certifying.explain?)
            catch e =>
              stop := stop.or
                (some (← Stop.ofException cmd "the certified check could not complete this command" e))
              certified? := none
              pure #[]
          certified? := certified?.map (· ++ verdicts.map (·.name))
          certificates := verdicts
          for verdict in verdicts do
            if let some why := verdict.unanswered then
              stop := stop.or (some {
                why, ref := cmd
                message := m!"the certified check has no answer for {verdict.name}: {verdict.why}" })
            else unless verdict.stage == .checked && verdict.validatorKnown && verdict.mismatches == 0 do
              let failure := (cmd,
                s!"the certified check refused {verdict.name} at {verdict.stage.name}: {verdict.why}")
              failures := failures.push failure
              if verdict.onlyOpen then admissionEchoes.modify (·.push failure)
          for verdict in Arta.Certify.Certificates.reconcileInventory env added.toArray verdicts do
            certifying.observe env { verdict with
              validatorKnown := validated?.any (·.contains verdict.name), mismatches := found }
        pure (validated?, mismatches, failures, certified?, certificates, stop)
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
      if validated?.any (!·.contains name) then
        found := found.push (cmd, s!"{name} is built from ArtaReader's rules, but the check \
          found no ArtaReader text for it to validate: ArtaReader text is read in a `theorem` or a \
          named `instance`")
      if certify && certified?.any (!·.contains name) then
        found := found.push (cmd,
          s!"{name} is built from ArtaReader's rules, but the certified check found no certificate for it")
    pure { mismatches := found, discardedProof := !discarded.isEmpty, certificates, stop }
  let stopsHere := (stopAmong? earlier).isNone && (stopAmong? (errorsIn (← messages.get))).isSome
  let start := ((← get).commands.back!.getPos?).getD 0
  let found := if stopsHere then { found with beforeStop? := some { start, errors := earlier } } else found
  if done then return found
  let later ← processCommands validate messages certify bounds junk reading? snapshots? keepElabMessages
    certifying
  return {
    mismatches := found.mismatches ++ later.mismatches
    discardedProof := found.discardedProof || later.discardedProof
    certificates := found.certificates ++ later.certificates
    stop := found.stop.or later.stop
    beforeStop? := found.beforeStop? <|> later.beforeStop?.map fun before =>
      { before with mismatches := found.mismatches ++ before.mismatches } }

/-- The build type's and `package`'s `leanOptions` (`autoImplicit` off in this package). A
library's own options are not taken, since `-K collectFailures` sets one that reports a failed
check as a warning. -/
def packageOptions (package : Lake.Package) : Options :=
  (package.buildType.leanOptions ++ package.leanOptions).toOptions

/-- `options` for re-reading a file in Lean's interpreter (`lean --run`, as the probes in `scripts` and
the census's `Census.lean` do), with the heartbeat limit four times the build's. Interpreted code
allocates more than the compiled elaborator, so a proof that builds within the limit can exhaust it
when re-read there (SE5's 2,200-line `decoding_strengthened`). These tools only re-read what the
build has checked, and decide nothing by the limit. -/
def interpretedOptions (options : Options) : Options :=
  maxHeartbeats.set options (4 * maxHeartbeats.get options)

/-- Where the file at `path` lies: its directory's real path, and its own name there. A symbolic link
lies where it is, not where the file it stands for is. -/
def placeOf (path : System.FilePath) : IO System.FilePath :=
  return (← IO.FS.realPath (path.parent.getD ".")) / path.fileName.getD ""

/-- What `ask` answers for the first file below `directory` for which it has an answer. Links are followed, and
a directory that several paths lead to is searched by one of them, so that links in a circle come to an end. One
that cannot be listed is passed over. Lake's `Glob.forEachModuleIn` does neither. -/
private partial def firstBelow? {α : Type} (directory : System.FilePath)
    (ask : System.FilePath → IO (Option α)) : StateT (Std.HashSet String) IO (Option α) := do
  let some real ← realPath? directory | return none
  if (← get).contains real.toString then return none
  modify (·.insert real.toString)
  for entry in (← directory.readDir.toBaseIO).toOption.getD #[] do
    let answer? ← if ← entry.path.isDir then firstBelow? entry.path ask else ask entry.path
    if answer?.isSome then return answer?
  return none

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

Libraries, and executables after them, are asked in the order in which `lake lean` asks them. If none of these
paths spells a name, the file can still be a library's by a link that they do not go through. The libraries'
directories are then searched for one, whose path spells the name. -/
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
  let named? (ways : Array System.FilePath) (locate : System.FilePath → IO System.FilePath)
      (here : System.FilePath) : IO (Option Name) := do
    let whole ← ways.flatMapM (along (libs.map (·, .anonymous)))
    let below ← ways.flatMapM (along tops)
    return (← (whole ++ below ++ roots).findM? fun module =>
      return (← (locate module.leanFile).toBaseIO).toOption == some here).map (·.name)
  if let some name ← named? #[path, place] placeOf place then return name
  if let some name ← named? #[file] IO.FS.realPath file then return name
  let throughLink? (link : System.FilePath) : IO (Option Name) := do
    unless (← realPath? link) == some file do return none
    named? #[link] placeOf (← placeOf link)
  for (lib, top) in tops do
    if let some name ← (firstBelow? (modToFilePath lib.srcDir top "") throughLink?).run' {} then return name
  return `_stdin

/-- What Lake's configuration says of a file to read. Lake's loader is native code, so a script that
`lean --run` interprets asks `lake setup-file` for the same. -/
structure FileSetup where
  /-- The file's module (`moduleNameOf`). -/
  module : Name
  options : Options
  /-- Compiled modules that stand in for those of the same names on the search path, as those that a
  conversion of several files has just written (`ArtaCli/ConvertPeriods.lean`). -/
  importArts : NameMap ImportArtifacts := {}
  /-- Why the file cannot be read against the modules with these names, which it imports, as its project gives
  them now, if it cannot (`Project.importFault?`). A script that reads what a build has just checked has no
  need to ask. -/
  importFault? : Array Name → IO (Option ImportFault)

/-- The compiled form of `module` that reading the file loads. -/
def FileSetup.olean (setup : FileSetup) (module : Name) : IO System.FilePath :=
  match (setup.importArts.find? module).bind (·.olean?) with
  | some file => pure file
  | none => findOLean module

/-- `setup` with strict prose, as `--prose-strict` asks. The flag decides, also over a lakefile that
sets the option by its `weak.` name. -/
def FileSetup.withStrictProse (setup : FileSetup) : FileSetup :=
  let strict := Arta.Prose.arta.prose.strict
  { setup with options := strict.set (setup.options.erase (`weak ++ strict.name)) true }

/-- The project that holds the file at `path`, which is absolute, or the checker's own if none does. This process
then works in that project (`Project.enter`). -/
def enterProjectOf (path : System.FilePath) : IO Project := do
  let project ← Project.load ((← projectOf? path).getD (← installation))
  project.enter
  return project

/-- The setup of the file at `path`, which is absolute, in its project (`enterProjectOf`). -/
def fileSetup (path : System.FilePath) : IO FileSetup := do
  let checker ← installation
  let project ← enterProjectOf path
  let package := project.workspace.root
  let module ← moduleNameOf package path
  return { module, options := packageOptions package, importFault? := (project.importFault? path module · checker) }

/-- The setup of the file at `path` for a script that `lean --run` interprets, as `lake setup-file` gives
it, with the script's heartbeats (`interpretedOptions`). -/
def interpretedFileSetup (path : System.FilePath) : IO FileSetup := do
  let asked ← IO.Process.output { cmd := "lake", args := #["setup-file", path.toString] }
  if asked.exitCode != 0 then
    throw <| IO.userError s!"{asked.stderr}{path}: its imports did not load; build them first"
  let setup : ModuleSetup ← IO.ofExcept (Json.parse asked.stdout >>= fromJson?)
  return {
    -- Lake calls a file in none of its libraries `_unknown`.
    module := if setup.name == `_unknown then `_stdin else setup.name
    options := interpretedOptions setup.options.toOptions
    importFault? := fun _ => pure none }

/-- The default-ignorable code points of Unicode 16.0.0 (`Default_Ignorable_Code_Point`, in
`DerivedCoreProperties.txt`), which no display shows, as the first and the last of each range. Lean's
library has no table of this property. `scripts/render/hazards.py` has the same. -/
def ignorableCodePoints : List (Nat × Nat) := [
  (0x00AD, 0x00AD), (0x034F, 0x034F), (0x061C, 0x061C), (0x115F, 0x1160), (0x17B4, 0x17B5), (0x180B, 0x180F),
  (0x200B, 0x200F), (0x202A, 0x202E), (0x2060, 0x206F), (0x3164, 0x3164), (0xFE00, 0xFE0F), (0xFEFF, 0xFEFF),
  (0xFFA0, 0xFFA0), (0xFFF0, 0xFFF8), (0x1BCA0, 0x1BCA3), (0x1D173, 0x1D17A), (0xE0000, 0xE0FFF)]

/-- What `c` is, if a text may not hold it, in a comment either, since it can make the text display
otherwise than Lean reads it (Trojan source): the characters of the Definition's section 2.1. Lean has
read each carriage return before a line feed as one with it, so that any other stands alone. -/
def displayHazard? (c : Char) : Option String :=
  let n := c.toNat
  if n == 0x061C || n == 0x200E || n == 0x200F || (0x202A ≤ n && n ≤ 0x202E) ||
      (0x2066 ≤ n && n ≤ 0x2069) then some "a bidirectional control"
  else if n == 0x2028 || n == 0x2029 then some "a line or paragraph separator"
  else if c == '\r' then some "a carriage return that stands alone"
  else if (n < 0x20 && c != '\t' && c != '\n') || (0x7F ≤ n && n ≤ 0x9F) then some "a control character"
  else if ignorableCodePoints.any fun (first, last) => first ≤ n && n ≤ last then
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

/-- A module that Lean would come to load while it is still loading that module's own imports. -/
structure ImportCycle where
  module : Name
  /-- What imports it there. -/
  importer : Name

/-- The first `ImportCycle` that loading `roots` would meet, read from the compiled modules before
Lean loads any: Lean's loader takes imports to have none, and follows one until its stack overflows.
`file?` is a source file that is yet to be compiled, the module it is and its imports, which stand
for that module's own: a compiled module of its name among them is another one, whose results would
pass for the file's. A module that cannot be read has no imports here, and loading it says why.
`olean` finds a module's compiled form. -/
partial def importCycle? (roots : Array Name) (file? : Option (Name × Array Name) := none)
    (olean : Name → IO System.FilePath := (findOLean ·)) : IO (Option ImportCycle) :=
  let importsOf (module : Name) : IO (Array Name) := do
    if let some (file, imports) := file? then
      if file == module then return imports
    try return (← readModuleData (← olean module)).1.imports.map (·.module)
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
  if cycle.importer == cycle.module && !isFile cycle.module then
    return s!"the module {← compiled cycle.module} imports itself: Arta cannot tell its results \
      from those of the module that it imports. Rebuild it without that import"
  let importer ← if isFile cycle.importer then pure "it imports," else
    pure s!"its import {← compiled cycle.importer} loads,"
  let subject := match file? with
    | some (module, path) => if module == cycle.module then s!"the file `{path}`"
        else s!"the module `{cycle.module}`"
    | none => s!"the module `{cycle.module}`"
  return s!"{subject} bears the name of a module that {importer} {← compiled cycle.module}: Arta \
    cannot tell the results of one from those of the other. Rename one of them, or rebuild the \
    import without it"

/-- What reading a file gives. -/
structure Elaborated (α : Type) where
  header : TSyntax ``Lean.Parser.Module.header
  state : Frontend.State
  /-- The file's messages (`everyMessage`), the header's and each command's. -/
  messages : MessageLog
  /-- Whether the header was read and every import it names loaded. If not, the commands ran in an
  empty environment, which says nothing of what the file imports. -/
  importsLoaded : Bool
  /-- What the commands' reading returned. -/
  found : α

/-- Marks the error of a file that `importCycle?` refuses, for `check` to report by its own code. -/
def ambiguousModule : Name := `Arta.ambiguousModule

/-- Marks the error of a file that loads a module by another spelling of its name (`ImportFault.misspelled`), for
`check` to report by its own code. -/
def misspelledImport : Name := `Arta.misspelledImport

/-- Marks the error of a file whose imports are not what its project gives it now (`ImportFault.outOfDate`). It
says nothing against the file, and a command that gives a verdict gives none. -/
def staleImports : Name := `Arta.staleImports

/-- Why the file at `path` is not to be read against the modules `imports`, which it imports, and the tag that marks
that error, if it is not. The compiled modules say what they import themselves only once they are known to be the
project's. -/
private def importRefusal? (path : System.FilePath) (setup : FileSetup) (imports : Array Name) :
    IO (Option (Name × String)) := do
  let refused (cycle : ImportCycle) : IO (Option (Name × String)) :=
    return some (ambiguousModule, ← cycle.message (some (setup.module, path)))
  match ← setup.importFault? imports with
  | some (.outOfDate why) => return some (staleImports, why)
  | some (.misspelled found) => return some (misspelledImport, found.message)
  | some (.cycle importer) => refused { module := setup.module, importer }
  | none =>
    let some cycle ← importCycle? #[setup.module] (some (setup.module, imports)) setup.olean | return none
    refused cycle

/-- Parse the header of `input`, the text of the file at `path` as the file has it, and refuse each
character that can make it display otherwise than Lean reads it (`displayHazards`). -/
def parseFileHeader (path : System.FilePath) (input : String) :
    IO (Parser.InputContext × TSyntax ``Lean.Parser.Module.header × Parser.ModuleParserState ×
      MessageLog) := do
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  return (inputCtx, header, parserState, messages ++ displayHazards inputCtx)

/-- Parse and elaborate `path` as `lake build` would, as the module and with the options of `setup`
(`fileSetup`), keeping command syntax and every message (`everyMessage`), the header's (a missing
import) and each command's, processing the commands with `commands`, and returning what it returns.
`input?` replays transformed source while retaining the original path and module identity: a text as a
file has it, since Lean's own reading of line ends, done twice, would take `\r\r\n` for one.
A source whose header does not parse, that holds a character that can make it display otherwise than
Lean reads it (`displayHazards`), whose imports are not what its project gives it now
(`FileSetup.importFault?`), or that bears the name of a module its imports load (`importCycle?`) is not
read past those errors. -/
def elaborateWith {α : Type} (path : System.FilePath) (setup : FileSetup)
    (commands : IO.Ref MessageLog → Frontend.FrontendM α) (input? : Option String := none) :
    IO (Elaborated α) := do
  -- Lean's CLI enables asynchronous elaboration by default, including in guarded commands.
  let options := Elab.async.setIfNotSet setup.options true
  let input ← match input? with
    | some input => pure input
    | none => IO.FS.readFile path
  let (inputCtx, header, parserState, messages) ← parseFileHeader path input
  let messages ← if messages.hasErrors then pure messages else do
    match ← importRefusal? path setup ((Elab.headerToImports header).map (·.module)) with
    | none => pure messages
    | some (tag, why) =>
      pure <| messages.add {
        fileName := inputCtx.fileName, pos := ⟨1, 0⟩, data := .tagged tag m!"{why}" }
  -- A header that does not parse lists no imports: `HeaderSyntax.imports`, which `processHeader`
  -- calls, panics on it (a file of carriage returns, or of whitespace with a tab). As `lean`
  -- does, read no import and no command after it, and none in a source refused above:
  -- the commands see the end of the file, in an empty environment, as after a missing import, and
  -- each reports the errors as the file's.
  let (env, messages, parserState) ← if messages.hasErrors then do
      textLeftUnread.set true
      pure (← mkEmptyEnvironment, messages, { parserState with pos := inputCtx.endPos })
    else do
      -- As `processHeader` does, but with the modules of `importArts`.
      let (env, messages) ← processHeaderCore (Elab.HeaderSyntax.startPos header)
        (Elab.headerToImports header) (Elab.HeaderSyntax.isModule header) options messages inputCtx
        (arts := setup.importArts) (headerStx? := header)
      pure (env, messages, parserState)
  let importsLoaded := !messages.hasErrors
  -- `processHeader` given the module's name would check it so too, and its error would then be
  -- one with an import's.
  let env := env.setMainModule setup.module
  let messages := if importsLoaded then
      Elab.checkModuleNamePortability setup.module inputCtx (Elab.HeaderSyntax.startPos header) messages
    else messages
  -- As `lean` does, once the imports have declared their options: each is given its type, and
  -- a `weak.` one, which `lean` sets only where it is declared, loses its prefix or is dropped.
  let options ← Language.Lean.reparseOptions options
  let log ← IO.mkRef messages
  let state : Frontend.State :=
    { commandState := Command.mkState (Arta.deciding env) {} options, parserState,
      cmdPos := parserState.pos }
  let (found, state) ← ((commands log).run { inputCtx }).run state
  return { header, state, messages := everyMessage (← log.get), importsLoaded, found }

/-- Parse and elaborate `path` as `lake build` would (`elaborateWith`), and with `validate`, the
correspondence mismatches. These are returned directly, never through messages or options, which
the file itself could suppress. -/
def elaborate (path : System.FilePath) (setup : FileSetup) (validate : Bool := false)
    (certify : Bool := certificationPipelineComplete)
    (bounds : Arta.Certify.Search.Bounds := {}) (junk : Arta.Junk.Mode := .fail) :
    IO (Elaborated Validation) :=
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

/-- Why a check did not accept its file or manuscript. The type is closed, and no function on it has a
wildcard case: a new reason does not compile until it has an entry (`Reason.entry`) and a place in
the catalog (`Reason.mem_all`). -/
inductive Reason where
  | frontend | layout | obligation | alignment | validation | spelling | setup | prose
  | kernel | scope | order | axioms | admission | forgedChunk | unresolvedTranscription
  | overlappingChunk | externalChunk | empty | bookRequired | ambiguousModule | misspelledImport
  | unknownTheorem | indexedGrammar
  | manuscriptParse | manuscriptHeading | manuscriptInterface | manuscriptProduce
  | manuscriptKernel | manuscriptIndependentCore | manuscriptSurface
  | limit (limit : Arta.ResourceLimit)
  | unknownStep | staleImports | checkUnavailable
  deriving BEq

/-- What a reason tells its two readers: a program, its code in the JSON record, which keeps its
spelling once published; a person, what it means. -/
structure Reason.Entry where
  code : String
  meaning : String
  deriving ToJson

def Reason.entry : Reason → Reason.Entry
  | .frontend => ⟨"frontend", "The file does not elaborate. The message is Lean's, or that of the Arta \
      sentence at fault."⟩
  | .layout => ⟨"layout", "A justification is out of place. Its `:=` must begin a line of its \
      own, and each of its lines must be indented more deeply than its sentence."⟩
  | .obligation => ⟨"obligation", "A sentence that needs a justification has none."⟩
  | .alignment => ⟨"alignment", "The relations of a chain are not aligned under each other, as in a \
      displayed equation."⟩
  | .validation => ⟨"validation", "The check of a proof against its text fails: the two do not \
      correspond, a term takes a junk value, or the check cannot read a command."⟩
  | .spelling => ⟨"spelling", "The text does not write a symbol in its one spelling, or it names a \
      type's universe."⟩
  | .setup => ⟨"setup", "The text gives a second meaning to a sign or a letter that has one, or the \
      Lean code of a file does something that its setup may not do."⟩
  | .prose => ⟨"prose", "The text breaks one of the strict prose rules, which `--prose-strict` or \
      the option `arta.prose.strict` turns on."⟩
  | .kernel => ⟨"kernel", "Lean's kernel, asked again about every declaration that the file adds, does \
      not accept one."⟩
  | .scope => ⟨"scope", "A declaration of the book uses something that the book's imports do not \
      provide."⟩
  | .order => ⟨"order", "A numbered result of the book uses a later one, or the library's version \
      of itself or of a later one."⟩
  | .axioms => ⟨"axioms", "A declaration depends on an axiom beyond Lean's standard three. A cited \
      result is a parameter of the theorems that use it, never an axiom."⟩
  | .admission => ⟨"admission", "A proof depends on `sorry`, directly or through another \
      declaration."⟩
  | .forgedChunk => ⟨"forged-chunk", "A module that the file imports passes for a chunk of the \
      Almanac or a part of the checker, and is not the installed one."⟩
  | .unresolvedTranscription => ⟨"unresolved-transcription", "A result that a transcription names \
      is in none of the loaded modules."⟩
  | .overlappingChunk => ⟨"overlapping-chunk", "An external chunk stands under the root of a library \
      that the book transcribes."⟩
  | .externalChunk => ⟨"external-chunk", "The book rests on an external chunk that `--trust-chunks` \
      does not name."⟩
  | .empty => ⟨"empty", "The file has nothing to check, only imports, module comments, options \
      and commands about scope."⟩
  | .bookRequired => ⟨"book-required", "The file has no `arta_book` declaration, and the check was \
      not told that it is a draft (`--not-a-book`)."⟩
  | .ambiguousModule => ⟨"ambiguous-module", "The file's module name is also that of a module that \
      its imports load."⟩
  | .misspelledImport => ⟨"misspelled-import", "An import spells a module's name otherwise than the \
      disk spells the name of its source file, in letter case or in Unicode form."⟩
  | .unknownTheorem => ⟨"unknown-theorem", "The name given to `--theorem` is not that of an indexed \
      theorem. `arta-lean theorems` lists them."⟩
  | .indexedGrammar => ⟨"indexed-grammar", "The manuscript uses a form of Arta that indexed \
      manuscripts leave out."⟩
  | .manuscriptParse => ⟨"manuscript-parse", "The manuscript does not parse, its heading is not the \
      selected theorem's, or its proof has a sentence that an indexed manuscript cannot have there."⟩
  | .manuscriptHeading => ⟨"manuscript-heading", "The manuscript's heading does not state the \
      selected theorem."⟩
  | .manuscriptInterface => ⟨"manuscript-interface", "The results that the selected theorem's proof \
      may use could not be collected."⟩
  | .manuscriptProduce => ⟨"manuscript-produce", "A step of the manuscript's proof does not follow \
      by its justification."⟩
  | .manuscriptKernel => ⟨"manuscript-kernel", "Lean's kernel refuses the proof made from the \
      manuscript."⟩
  | .manuscriptIndependentCore => ⟨"manuscript-independent-core-check", "The independent check of \
      each step against Arta's rules refuses the proof made from the manuscript."⟩
  | .manuscriptSurface => ⟨"manuscript-surface-check", "The checked proof does not match the \
      manuscript's sentences as they are written."⟩
  | .limit .heartbeats => ⟨Arta.ResourceLimit.heartbeats.code, "The check reached Lean's heartbeat \
      limit and gives no verdict."⟩
  | .limit .recursionDepth => ⟨Arta.ResourceLimit.recursionDepth.code, "The check reached Lean's \
      recursion limit and gives no verdict."⟩
  | .limit .timeout => ⟨Arta.ResourceLimit.timeout.code, "The check ran out of time and gives no \
      verdict."⟩
  | .limit .memory => ⟨Arta.ResourceLimit.memory.code, "Lean's kernel reached its limit of memory, and \
      the check gives no verdict."⟩
  | .limit .certificateSearch => ⟨Arta.ResourceLimit.certificateSearch.code, "The search for a proof's \
      certificate reached one of its limits, and the check gives no verdict."⟩
  | .unknownStep => ⟨"unknown-step", "A proof has a step that Arta Lean does not know, so the check cannot tell \
      whether the text leaves something out, and gives no verdict. This is a limit of Arta Lean: please report the \
      text."⟩
  | .staleImports => ⟨"stale-imports", "What the file imports is not what its project gives it now, as \
      when a source has changed since it was built. The message says what happened and what to run. The \
      check gives no verdict."⟩
  | .checkUnavailable => ⟨"check-unavailable", "The check could not run to its end, as when a file \
      cannot be read or the build is missing, and gives no verdict."⟩

/-- Every reason, in the order of the catalog that `arta-lean dev reasons` prints. -/
def Reason.all : List Reason :=
  [.frontend, .layout, .obligation, .alignment, .validation, .spelling, .setup, .prose, .kernel,
    .scope, .order, .axioms, .admission, .forgedChunk, .unresolvedTranscription, .overlappingChunk,
    .externalChunk, .empty, .bookRequired, .ambiguousModule, .misspelledImport, .unknownTheorem,
    .indexedGrammar,
    .manuscriptParse, .manuscriptHeading, .manuscriptInterface,
    .manuscriptProduce, .manuscriptKernel, .manuscriptIndependentCore, .manuscriptSurface,
    .limit .heartbeats, .limit .recursionDepth, .limit .timeout, .limit .memory,
    .limit .certificateSearch, .unknownStep, .staleImports, .checkUnavailable]

theorem Reason.mem_all (reason : Reason) : reason ∈ Reason.all := by
  cases reason with
  | limit limit => cases limit <;> simp [all]
  | _ => simp [all]

-- Two reasons with one code would be one reason to a program.
#guard (Reason.all.map (·.entry.code)).eraseDups.length == Reason.all.length

instance : ToJson Reason := ⟨fun reason => toJson reason.entry.code⟩

def Reason.ofUnanswered : Arta.Unanswered → Reason
  | .limit reached => .limit reached
  | .unknownStep => .unknownStep
  | .fault => .checkUnavailable

structure Diagnostic where
  code : Reason
  message : String
  span : Option Span
  deriving BEq, ToJson

/-- The place of line `line`, or none for 0, the line of what has no place. -/
def Span.ofLine? (line : Nat) : Option Span :=
  if line == 0 then none else some ⟨line, line⟩

def atLine (code : Reason) (line : Nat) (message : String) : Diagnostic :=
  ⟨code, message, Span.ofLine? line⟩

/-- The stages in which the driver of an indexed manuscript checks it, in its order. -/
inductive ManuscriptStage where
  | selection | parse | heading | interface | produce | kernel | independentCore | surface
  deriving BEq

def ManuscriptStage.all : List ManuscriptStage :=
  [.selection, .parse, .heading, .interface, .produce, .kernel, .independentCore, .surface]

/-- A stage's name in the driver's record and in the JSON record. -/
def ManuscriptStage.name : ManuscriptStage → String
  | .selection => "selection" | .parse => "parse" | .heading => "heading"
  | .interface => "interface" | .produce => "produce" | .kernel => "kernel"
  | .independentCore => "independent core check" | .surface => "surface check"

/-- Why a manuscript that uses only the indexed grammar fails at a stage. -/
def ManuscriptStage.reason : ManuscriptStage → Reason
  | .selection => .unknownTheorem | .parse => .manuscriptParse | .heading => .manuscriptHeading
  | .interface => .manuscriptInterface | .produce => .manuscriptProduce
  | .kernel => .manuscriptKernel | .independentCore => .manuscriptIndependentCore
  | .surface => .manuscriptSurface

/-- A diagnostic on one line, after where it is. -/
def Diagnostic.line (d : Diagnostic) : String :=
  match d.span with
  | some { line, endLine } =>
    let place := if endLine == line then s!"line {line}" else s!"lines {line}–{endLine}"
    s!"{place}: {d.message}"
  | none => d.message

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

/-- What a verdict on a book says about the external chunks it rests on: they are accepted on the
reader's consent (`--trust-chunks`), not checked. `externalChunkDisclosure` is the one place its
wording is written, for the text, the JSON record and any later renderer. -/
structure ExternalChunkDisclosure where
  /-- Every external chunk in the book's transitive imports, sorted. -/
  chunks : Array Name
  checking : String
  /-- What was not checked, and what the reader must inspect. -/
  warning : String
  /-- Which checks stopped at the chunks, and how far the others went through them, in words. -/
  boundary : String
  /-- The same boundary for programs. -/
  checksStopped : Array String
  checksRun : Array String
  deriving BEq

/-- The disclosure owed for the external `chunks` of a book, if it has any. A book that transcribes
a library (`isTranscription`) is also told that the chunks may have reused that library's proofs.
How far the two partial checks go is `Arta.Counterparts.violations`' and
`Arta.Prerequisites.chunkTheoremsUsedByKind`'s to say; the words here follow them. -/
def externalChunkDisclosure (isTranscription : Bool) (chunks : Array Name) :
    Option ExternalChunkDisclosure :=
  if chunks.isEmpty then none else
  let reused := if isTranscription then
      "proofs from the library you are transcribing, including the result you are proving or a \
        later one"
    else "external proofs outside the book's scope"
  some {
    chunks
    checking := "consent-only"
    warning := s!"Arta did not check whether these chunks or their imports reused {reused}. It did \
      not check chunk setup or who added automation or other rules that can change which steps \
      Arta accepts in this chapter. Inspect the listed chunks and their imports."
    boundary := "Stopped at external chunks: scope/prerequisite, transcription-order, chunk-setup, \
      and automation-origin checks. Still checked through external chunks: axioms and `sorry`. \
      The ordered-book check (when the book declares counterparts) follows only theorems, and only \
      those of books and chunks: it does not look inside a chunk's definitions or the other Lean \
      modules that a chunk imports. The list of chunk theorems leaves out chunk data that holds a \
      proof."
    checksStopped := #["scope-and-prerequisites", "transcription-order", "chunk-setup",
      "automation-origin"]
    checksRun := #["reachable-axioms-and-sorry", "ordered-book-counterparts-through-theorems-only",
      "chunk-theorem-reporting"] }

/-- What `dev scope` says in place of `ExternalChunkDisclosure.boundary`: it judges a book's scope,
and `check` alone runs the other checks (`standings`). -/
def scopeBoundary : String :=
  "This command judged only the scope of the book's own declarations, and stopped at external \
    chunks. It did not run the reachable axiom and sorry checks, the ordered-book counterpart \
    check or the chunk-theorem report: run `arta-lean check` on the book's file for those."

/-- The lines that state the disclosure in a text report, with the `boundary` of the command that
reports it. -/
def ExternalChunkDisclosure.lines (d : ExternalChunkDisclosure) (boundary : String) :
    List String :=
  d.chunks.toList.map (s!"  external chunk trusted: {Arta.Prerequisites.moduleText ·}") ++
    [s!"  not checked about external chunks: {d.warning}",
     s!"  external chunk check boundary: {boundary}"]

/-- The external `chunks` that a book may not rest on under the reader's `trust`. -/
def untrustedChunks (trust : Arta.Prerequisites.TrustPolicy) (chunks : Array Name) : Array Name :=
  chunks.filter (!trust.trusts ·)

/-- Why a book that reaches the external `chunk` is refused without consent. `reaches` is how it
does, "imports" in a file's own check. -/
def untrustedChunkMessage (chunk : Name) (reaches : String := "imports") : String :=
  let chunk := Arta.Prerequisites.moduleText chunk
  s!"this book {reaches} external chunk `{chunk}`, which is not trusted: pass \
    `--trust-chunks <prefix>` only if you have inspected `{chunk}` and its imports"

/-- A check that the file switches off or waives, in the file's words, or that its project does. -/
structure OptOut where
  text : String
  span : Option Span
  deriving ToJson, BEq

/-- The line that names an opt-out with the verdict. One without a place in the file is the
project's, for every file. -/
def OptOut.line (optOut : OptOut) : String :=
  let place := (optOut.span.map (s!", line {·.line}")).getD ", set by the lakefile"
  s!"  opt-out{place}: {optOut.text}"

/-- A cited result or notion: the class that stands for it, and what its heading cites. -/
structure CitedResult where
  name : String
  source : String
  item : String
  /-- Whether it introduces a notion, which is data, rather than states a proposition. -/
  notion : Bool
  deriving ToJson

/-- A cited result that another theorem proves, by a sentence `… is proved by …`. -/
structure ProvedCitation where
  cited : CitedResult
  provedBy : String
  deriving ToJson

/-- What one theorem or instance of the file rests on besides its own proof and the results its
imports prove: what its statement takes as given, and the discharges and chunk theorems that its
proof uses. -/
structure Standing where
  declaration : String
  cited : List CitedResult
  conjectures : List String
  conjecturesWithin : List String
  provedCitations : List ProvedCitation
  chunkTheorems : List String
  externalChunkTheorems : List String
  deriving ToJson

/-- Both renderers use this record. Scope describes only the selected file or theorem. -/
structure CheckResult where
  mode : Mode
  target : String
  scope : String
  stages : List (String × String)
  qualifications : List String
  /-- The opt-outs, or none if the check stopped before it could say that these are all. -/
  optOuts : Option (List OptOut)
  /-- What the theorems of an accepted author file rest on, those that rest on nothing left out.
  None for every other check, which claims no theorem or, for a manuscript, does not report it. -/
  standings : Option (List Standing)
  reasons : List Diagnostic
  outcome : Outcome
  summary : String
  /-- The external chunks in an author file's transitive imports. `none` when the check ended
  before it could list them, which is not the same as there being none. -/
  externalChunks? : Option (Array Name) := none
  /-- What an accepted verdict must disclose about them, when the file is a book that has any. A
  refused one has none: the checks it names may not have run, nor the reader consented. -/
  externalChunkDisclosure? : Option ExternalChunkDisclosure := none

/-- The result of a check that stopped after `stages`, for the reason `why`. `errors` are those that were
found with it, which may follow from it. -/
def unansweredCheck (mode : Mode) (target : String) (stages : List (String × String))
    (why : Arta.Unanswered) (message : String) (span : Option Span) (errors : List Diagnostic := []) :
    CheckResult :=
  let (stopped, summary) := match why with
    | .limit limit => ([(limit.code, "failed")], "The check reached a resource limit.")
    | .unknownStep => ([], "The check does not know a step of a proof.")
    | .fault => ([], "Could not complete the check.")
  { mode, target, scope := "no verdict", stages := stages ++ stopped
    qualifications := [], optOuts := none, standings := none
    reasons := (⟨.ofUnanswered why, message, span⟩ :: errors).eraseDups, outcome := .inconclusive, summary }

/-- The fields of the JSON record that state an author file's external chunks. `externalChunks` is
`null` when the check ended before it could list them. -/
def CheckResult.externalChunkFields (r : CheckResult) : List (String × Json) :=
  match r.mode with
  | .indexed => []
  | .author =>
    ("externalChunks", toJson (r.externalChunks?.map (·.map Arta.Prerequisites.moduleText))) ::
      match r.externalChunkDisclosure? with
      | none => []
      | some d => [("externalChunkChecking", toJson d.checking),
          ("externalChunkWarning", toJson d.warning),
          ("externalChunkBoundary", toJson d.boundary),
          ("externalChunkChecksStopped", toJson d.checksStopped),
          ("externalChunkChecksRun", toJson d.checksRun)]

/-- The record of a check that came to no stage, for the reason `why`. -/
def failedCheck (mode : Mode) (target message : String) (why : Arta.Unanswered := .fault) : CheckResult :=
  let names : List String := match mode with
    | .author => ["frontend", "validation", "scope"]
    | .indexed => ManuscriptStage.all.map (·.name)
  unansweredCheck mode target (names.map (·, "unreached")) why message none

/-- The one error boundary of `check` and `dev render-document`: what `action` throws, as for a file
that cannot be read, a text that is not UTF-8 or a configuration that does not load, gives the record
of a check that could not run to its end. `action` returns with its record what an accepted file
gives besides. -/
def catchCheckError {α : Type} (mode : Mode) (target : String)
    (action : IO (CheckResult × Option α)) : IO (CheckResult × Option α) := do
  try action catch e =>
    let why := if e matches .timeExpired .. then .limit .timeout else .fault
    return (failedCheck mode target e.toString why, none)

/-- The JSON record, which `check --json` prints and a document's envelope holds. -/
def CheckResult.toJson (r : CheckResult) : Json :=
  let record := json% {
    "schemaVersion": 1, "track": "arta-lean", "trust": "cooperative",
    "mode": $(r.mode.key), "scope": $(r.scope), "target": $(r.target),
    "stages": $(Json.mkObj (r.stages.map fun (name, value) => (name, Lean.toJson value))),
    "qualifications": $(r.qualifications), "optOuts": $(r.optOuts),
    "standings": $(r.standings), "reasons": $(r.reasons),
    "status": $(r.outcome.status), "summary": $(r.summary)
  }
  record.mergeObj (Json.mkObj r.externalChunkFields)

/-- The lines that `check` prints without `--json`, which the envelope of a refused document holds too. -/
def CheckResult.report (r : CheckResult) : List String :=
  [s!"Arta Lean · {r.mode.label} · {r.scope}", s!"{r.target}: {r.outcome.status} — {r.summary}"] ++
    r.qualifications ++ (r.reasons.map fun reason => s!"  {reason.line}") ++
    if r.reasons.isEmpty then [] else ["See checker/README.md for the proof rules and examples."]

/-- What `check` prints. -/
def CheckResult.text (r : CheckResult) (json : Bool) : String :=
  "\n".intercalate (if json then [r.toJson.compress] else r.report) ++ "\n"

def CheckResult.emit (r : CheckResult) (json : Bool) : IO UInt32 := do
  IO.print (r.text json)
  return r.outcome.exitCode

/-- Both the linter and the independent reader identify strict findings by occurrence.
Keep the column in the diagnostic so distinct findings on one line cannot collapse. -/
def proseFailure (pos : Position) (message : String) : Diagnostic :=
  atLine .prose pos.line s!"{message} (column {pos.column + 1})"

/-- An error of the frontend, with the code of the check that raised it. -/
def frontendFailure (message : Message) : IO Diagnostic := do
  let detail ← message.data.toString
  let line := message.pos.line
  return if let some why := Arta.Unanswered.ofMessage? message.data then
      atLine (.ofUnanswered why) line detail
    else if message.data.hasTag (· == Arta.Prose.strictFinding) then proseFailure message.pos detail
    else if message.data.hasTag (· == Arta.KernelCheck.refusal) then atLine .kernel line detail
    else atLine .frontend line detail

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
    problems := problems ++ [atLine .layout at_.line "`:=` does not begin its own line"]
  for line in [at_.line : (position fileMap stop).line + 1] do
    let text := lines[line - 1]!.toList
    let indent := (text.takeWhile (· == ' ')).length
    if !text.all Char.isWhitespace && indent ≤ column then
      problems := problems ++
        [atLine .layout line "justification is not indented more deeply than its sentence"]
  return problems

/-- The lines that violate chain alignment, as used by the annotation oracle. -/
def misalignedChains (env : Environment) (fileMap : FileMap) (stx : Syntax) : Array Nat :=
  (chainAlignmentProblems env fileMap stx).map ChainAlignmentProblem.line

/-- The built Lean library directory of this running `arta-lean` installation, anchored strictly
to the executable's own location (`<appDir>/../lib/lean`). Never consults `ARTA_LEAN_CHECKER`,
the workspace, or the current directory. Fails closed when `ArtaReader.olean` is absent. -/
def authoritativeCheckerLib : IO System.FilePath := do
  let candidate := (← IO.appDir) / ".." / "lib" / "lean"
  let lib ← try IO.FS.realPath candidate
    catch _ =>
      throw <| IO.userError s!"arta-lean: installation library directory `{candidate}` does not exist"
  unless ← (lib / "ArtaReader.olean").pathExists do
    throw <| IO.userError s!"arta-lean: installation library directory `{lib}` does not contain `ArtaReader.olean`"
  return lib

/-- What the declarations of a file rest on (`ArtaReader.Cited`): each with the axioms it uses beyond
the standard three, which fail the check, and each theorem with what its statement says it rests
on, its cited parameters and the conjectures it supposes, and the discharges its proof uses. -/
structure Standings where
  /-- Each declaration with the axioms it uses beyond the standard ones. -/
  nonstandard : Array (Name × Array Name) := #[]
  /-- Each theorem with the imported shipped Almanac chunk theorems its proof uses. -/
  chunks : Array (Name × Array Name) := #[]
  /-- Each theorem with the imported external chunk theorems its proof uses. -/
  externalChunkUses : Array (Name × Array Name) := #[]
  /-- Each theorem or instance that rests on a cited result or a conjecture, in order of name, with
  its standing and the cited results whose discharges it uses, each with the theorem that proves
  it. -/
  theorems : Array (Name × Arta.Cited.Standing × Array (Name × Name)) := #[]
  /-- In a book, each declaration with what the scope guarantee found in it: what it is refused
  for, and the theories and plumbing it uses (`Arta.Prerequisites.Scope.judgeModule`). -/
  scope : Array (Name × Arta.Prerequisites.Judgement) := #[]
  /-- Recorded books and chunks in this file's scope. -/
  libraries : NameMap Arta.Prerequisites.LibraryKind := {}
  /-- External chunks in the transitive import closure of this file. -/
  externalChunks : Array Name := #[]
  /-- Whether this file transcribes a library (`transcribing` or `@[transcribes]`). -/
  isTranscription : Bool := false
  /-- Almanac/core/external-root provenance errors against `authoritativeCheckerLib`. -/
  provenanceErrors : Array Arta.Prerequisites.ProvenanceError := #[]
  /-- External chunks whose module root overlaps a library transcribed by this book. -/
  overlappingChunks : Array Arta.Prerequisites.OverlappingChunk := #[]
  /-- `@[transcribes]` `(target, decl)` pairs whose target cannot be resolved in the loaded
  modules: requires rebuilding the book. -/
  unresolvedTranscriptionTargets : Array (Name × Name) := #[]
  /-- The descriptions of the theories and plumbing of the book's scope, by index, and each
  refusal's message. -/
  theories : Array Arta.Prerequisites.Theory := #[]
  plumbing : Array Arta.Prerequisites.Plumbing := #[]
  refusals : Array (Name × String) := #[]
  /-- Each numbered result of the file that uses a later one, or the library's version of one,
  against the counterparts its imports declare (`ArtaReader.Counterparts`). -/
  order : Array Arta.Counterparts.Violation := #[]

/-- Whether the file's text states the declaration `name`: not one that Lean generated on the way, as
`degree.congr_simp` for a definition of another file, and not a cited class's field, which states the
citation. -/
def statedDeclaration (env : Environment) (name : Name) : Bool :=
  !Arta.Prerequisites.isGeneratedAuxiliary env name &&
    (Arta.Prerequisites.generatedBase? env name).isNone &&
    !(env.getProjectionStructureName? name).any (Arta.Cited.isCitedClass env)

/-- Whether `name` is a declaration whose standing `arta-lean check` reports: a theorem or an
instance of the file, private or not. -/
def reportedDeclaration (env : Environment) (name : Name) (info : ConstantInfo) : MetaM Bool := do
  unless statedDeclaration env name do return false
  return info matches .thmInfo _ || (← Meta.isInstance name)

/-- Whether the book of `scope` transcribes a library: it says so, or tags a result as a
transcription. -/
def isTranscription (scope : Arta.Prerequisites.Scope) : Bool :=
  !scope.transcribed.isEmpty || !scope.transcriptions.isEmpty

/-- `x` run in `env`, without a heartbeat limit. -/
def runMetaIn {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "arta-lean", fileMap := default, maxHeartbeats := 0 }
  let ((a, _), _) ← (x.run {} {}).toIO ctx { env }
  return a

/-- What the declarations of this file rest on (`Standings`). Read from each theorem's type: its
cited parameters and supposed conjectures, which replace the axioms a cited result once was. -/
def standings (env : Environment) (checkerLib : System.FilePath) : IO Standings := do
  let run {α : Type} (x : MetaM α) : IO α := runMetaIn env x
  let mut found : Standings := {}
  let local_ := (env.constants.map₂.toList.map (·.1)).toArray.qsort Name.lt
  for (name, axioms) in Arta.axiomInventory env local_ do
    -- Visibility and compiler naming affect presentation, never the file's axiom audit.
    let extra := axioms.filter (!Arta.Cited.standardAxioms.contains ·)
    unless extra.isEmpty do
      found := { found with nonstandard := found.nonstandard.push (name, extra.qsort Name.lt) }
    let some info := env.find? name | continue
    unless ← run (reportedDeclaration env name info) do continue
    let (almanacChunks, externalUses) ← run (Arta.Prerequisites.chunkTheoremsUsedByKind name)
    unless almanacChunks.isEmpty do
      found := { found with chunks := found.chunks.push (name, almanacChunks) }
    unless externalUses.isEmpty do
      found := { found with externalChunkUses := found.externalChunkUses.push (name, externalUses) }
    let standing ← run (Arta.Cited.standingOf info.type)
    let discharges := Arta.Cited.dischargesUsed env name
    if standing != {} || !discharges.isEmpty then
      found := { found with theorems := found.theorems.push (name, standing, discharges) }
  -- The scope guarantee, in a book: every declaration judged against what its imports provide.
  let (judged, libraries, externalChunks, isTranscription, overlappingChunks,
      unresolvedTranscriptionTargets, theories, plumbing, refusals) ← run do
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
    return (judged, scope.libraries, scope.externalChunks, isTranscription scope,
      scope.overlappingChunks, scope.unresolvedTranscriptionTargets, scope.theories, scope.plumbing, refusals)
  let provenanceErrors ← Arta.Prerequisites.verifyChunkProvenance env (some checkerLib)
  let order ← run (Arta.Counterparts.violations fun name => (env.getModuleIdxFor? name).isNone)
  return { found with
    scope := judged, libraries, externalChunks, isTranscription, provenanceErrors,
    overlappingChunks, unresolvedTranscriptionTargets, theories, plumbing, refusals, order }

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
      found.plumbing[i]?.map fun p =>
        if found.libraries.get? p.chunk == some .externalChunk then
          s!"{p.description} ({p.chunk}, external chunk)"
        else s!"{p.description} ({p.chunk})"
    let identifications := Arta.Identification.adoptionDescriptions env
      judgement.identifications
    let clauses := (if theories.isEmpty then [] else [s!"uses {", ".intercalate theories}"]) ++
      (if plumbing.isEmpty then [] else [s!"rests on {", ".intercalate plumbing}"]) ++
      (if identifications.isEmpty then [] else
        [s!"under identifications {", ".intercalate identifications}"])
    if clauses.isEmpty then none
    else some s!"  {label}: {"; ".intercalate clauses}"

/-- What each theorem or instance of the file rests on (`Standings.theorems`, `Standings.chunks`,
`Standings.externalChunkUses`), in order of name, those that rest on nothing left out. -/
def standingsOf (env : Environment) (found : Standings) : IO (List Standing) := do
  let cited (cls : Name) : IO CitedResult := do
    let some citation := Arta.Cited.citation? env cls
      | throw <| IO.userError s!"the cited result {cls} has no citation"
    return {
      name := toString cls, source := toString citation.source, item := citation.item
      notion := citation.data }
  let theorems (uses : Array (Name × Array Name)) (name : Name) : List String :=
    ((uses.find? (·.1 == name)).map (·.2.toList.map toString)).getD []
  let names := found.theorems.map (·.1) ++ found.chunks.map (·.1) ++ found.externalChunkUses.map (·.1)
  (names.toList.eraseDups.toArray.qsort Name.lt).toList.mapM fun name => do
    let (standing, discharges) :=
      ((found.theorems.find? (·.1 == name)).map (·.2)).getD ({}, #[])
    return {
      declaration := toString (privateToUserName name)
      cited := ← standing.cited.toList.mapM cited
      conjectures := standing.conjectures.toList.map toString
      conjecturesWithin := standing.conjecturesWithin.toList.map toString
      provedCitations := ← discharges.toList.mapM fun (cls, proof) =>
        return { cited := ← cited cls, provedBy := toString (privateToUserName proof) }
      chunkTheorems := theorems found.chunks name
      externalChunkTheorems := theorems found.externalChunkUses name }

/-- What the passes line says of what the file's theorems rest on, after the axioms, and the lines
before it, one for each theorem that rests on a cited result or a conjecture: what it cites, with
each citation, what it supposes, and each discharge its proof uses, with what it proves; and then
one for each theorem that uses chunk theorems. -/
def standingLines (standings : List Standing) : String × List String :=
  -- "1 theorem rests on …", "2 theorems rest on …".
  let part (counts : Standing → Bool) (verb rest : String) : List String :=
    let n := standings.countP counts
    if n == 0 then [] else [s!"{countOf n "theorem"} {verb}{if n == 1 then "s" else ""} {rest}"]
  let parts := part (!·.cited.isEmpty) "rest" "on cited results" ++
    part (fun s => !s.conjectures.isEmpty || !s.conjecturesWithin.isEmpty) "suppose" "conjectures" ++
    part (!·.provedCitations.isEmpty) "use" "proved citations" ++
    part (!·.chunkTheorems.isEmpty) "use" "chunk theorems" ++
    part (!·.externalChunkTheorems.isEmpty) "use" "external chunk theorems"
  let summary := if parts.isEmpty then "" else "; " ++ ", ".intercalate parts
  let cited (c : CitedResult) : String :=
    s!"{c.name} ({c.source}, {c.item}{if c.notion then ", a notion" else ""})"
  let clause (verb : String) (items : List String) : List String :=
    if items.isEmpty then [] else [s!"{verb} {", ".intercalate items}"]
  let line (standing : Standing) (clauses : List String) : Option String :=
    if clauses.isEmpty then none else some s!"  {standing.declaration}: {"; ".intercalate clauses}"
  (summary,
    standings.filterMap (fun s => line s <| clause "cites" (s.cited.map cited) ++
      clause "supposes" s.conjectures ++
      clause "supposes a formula with" s.conjecturesWithin ++
      clause "uses" (s.provedCitations.map fun p => s!"{cited p.cited}, proved by {p.provedBy}")) ++
    standings.filterMap (fun s => line s (clause "uses chunk theorems" s.chunkTheorems)) ++
    standings.filterMap (fun s =>
      line s (clause "uses external chunk theorems" s.externalChunkTheorems)))

/-- The line that names the books that the file's imports load, if there are any. The file rests on what they define
and prove, and this check has read none of them: each was judged when it was built, or by a check of its own. -/
def importedBooksLine (env : Environment) (found : Standings) : List String :=
  let books := found.libraries.toList.filterMap fun (module, kind) =>
    if kind == .book && module != env.mainModule then some (Arta.Prerequisites.moduleText module) else none
  if books.isEmpty then [] else
    [s!"  rests on {countOf books.length "book"} that it imports, not checked again here: \
      {", ".intercalate books.mergeSort}"]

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
  let { state, messages, .. } ← elaborate path setup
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

/-! ## What a file gives up -/

/-- What a file gives up of what `arta-lean check` asks. -/
structure OptOuts where
  /-- What its project sets, for every file, as `NAME = VALUE`. -/
  project : Array String
  /-- What its text gives up, in the order of the file, each with its place. -/
  inText : Array ArtaRender.OptOutNote

/-- Begin to note what a file gives up (`optOutsNoted`). -/
def noteOptOuts : IO Unit := do
  fileTexts.set #[]
  scopeSettings.set #[]
  Arta.relaxedChecks.set (some {})

/-- What the file `source` was seen to give up since `noteOptOuts`; `project` is the options that its project
sets. Two things are given up:

* a check that was read with its option away from the default (`Arta.relaxedChecks`). It stands where the file
  last sets the option before what the check read, to this value if it does so anywhere: by a command that
  changes it for what follows (`scopeSettings`), or for the text after an `in`. If it sets the option nowhere
  before, the project does, or some code does without a word in the file, and then the check stands where it
  read;
* a check that an attribute waives, `@[degenerate_witness "…"]` or `@[junk_ok "…"]`.

What the file sets is read from the trees of all its texts, so that no message guard can hide it. This is the one
reader of opt-outs: `arta-lean check` names each with its verdict, and a page shows it with the text that it
stands in. -/
def optOutsNoted (source : SourceFile) (project : Options) : IO OptOuts := do
  let text := source.normalized
  let fileMap := FileMap.ofString text
  let place (stx : Syntax) : Nat × Nat := ((stx.getPos?.getD 0).byteIdx, (stx.getTailPos?.getD 0).byteIdx)
  let shown (stx : Syntax) : String :=
    oneLine (String.Pos.Raw.extract text (stx.getPos?.getD 0) (stx.getTailPos?.getD 0))
  let note (optKind : ArtaRender.OptOutKind) (tag name disclosure : String) (start stop : Nat) :
      ArtaRender.OptOutNote :=
    -- A page marks the place, so it has one character at least.
    let stop := if start < stop then stop else (String.Pos.Raw.next text ⟨start⟩).byteIdx
    { span := ⟨source.rawOffset start, source.rawOffset (min stop text.utf8ByteSize)⟩
      line := (position fileMap start).line, optKind, tag, name, disclosure }
  let mut settings ← scopeSettings.get
  let mut notes : Array ArtaRender.OptOutNote := #[]
  for tree in ← fileTexts.get do
    for node in tree.topDown do
      if let some { name := option, written, .. } := Arta.Setup.optionUse? node then
        if (`arta).isPrefixOf option then
          let (start, stop) := place written
          settings := settings.push { option, value := shown (written.getArgs.back?.getD .missing), start, stop }
      if node.isOfKind ``Lean.Parser.Term.attrInstance then
        let waives := if node[1].isOfKind ``Arta.junkOkAttr then some "junk_ok"
          else if node[1].isOfKind ``Arta.degenerateWitnessAttr then some "degenerate_witness" else none
        if let some waiver := waives then
          let (start, stop) := place node
          notes := notes.push (note .waiver "waiver" waiver s!"@[{shown node}]" start stop)
  settings := settings.qsort (·.start < ·.start)
  let mut ofProject : Array String := #[]
  let mut setNowhere : Array Arta.Relaxed := #[]
  let relaxation (check : Arta.Relaxed) : Nat → Nat → ArtaRender.OptOutNote :=
    note .setOption "opt-out" check.option.toString s!"set_option {check.option} {check.value}"
  for check in ((← Arta.relaxedChecks.get).getD {}).toArray do
    let before := settings.filter fun setting => setting.option == check.option && setting.start ≤ check.start
    let bySetting? := (before.filter (·.value == check.value)).back?
    let byProject := (project.find? check.option).any (Arta.optionText · == check.value)
    if byProject then ofProject := ofProject.push s!"{check.option} = {check.value}"
    if byProject && bySetting?.isNone then continue
    match bySetting?.or before.back? with
    | some setting => notes := notes.push (relaxation check setting.start setting.stop)
    | none => setNowhere := setNowhere.push check
  for check in setNowhere do
    -- What was read as a part of a larger text has its place there.
    let isPart := setNowhere.any fun other => other != check && other.option == check.option &&
      other.value == check.value && other.start ≤ check.start && check.stop ≤ other.stop
    unless isPart do notes := notes.push (relaxation check check.start check.stop)
  let earlier (a b : ArtaRender.OptOutNote) : Bool :=
    a.span.start < b.span.start || (a.span.start == b.span.start && a.disclosure < b.disclosure)
  return {
    project := (ofProject.qsort (· < ·)).toList.eraseDups.toArray
    inText := (notes.qsort earlier).toList.eraseDups.toArray }

/-- A verdict's line for `disclosure`. -/
def Disclosure.line (fileMap : FileMap) (disclosure : Disclosure) : String :=
  let line := (position fileMap (disclosure.ref.getPos?.getD 0).byteIdx).line
  s!"  {disclosure.kind}, line {line}: {disclosure.text}"

/-- The failure for an obligation without a justification, at its line. -/
def unjustifiedFailure (fileMap : FileMap) (obligation : Unjustified) : Diagnostic :=
  let line (place : String.Pos.Raw) := (position fileMap place.byteIdx).line
  match obligation with
  | .sentence stx => atLine .obligation (line (stx.getPos?.getD 0)) "sentence has no justification"
  | .recorded place? draft? =>
    let where_ := if place?.isSome then "this obligation" else "an obligation without a place in the source"
    atLine .obligation ((place?.map line).getD 0) <| match draft? with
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

/-- The line where `decl` is declared, or 0. -/
def declarationLine (env : Environment) (decl : Name) : IO Nat :=
  runMetaIn env do
    let ranges ← findDeclarationRanges? decl
    return ranges.map (·.range.pos.line) |>.getD 0

/-- Why the check of axioms refuses the declaration `info` for a `sorry`: it is open itself, or it rests
on open results. If it is complete and has an Arta text, which `verdict?` judges, the message also says
what became of that text. -/
def admissionMessage (info : ConstantInfo) (verdict? : Option Arta.Certify.Certificates.Verdict) :
    MetaM String := do
  let { own, results } ← Arta.Certify.Admissions.ofDeclaration info
  let value := (info.value? (allowOpaque := true)).getD info.type
  let shown := privateToUserName info.name
  if results.isEmpty || own && !Arta.Certify.Admissions.onlyRecovered info.type value then
    let part := if info.isTheorem then "proof" else "definition"
    return s!"{shown}: the {part} is open: it has a `sorry`; finish the {part}"
  let rests := s!"{shown} rests on {if results.size == 1 then "an open result" else "open results"}: \
    {Arta.Certify.Admissions.describe results}"
  let some verdict := verdict? | return rests
  let reading := if own then "did not read its text: Lean reports an error in the proof"
    else if verdict.admission || verdict.unanswered.isSome || verdict.stage == .operational then
      s!"did not read its text: {verdict.why}"
    else s!"read its text, with what is open taken as given, and \
      {if verdict.onlyOpen then "found no fault" else "refused it"}"
  return s!"{rests}. The certified check {reading}"

/-- The messages of the linters that read a whole file. Lean runs them once, with the last command, on
the commands before it. -/
def moduleLinterMessages : Frontend.FrontendM MessageLog := do
  let commands := (← get).commands.pop
  Frontend.runCommandElabM do
    let before ← get
    modify ({ · with messages := {}, snapshotTasks := #[] })
    Command.runModuleLintersAsync commands
    let after ← get
    set before
    return after.snapshotTasks.foldl (init := after.messages) fun found task =>
      task.get.getAll.foldl (init := found) fun found snapshot => found ++ snapshot.diagnostics.msgLog

/-- `elaborateWith`, for a command that gives a verdict on the file. The linters that read a whole file
have their say, as in a build. If nothing failed, Lean's kernel
is asked again about every declaration that the file adds (`Arta.KernelCheck.refusals`), and what
it does not accept joins the messages as an error, at the declaration or else at the command that
added it. -/
def elaborateForVerdict {α : Type} (path : System.FilePath) (setup : FileSetup)
    (commands : IO.Ref MessageLog → Frontend.FrontendM α) (input? : Option String := none) :
    IO (Elaborated α) :=
  elaborateWith path setup (input? := input?) fun messages => do
    let imports := (← Frontend.getCommandState).env
    commandEnvironments.set (some #[])
    let (found, environments) ← try
      let found ← commands messages
      pure (found, (← commandEnvironments.get).getD #[])
    finally
      commandEnvironments.set none
    let linted ← moduleLinterMessages
    messages.modify (· ++ linted)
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
  let generic := { refusal with code := .frontend }
  if failures.contains generic then
    failures.map fun d => if d == generic then refusal else d
  else failures.push refusal

/-- The libraries `env`'s own module declared via `arta_book ... transcribing ...`, read directly
    from `Arta.Prerequisites.transcribedLibraries`. -/
def transcribedLibrariesOf (env : Environment) : Array Name :=
  let raw := (Arta.Prerequisites.transcribedLibraries.getState env).getD env.mainModule #[]
  raw.foldl (init := #[]) fun acc n => if acc.contains n then acc else acc.push n

/-- What the declarations of a file take as given, because nothing they use proves it: each declaration with
a cited result, and each with a conjecture that its statement supposes. -/
structure Assumptions where
  cited : Array (Name × Arta.Cited.Citation) := #[]
  conjectures : Array (Name × Name) := #[]

/-- What the declarations of `env`'s own file take as given, a definition as well as a theorem: a page that
shows them says so. -/
def assumptions (env : Environment) : IO Assumptions := do
  let stated := (env.constants.map₂.toArray.filter fun (name, _) => statedDeclaration env name).qsort
    fun a b => Name.lt a.1 b.1
  runMetaIn env <| stated.foldlM (init := {}) fun found (name, info) => do
    let standing ← Arta.Cited.standingOf info.type
    let name := privateToUserName name
    return {
      cited := found.cited ++ standing.cited.filterMap fun cls => (Arta.Cited.citation? env cls).map (name, ·)
      conjectures := found.conjectures ++ standing.conjectures.map (name, ·) }

/-- Sealed parse/elaboration artifacts returned alongside an accepted `CheckResult` when
    document emission is requested (never emitted on refused checks). -/
structure CheckCapture where
  header : TSyntax ``Lean.Parser.Module.header
  state : Frontend.State
  snapshots : Array CommandSnapshot
  optOutNotes : Array ArtaRender.OptOutNote
  transcribed : Array Name
  assumptions : Assumptions

/-- The one function that judges an author file: `check`, `dev certify` and `dev render-document` ask it. It
checks the file at `path`, whose bytes are `snapshot`'s, as the module and with the options of `setup`. A
defect that it observes decides, whatever part of the check has no answer. With `capture`, an accepted file
also gives what a document of it is made from. -/
def checkCore (path : System.FilePath) (snapshot : SourceSnapshot) (setup : FileSetup)
    (certify : Bool := certificationPipelineComplete) (junk : Arta.Junk.Mode := .fail)
    (notABook : Bool := false) (checkerLib? : Option System.FilePath := none)
    (trust : Arta.Prerequisites.TrustPolicy := {}) (capture : Bool := false) (certifying : Certifying := {}) :
    IO (CheckResult × Option CheckCapture) := do
  let checkerLib ← match checkerLib? with
    | some lib => do
      let lib ← IO.FS.realPath lib
      unless ← (lib / "ArtaReader.olean").pathExists do
        throw <| IO.userError s!"arta-lean: library directory `{lib}` does not contain `ArtaReader.olean`"
      pure lib
    | none => authoritativeCheckerLib
  let source := snapshot.sourceFile.normalized
  let pending ← IO.mkRef (pure () : IO Unit)
  let reading? ← match ← IO.getEnv "ARTA_READING_THEOREM", ← IO.getEnv "ARTA_READING_DIR" with
    | some name, some dir => pure (some (name.toName, System.FilePath.mk dir, snapshot.sourceFile, pending))
    | _, _ => pure none
  let snapshotsRef? ← if capture then some <$> IO.mkRef #[] else pure none
  Arta.unjustifiedObligations.set (some #[])
  acknowledgedJunk.set #[]
  conventionUses.set #[]
  fileDeclarations.set #[]
  conventionReach.set {}
  reportedJunk.set #[]
  spellingRefusals.set #[]
  proseFindings.set #[]
  noteOptOuts
  fileDisclosures.set #[]
  textLeftUnread.set false
  setupKnown.set none
  admissionEchoes.set #[]
  -- The reader's check depends on the artifact alone, never on results computed before it.
  Arta.cacheDisabled.set true
  let { header, state, messages, importsLoaded, found := validation } ←
    elaborateForVerdict path setup (input? := some snapshot.sourceFile.raw)
      (processCommands true (certify := certify) (junk := junk) (reading? := reading?)
        (snapshots? := snapshotsRef?) (certifying := certifying))
  let fileMap := FileMap.ofString source
  -- Command checks also run on Lean's recovery terms. Only a complete frontend
  -- supplies the author's whole file to validation and scope.
  let frontendPassed := !messages.hasErrors
  if frontendPassed then (← pending.get)
  let allErrors := errorsIn messages
  -- Where Lean stopped in a command, only what was found before that can decide (`BeforeStop`). A stop after the last
  -- command, in a linter that reads the whole file or in the kernel, leaves all standing.
  let (errors, mismatches) := match validation.beforeStop? with
    | some before => (before.errors, before.mismatches)
    | none => (allErrors.filter (Arta.Unanswered.ofMessage? ·.data |>.isNone), validation.mismatches)
  if let some message := messages.toList.find? (·.data.hasTag (· == staleImports)) then
    return ({
      mode := .author, target := path.toString, scope := "no verdict", qualifications := []
      optOuts := none, standings := none
      stages := [("frontend", "unreached"), ("validation", "unreached"), ("scope", "unreached")]
      reasons := [⟨.staleImports, ← message.data.toString, none⟩]
      outcome := .inconclusive, summary := "The check gives no verdict against an old build." }, none)
  -- Two faults of the header, each with a code of its own.
  let faults := [(ambiguousModule, Reason.ambiguousModule), (misspelledImport, .misspelledImport)]
  if let some (message, reason) := messages.toList.findSome? fun message =>
      (faults.find? fun (tag, _) => message.data.hasTag (· == tag)).map (message, ·.2) then
    return ({
      mode := .author, target := path.toString, scope := "scope unchecked", qualifications := []
      optOuts := none, standings := none
      stages := [("frontend", "failed"), ("validation", "unreached"), ("scope", "unreached")]
      reasons := [atLine reason message.pos.line (← message.data.toString)]
      outcome := .defective, summary := countOf 1 "error" }, none)
  let mut validationFailed := !validation.mismatches.isEmpty || validation.stop.isSome
  let unjustified := (← Arta.unjustifiedObligations.get).getD #[]
  let phases := declaredPhases state.commands
  unless phases.all (· == Arta.Phase.native.name) do
    IO.eprintln s!"{path}: phase: {", ".intercalate phases.toList}"
  let all := state.commands.flatMap (sentences state.commandState.env)
  let mut failures : Array Diagnostic := #[]
  let noDeclarations := state.commandState.env.constants.map₂.isEmpty
  for s in all do
    match s.justification? with
    | none =>
      validationFailed := true
      failures := failures.push (unjustifiedFailure fileMap (.sentence s.stx))
    | some j =>
      let problems := layoutProblems source s.stx j s.sentence?
      unless problems.isEmpty do validationFailed := true
      failures := failures ++ problems.toArray
  -- An obligation a sentence carries only sometimes is known from elaboration, which records
  -- the ones it drafted or admitted, outside every message and option the file could suppress.
  unless unjustified.isEmpty do validationFailed := true
  failures := failures ++ (recordedBeyond ((all.filter (·.justification?.isNone)).map (·.stx))
    unjustified).map (unjustifiedFailure fileMap)
  for issue in state.commands.flatMap (chainAlignmentProblems state.commandState.env fileMap) do
    validationFailed := true
    failures := failures.push <| atLine .alignment issue.line issue.message
  for message in errors do
    let failure ← frontendFailure message
    unless failure.code == .prose && failures.contains failure do failures := failures.push failure
  let projectOptions ← Language.Lean.reparseOptions setup.options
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
    else IO.eprintln s!"  warning: {detail}"
  -- The reader sees refusals even inside guards and above the book declaration.
  for (ref, why) in ← spellingRefusals.get do
    validationFailed := true
    let failure := atLine .spelling (position fileMap (ref.getPos?.getD 0).byteIdx).line why
    failures := recordRefusal failures failure
  let env := state.commandState.env
  let kind := Arta.Prerequisites.libraryKindOf env
  let setup := (← setupRefusals).filter (·.appliesTo kind)
  let setupStop := setup.findSome? fun refusal =>
    refusal.unanswered.map fun why => { why, ref := refusal.ref, message := refusal.message : Stop }
  if setupStop.isSome then validationFailed := true
  for refusal in setup do
    if refusal.unanswered.isSome then continue
    validationFailed := true
    let line := (position fileMap (refusal.ref.getPos?.getD 0).byteIdx).line
    failures := recordRefusal failures (atLine .setup line refusal.message)
  let found ← standings env checkerLib
  let externalChunks? := if importsLoaded then some found.externalChunks else none
  unless found.nonstandard.isEmpty do validationFailed := true
  -- A file whose commands were not all read may declare one.
  let missingBook := kind.isNone && !notABook && importsLoaded && validation.beforeStop?.isNone
  let isBook := kind == some .book
  -- A declared book needs its reader's consent to every external chunk, even under `--not-a-book`.
  let untrusted := if isBook then untrustedChunks trust found.externalChunks else #[]
  let hasAdmission := found.nonstandard.any (·.2.contains ``sorryAx)
  let scopeStage :=
    if !frontendPassed || hasAdmission || validation.discardedProof then "unreached"
    else if missingBook || !found.provenanceErrors.isEmpty ||
        !found.unresolvedTranscriptionTargets.isEmpty ||
        !found.overlappingChunks.isEmpty || !untrusted.isEmpty ||
        !found.refusals.isEmpty || !found.order.isEmpty then "failed"
    else if isBook then "passed" else "unchecked"
  let echoes ← admissionEchoes.get
  for (ref, why) in mismatches do
    if hasAdmission && echoes.contains (ref, why) then continue
    let line := (position fileMap (ref.getPos?.getD 0).byteIdx).line
    let direct := why.startsWith "the check cannot validate an anonymous `example`:" ||
      why.startsWith "the certified check " || why.startsWith "junk value:"
    -- The native validator can independently find exactly the elaborator's error.
    unless failures.any (fun d => d.span.any (·.line == line) && d.message == why) do
      let detail := if direct then why else s!"the proof does not correspond to its text: {why}"
      failures := failures.push (atLine .validation line detail)
  -- ArtaReader text is a book's: outside one it would
  -- be held to no scope, and its verdict would claim nothing about what its proofs use. A test or
  -- a draft that is not a book says so with `--not-a-book`, and its verdict says the scope was not
  -- checked.
  if missingBook then
    failures := failures.push <| atLine .bookRequired 1 "this file is missing a book declaration: declare `arta_book` in \
      its namespace, or check it with `--not-a-book`, which labels the draft scope unchecked"
  -- A cited result is a parameter, never an axiom: any axiom beyond the standard three fails.
  for (name, extra) in found.nonstandard do
    let other := extra.filter (· != ``sorryAx)
    unless other.isEmpty do
      failures := failures.push <| atLine .axioms (← declarationLine env name) s!"{privateToUserName name} depends on nonstandard axioms {other}"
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
        return Arta.Certify.Admissions.onlyRecovered info.type value &&
          messages.toList.any (fun m => m.severity == .error &&
            ranges.range.pos.line ≤ m.pos.line && m.pos.line ≤ ranges.range.endPos.line)
      unless recovered do
        let line ← declarationLine env name
        let message ← runMetaIn env do
          admissionMessage (← getConstInfo name) (validation.certificates.find? (·.name == name))
        failures := failures.push <| atLine .admission line message
  -- Installation-pinned Almanac and core provenance (never bypassed).
  for err in found.provenanceErrors do
    failures := failures.push (atLine .forgedChunk 1 err.message)
  -- Unresolvable @[transcribes] targets require rebuilding the book.
  for (target, decl) in found.unresolvedTranscriptionTargets do
    let line ← declarationLine env decl
    failures := failures.push (atLine .unresolvedTranscription line
      s!"this book's transcription `{privateToUserName decl}` names `{target}`, \
        which cannot be resolved in the loaded modules: rebuild the book")
  -- External chunks whose module root overlaps a transcribed library root (never bypassed).
  for ov in found.overlappingChunks do
    failures := failures.push (atLine .overlappingChunk 1 ov.message)
  -- External chunks the reader has not consented to.
  for chunk in untrusted do
    failures := failures.push (atLine .externalChunk 1 (untrustedChunkMessage chunk))
  -- The scope guarantee: each declaration of a book uses only what its imports provide.
  for (decl, message) in found.refusals do
    let line ← declarationLine env decl
    failures := failures.push (atLine .scope line message)
  -- Book order: a numbered result uses no later one, nor the library's version of one.
  for violation in found.order do
    let line ← declarationLine env violation.result
    failures := failures.push (atLine .order line violation.text)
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
  let { project := ofProject, inText := optOutNotes } ← optOutsNoted snapshot.sourceFile projectOptions
  let optOuts : List OptOut := ofProject.toList.map ({ text := ·, span := none }) ++
    optOutNotes.toList.map fun note => { text := note.disclosure, span := Span.ofLine? note.line }
  let emptyFile := frontendPassed && state.commands.all structurallyEmptyCommand
  if emptyFile then
    validationFailed := true
    failures := failures.push (atLine .empty 0 "no declarations to check")
  let scope := match kind with
    | some .book => if found.externalChunks.isEmpty then "book" else "book (external chunks)"
    | some .chunk => "chunk, scope unchecked"
    | some .externalChunk => "external chunk, scope unchecked"
    | none => "scope unchecked"
  let validationStage :=
    if !frontendPassed then "unreached" else if validationFailed then "failed" else "passed"
  let stages := [("frontend", if frontendPassed then "passed" else "failed"),
    ("validation", validationStage), ("scope", scopeStage)]
  -- What the whole file was asked, as for its axioms, stands too where it is about a line before that command.
  if let some before := validation.beforeStop? then
    let line := (position fileMap before.start.byteIdx).line
    failures := failures.filter (·.span.any (·.line < line))
  -- The errors after the stop are told with it.
  if failures.isEmpty then if let some (why, message) := stopAmong? allErrors then
    return (unansweredCheck .author path.toString
      [("frontend", "failed"), ("validation", "unreached"), ("scope", "unreached")]
      why (← message.data.toString) (Span.ofLine? message.pos.line) (← allErrors.mapM frontendFailure), none)
  if failures.isEmpty then if let some { why, ref, message } := validation.stop.or setupStop then
    let line := (position fileMap (ref.getPos?.getD 0).byteIdx).line
    return (unansweredCheck .author path.toString
      [("frontend", "passed"), ("validation", "failed"), ("scope", "unreached")]
      why (← message.toString) (Span.ofLine? line), none)
  -- A stage that did not pass has given its reasons above. If one has not, the file is refused still.
  if failures.isEmpty then
    for (reason, stage, result) in [Reason.frontend, .validation, .scope].zip stages do
      if result == "failed" || result == "unreached" then
        failures := failures.push <| atLine reason 0 s!"the {stage} stage \
          {if result == "failed" then "failed" else "was not reached"}, and no error says why. \
          This is a defect in Arta Lean"
  let qualifications :=
    optOuts.map (·.line) ++ ((← fileDisclosures.get).map (·.line fileMap)).toList ++ reported.toList
  if failures.isEmpty then
    let standings ← standingsOf env found
    let (summary, lines) := standingLines standings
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
    let disclosure? := if isBook then
      externalChunkDisclosure found.isTranscription found.externalChunks else none
    let (trusted, disclosures) := match disclosure? with
      | some d => (s!"; {countOf d.chunks.size "external chunk"} trusted (chunk internals unchecked)",
          d.lines d.boundary)
      | none => ("", [])
    let notes := disclosures ++ qualifications ++ conventions ++ reachedConventions ++ importedBooksLine env found ++
      lines ++ scopeLines env found ++ instances ++ acknowledged
    let optOut := if optOuts.isEmpty then "" else "passes with opt-outs; "
    let result : CheckResult := {
      mode := .author, target := path.toString, scope, stages, qualifications := notes, optOuts
      standings := some standings, reasons := [], outcome := .accepted
      summary := s!"{optOut}{status}{checked}{summary}{trusted}{general}{conventionSummary}\
        {reachedSummary}{reportedSummary}"
      externalChunks?, externalChunkDisclosure? := disclosure? }
    let captured ← match snapshotsRef? with
      | some ref =>
        pure (some {
          header, state, snapshots := ← ref.get, optOutNotes
          transcribed := transcribedLibrariesOf env
          assumptions := ← assumptions env
        })
      | none => pure none
    return (result, captured)
  let reasons := failures.toList.eraseDups
  return ({
    mode := .author, target := path.toString, scope, stages, qualifications
    optOuts := if ← textLeftUnread.get then none else some optOuts
    standings := none, reasons, outcome := .defective
    summary := countOf reasons.length "error", externalChunks? }, none)

/-- The check of the file at `path`, read once, as the module and with the options of `setup`. -/
def check (path : System.FilePath) (setup : FileSetup)
    (certify : Bool := certificationPipelineComplete) (junk : Arta.Junk.Mode := .fail)
    (notABook : Bool := false) (checkerLib? : Option System.FilePath := none)
    (trust : Arta.Prerequisites.TrustPolicy := {}) (certifying : Certifying := {}) : IO CheckResult := do
  let snapshot ← SourceSnapshot.read path
  return (← checkCore path snapshot setup certify junk notABook checkerLib? trust (certifying := certifying)).1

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

/-- Parse-only command walk for `--classify-only` transcribed-library discovery:
    retains header/import/hazard errors (from `elaborateWith`), parser errors before any
    skipped declaration, premature terminal commands (`terminalCommandError?`), and elaboration
    errors from `arta_book`/`arta_chunk` itself so discovery never silently fabricates
    `transcribed: []` on broken inputs, while staying reconciled with `transcribedLibrariesOf`. -/
private partial def readTranscribedCommands (sawDecl : IO.Ref Bool) (messages : IO.Ref MessageLog) :
    Frontend.FrontendM Unit := do
  let (cmd, parsed) ← parseNextCommand
  unless (← sawDecl.get) do
    messages.modify (· ++ parsed)
  if declares cmd then
    sawDecl.set true
  else
    let logged ← Frontend.runCommandElabM (Lean.Elab.Tactic.GuardMsgs.runAndCollectMessages cmd)
    Frontend.setMessages logged
    let inner := unwrapCommandIn cmd
    if inner.isOfKind ``Arta.Prerequisites.artaBook ||
        inner.isOfKind ``Arta.Prerequisites.artaChunk then
      messages.modify (· ++ logged)
  if let some err ← terminalCommandError? cmd then
    messages.modify (·.add err)
  unless Parser.isTerminalCommand cmd do readTranscribedCommands sawDecl messages

/-- Discover a substantive module's `Arta.Prerequisites.transcribedLibraries` record via the
    checker's own elaboration path (`elaborateWith` + `transcribedLibrariesOf`), refusing
    broken headers, missing imports, premature `#exit`, or invalid `arta_book` declarations
    instead of discarding messages. -/
def discoverTranscribedLibraries (path : System.FilePath) (snapshot : SourceSnapshot)
    (setup : FileSetup) : IO (Except String (Array Name)) := do
  let sawDecl ← IO.mkRef false
  let { state, messages, .. } ← elaborateWith path setup (readTranscribedCommands sawDecl)
    (input? := some snapshot.sourceFile.raw)
  if messages.hasErrors then
    let mut errs : Array String := #[]
    for m in messages.toList do
      if m.severity == .error then
        errs := errs.push s!"line {m.pos.line}: {← m.data.toString}"
    return .error ("; ".intercalate errs.toList)
  return .ok (transcribedLibrariesOf state.commandState.env)

/-- All non-empty original token trivia substrings (`leading` and `trailing`) in `stx`, walking
one branch of any `choiceKind` node. Every Lean comment outside docstrings lives inside these
token trivia substrings; string literals and French-quoted identifiers never do. -/
partial def originalTrivia : Syntax → Array Substring.Raw
  | .node _ kind args =>
    if kind == choiceKind && args.size > 0 then originalTrivia args[0]!
    else args.flatMap originalTrivia
  | .atom info _ | .ident info .. => match info with
    | .original leading _ trailing _ =>
      #[leading, trailing].filter fun trivia => trivia.startPos.byteIdx < trivia.stopPos.byteIdx
    | _ => #[]
  | .missing => #[]

/-- The byte ranges of the whitespace in `stx`, before and after each token, that holds a comment
or ends a line: every comment is in one, and so is every line's end outside a token. -/
def lineTrivia (stx : Syntax) : Array (Nat × Nat) :=
  (originalTrivia stx).filterMap fun trivia =>
    if trivia.toString.all (fun c => c == ' ' || c == '\t' || c == '\r') then none
    else some (trivia.startPos.byteIdx, trivia.stopPos.byteIdx)

/-- Partition one verified Lean token-trivia substring into its comment bounds using Lean's own
    comment consumers (`Parser.takeUntilFn (· == '\n')` and `Parser.finishCommentBlock`), matching
    Lean's lexer on bare `\r` inside line comments and nested `/- ... -/` blocks.
    Returns bounds in the trivia substring's coordinate system, mapped to raw bytes once by caller. -/
private def commentsInNormalizedTrivia (env : Environment) (trivia : Substring.Raw) :
    Array (ArtaRender.CommentKind × Nat × Nat) := Id.run do
  let base := trivia.startPos.byteIdx
  if base ≥ trivia.stopPos.byteIdx then return #[]
  let slice := trivia.toString
  if !slice.contains "--" && !slice.contains "/-" then return #[]
  -- Normalize only `\r\n` -> `\n` (preserving bare `\r` as Lean's `crlfToLf` does); this is an
  -- identity on already-normalized file trivia and also keeps CRLF manuscript trivia exact.
  let sf := SourceFile.ofString slice
  let s := sf.normalized
  let ictx := Parser.mkInputContext s "<trivia>" (normalizeLineEndings := false)
  let pmctx : Parser.ParserModuleContext := { env, options := {} }
  let s0 := Parser.mkParserState s
  let stop := s.rawEndPos
  let mut out : Array (ArtaRender.CommentKind × Nat × Nat) := #[]
  let mut pos : String.Pos.Raw := 0
  while pos < stop do
    if String.Pos.Raw.substrEq s pos "--" 0 2 then
      let st := (Parser.takeUntilFn (· == '\n')).run ictx pmctx {} (s0.setPos ⟨pos.byteIdx + 2⟩)
      let cLo := base + sf.rawOffset pos.byteIdx
      let cHi := base + sf.rawOffset st.pos.byteIdx
      if cLo < cHi then out := out.push (.line, cLo, cHi)
      pos := if st.pos > pos then st.pos else stop
    else if String.Pos.Raw.substrEq s pos "/-" 0 2 then
      let st := (Parser.finishCommentBlock false 1).run ictx pmctx {} (s0.setPos ⟨pos.byteIdx + 2⟩)
      let cLo := base + sf.rawOffset pos.byteIdx
      let cHi := base + sf.rawOffset st.pos.byteIdx
      if cLo < cHi then out := out.push (.block, cLo, cHi)
      pos := if st.pos > pos then st.pos else stop
    else
      pos := String.Pos.Raw.next s pos
  return out

/-- Sorted, disjoint raw-byte comment spans extracted strictly from Lean's original token trivia
(`originalTrivia`) across `trees` (header, commands including `eoi`, and re-parsed `readTexts`)
using Lean's own comment consumers on normalized trivia and mapping bounds once via `mapPos`. Never
scans code bodies, string literals, or French-quoted identifiers. -/
def triviaComments (env : Environment) (raw : ByteArray) (mapPos : Nat → Nat) (trees : Array Syntax) :
    Array (ArtaRender.CommentKind × ArtaRender.ByteSpan) := Id.run do
  let mut trivias : Array Substring.Raw := #[]
  for tree in trees do
    for trivia in originalTrivia tree do
      if trivia.startPos.byteIdx < trivia.stopPos.byteIdx then
        trivias := trivias.push trivia
  let sortedTrivias := trivias.qsort fun a b =>
    a.startPos.byteIdx < b.startPos.byteIdx ||
      (a.startPos.byteIdx == b.startPos.byteIdx && a.stopPos.byteIdx > b.stopPos.byteIdx)
  let mut rawComments : Array (ArtaRender.CommentKind × ArtaRender.ByteSpan) := #[]
  let mut lastStop := 0
  for trivia in sortedTrivias do
    if trivia.stopPos.byteIdx ≤ lastStop then continue
    for (ck, nLo, nHi) in commentsInNormalizedTrivia env trivia do
      let rLo := mapPos nLo
      let rHi := mapPos nHi
      if rLo < rHi && rHi ≤ raw.size then
        rawComments := rawComments.push (ck, ⟨rLo, rHi⟩)
    lastStop := trivia.stopPos.byteIdx
  let sorted := rawComments.qsort fun a b =>
    a.2.start < b.2.start || (a.2.start == b.2.start && a.2.stop > b.2.stop)
  let mut out : Array (ArtaRender.CommentKind × ArtaRender.ByteSpan) := #[]
  let mut cur := 0
  for entry@(_, sp) in sorted do
    if sp.start < cur then continue
    out := out.push entry
    cur := sp.stop
  return out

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
  let { state, messages, .. } ← elaborateWith path setup (readCommands parseOnly)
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
  let { state, messages, found := validation, .. } ← elaborate path setup (validate := true) (certify := false)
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
  let { messages, found := proofs, .. } ← elaborateWith path setup tokenizeCommands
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
  let { messages, found := reports, .. } ← elaborateWith path setup coreCommands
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
  let { messages, .. } ← elaborateWith path setup (slotsCommands reports)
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

/-- What the reader's other checks say of a theorem's command. It is known only where the validator read the
theorem's text: a count of zero is no acceptance elsewhere. -/
def validatorVerdict (v : Arta.Certify.Certificates.Verdict) : String :=
  if !v.validatorKnown then "unknown" else
  if v.mismatches > 0 then "refused" else "accepted"

/-- An optional observed count table; absence is distinct from a measured empty table. -/
def observedCountsJson : Option (List (String × Nat)) → Json
  | none => Json.null
  | some entries => Json.mkObj (entries.map fun (kind, count) => (kind, toJson count))

/-- A certificate, with the conventions that its proof cites, and those that it reaches without citing
them. Core moves and source syntax forms are distinct. Only the checker's diagnostic coordinates
are supplied here; unobserved coordinates and claim timings remain null. -/
def certificateJson (path : System.FilePath) (v : Arta.Certify.Certificates.Verdict)
    (conventions reached : Array String) : Json :=
  json% {"kind": "theorem", "file": $(path.toString), "name": $(v.name.toString),
    "stage": $(v.stage.name), "why": $(v.why), "validator": $(validatorVerdict v),
    "validator_mismatches": $(v.mismatches), "steps": $(v.stepCount),
    "claims": $(Json.mkObj (v.claims.map fun (kind, count) => (kind, toJson count))),
    "rows_tried": $(v.tried), "notes": $(v.notes), "noted_facts": $(v.noted),
    "identifications": $(v.identifications.map (·.toString)),
    "open_results": $(v.openResults.map (·.map fun result => json% {
      "name": $(result.name.toString), "module": $(result.module?.map (·.toString))})),
    "conventions": $(conventions), "reached_conventions": $(reached),
    "claim_millis": $(if v.claimMeasured then toJson v.claimMillis else Json.null),
    "row_counts": $(observedCountsJson v.rowCounts?),
    "core_form_counts": $(observedCountsJson v.coreFormCounts?),
    "failure_row": $(v.failure?.map (·.row)), "failure_form": null,
    "failure_core_form": $(v.failure?.bind (·.coreForm?)),
    "failure_path": $(v.failure?.bind (·.sourcePath?)),
    "failure_row_witness": $(v.failure?.map (·.rowWitness)),
    "pipeline_complete": $(certificationPipelineComplete)}

/-- `arta-lean dev certify FILE`: the verdict of `judge`, which is `check` with the reader's flags, and
each certificate that it makes. A certificate is written to `report` as it is reached, since the file's own
code can print to stdout meanwhile: one line for each theorem, the stage it was refused at or `checked`.
Then come the counts by stage. The summary is written last, so that a report without one is known to be
cut short. Nothing passes that `judge` does not accept. -/
def certifyFileCommand (report : IO.FS.Stream) (path : System.FilePath) (json : Bool)
    (explain? : Option String) (judge : Certifying → IO CheckResult) : IO UInt32 := do
  let verdicts ← IO.mkRef #[]
  let result ← judge { explain?, observe := fun env v => do
    let conventions := Arta.Junk.citedConventions env v.name
    let reached := (← withConventionReach (conventionsReachedUncited env v.name)).map (·.name)
    if json then report.putStrLn (certificateJson path v conventions reached).compress
    else
      if v.stage == .checked then report.putStrLn s!"  {v.line}" else IO.eprintln s!"  {v.line}"
      for line in v.notes do report.putStrLn s!"    {line}"
      unless conventions.isEmpty do
        report.putStrLn s!"    under the conventions {", ".intercalate conventions.toList}"
      unless reached.isEmpty do
        report.putStrLn s!"    reaching the conventions {", ".intercalate reached.toList}"
      unless v.identifications.isEmpty do
        report.putStrLn s!"    under the identifications \
          {", ".intercalate (v.identifications.toList.map toString)}"
    report.flush
    verdicts.modify (·.push v) }
  let verdicts ← verdicts.get
  let unexplained? := explain?.filter fun name =>
    !verdicts.any (Arta.Certify.Certificates.selects name ·.name)
  let errors := result.reasons.map (·.line) ++
    unexplained?.toList.map fun name => s!"no Arta proof is named {name}"
  for error in errors do IO.eprintln s!"{path}: {error}"
  let stages := (verdicts.map (·.stage.name)).toList.eraseDups
  let counts := stages.map fun stage => (stage, (verdicts.filter (·.stage.name == stage)).size)
  if json then
    report.putStrLn (json% {"kind": "summary", "schema": 2, "file": $(path.toString),
      "status": $(result.outcome.status), "proofs": $(verdicts.size), "error_count": $(errors.length),
      "stages": $(Json.mkObj (counts.map fun (stage, count) => (stage, toJson count))),
      "pipeline_complete": $(certificationPipelineComplete)}).compress
  let refused := unexplained?.isSome || verdicts.any (·.stage != .checked)
  let code := if result.outcome == .accepted && refused then 1 else result.outcome.exitCode
  let counts := ", ".intercalate (counts.map fun (stage, count) => s!"{count} {stage}")
  finish path.toString code s!"{verdicts.size} ArtaReader proofs: {counts}; {result.summary}"

/-- The order in which the specification lists sentence forms, by module. -/
def moduleOrder : List Name :=
  [`ArtaReader.Sentence, `ArtaReader.Structure, `ArtaReader.Words, `ArtaReader.Cases, `ArtaReader.Conditions,
    `ArtaReader.Similarly, `ArtaReader.Formulas, `ArtaReader.Properties, `ArtaReader.Operations,
    `ArtaReader.RealizeCases, `ArtaReader.Theorems, `ArtaReader.Theories, `ArtaReader.Standing,
    `ArtaReader.Identifications,
    `ArtaReader.Transcription]

/-- The forms that the vocabulary lists, each with its docstring on one line, in that order. They are
those the tokenizer must read, each a clause there. -/
def documentedForms (env : Environment) : IO (Array (Name × String)) := do
  let mut documented : Array (Nat × Nat × Name × String) := #[]
  for kind in ← Arta.Certify.vocabularyKinds env do
    let some doc ← findDocString? env kind | continue
    let module := (env.getModuleIdxFor? kind).bind (env.header.moduleNames[·]?) |>.getD .anonymous
    let line := (declRangeExt.find? env kind).map (·.range.pos.line) |>.getD 0
    documented := documented.push (moduleOrder.idxOf module, line, kind, oneLine doc)
  return (documented.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)).map (·.2.2)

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
    one the page shows, and never mentions a type's universe. Each token below is refused in \
    ArtaReader text where the table says, under its option; elsewhere, and in Lean code, it keeps \
    its meaning.\n\n| Refused | Where | Write | VS Code | Option |\n|---|---|---|---|---|\n"
  for row in Arta.Spelling.table do
    let where_ := if row.context.isEmpty then "everywhere" else row.context
    let shortcut := if row.shortcut.isEmpty then "" else
      s!"`{row.shortcut}`{if row.artaInput then " (Arta input method)" else ""}"
    out := out ++ s!"| `{cell row.refused}` | {cell where_} | {cell row.write} | {shortcut} | \
      `{row.check.option}` |\n"
  return out

/-- The vocabulary section of the specification, from the ArtaReader environment. -/
def vocabularyMarkdown (env : Environment) : IO String := do
  let mut out := "<!-- Generated by `arta-lean vocabulary` from the word table and the \
    sentences' docstrings. -->\n\n"
  out := out ++ "## Arta Lean vocabulary\n\nAuthor files use the forms below, including Lean terms and `by` tactics. " ++
    "Indexed manuscripts use the restricted grammar in `checker/README.md`. " ++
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
    than its sentence.\n\n"
  for (_, doc) in ← documentedForms env do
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
`MODULE:LINE: message`, acknowledged ones included, then the counts by operation and side. With
`--junk=fail`, the default, the sweep fails when any finding is unacknowledged; with `--junk=report` it
reports them and passes, as the corpus tier runs it until the corpus rewrite sorts them. A
declaration the check could not read (an exception, or a walk it could not finish) and a junk value
it could not decide are counted apart, and are never findings. The sweep stops at them where a check
would (`Junk.Mode.effectOf`): it exits 3, unless a finding fails it. A `PREFIX` that
selects no module fails in either mode. Progress goes to standard error. The search path is Lean's
(`LEAN_PATH`), so that `lake env` points it at a checkout's build, and another checkout's build can
come first. -/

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
  if let some why := Arta.CitedCheck.nothingUnder? env pfx then
    return ← finish "arta-lean dev junk" 1 why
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
  let mut undecided := 0
  let mut requiredDomains := 0
  let mut refuses := false
  let mut stops := false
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
          unfinished := some (.fault, toString e) }
        pure #[unreadable]
    let spent := ((← IO.getNumHeartbeats) - before) / 1000
    if spent > heaviest.2 then heaviest := (name, spent)
    for f in findings do
      let message ← f.messageData.toString
      match mode.effectOf f with
      | .passes => IO.println s!"{module}:{line}: {message}"
      | .refuses => refuses := true; IO.eprintln s!"{module}:{line}: {message}"
      | .stops _ => stops := true; IO.eprintln s!"{module}:{line}: {message}"
      if f.undecided.isSome then
        undecided := undecided + 1
        continue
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
        findings, {undecided} undecided, {unread} unread, {((← IO.monoMsNow) - start) / 1000} s"
      stderr.flush
  IO.println s!"arta-lean dev junk: {decls.size} declarations under {pfx}, {unacknowledged} findings, \
    {acknowledged} acknowledged, {conventions} under cited conventions, {unusedCitations} cited \
    conventions unused, {undecided} undecided, {unread} declarations the check could not read"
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
  -- An observed defect decides before a stop, as in a check.
  finish "arta-lean dev junk" (if refuses then 1 else if stops then 3 else 0)
    s!"{decls.size} declarations under {pfx}, {unacknowledged} findings, {undecided} undecided, {unread} unread, \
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
discharge's proof uses an axiom beyond the standard three, when instance synthesis disagrees, when a
result breaks the book's order, or when `PREFIX` selects no module. Importing the book runs the code
its modules register for that. The search path is Lean's (`LEAN_PATH`), as for `arta-lean dev junk`. -/

def citationsCommand (root : Name) (pfx : Name) : IO UInt32 := do
  let env ← importModules #[{ module := root }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "arta-lean dev citations", fileMap := default }
  let ((report, _), _) ← ((Arta.CitedCheck.check pfx).run {} {}).toIO ctx { env }
  for line in report.lines env (includeVerdict := false) do
    if line.startsWith "error: " then IO.eprintln line else IO.println line
  finish "arta-lean dev citations" (if report.failures.isEmpty then 0 else 1) report.summary

/-! ## The scope guarantee over built modules

`arta-lean dev scope [--json] MODULE…` finds every recorded book that is a module named, or one
below it that it loads, and judges each as `arta-lean check` judges a book
(`ArtaReader.Prerequisites`): by itself (`judgeAlone`), each declaration against what the book's own
imports provide. It prints each refusal, then the counts; it fails if any declaration is refused, or
if a module named selects no book, and before it judges any if the disk has another name for a
module's file. A book that imports or assumes an external chunk is refused unless `--trust-chunks`
covers the chunk; with consent, standard error says what was not checked. `--json` prints one object
a line, for the migration script (`scripts/c2/scope_migrate.py`). `arta-lean dev scope --core` prints
ArtaReader's core. -/

open Arta.Prerequisites (moduleText)

/-- The chunks of `scope` whose imports declare the constant `name`, the ones that import least
first: those that could vouch for it, the first most narrowly. The module that declares `name` is
the one the book's own load finds (`Scope.ownerIndex?`). `closures` caches each chunk's
imports, by module index. -/
def providers (scope : Arta.Prerequisites.Scope) (closures : IO.Ref (Std.HashMap Nat (Std.HashSet Nat)))
    (name : Name) : MetaM (Array Name) := do
  let some index := scope.ownerIndex? name | return #[]
  let byName := Arta.Prerequisites.moduleIndices scope.env
  let mut found : Array (Name × Nat) := #[]
  for (chunk, kind) in scope.libraries do
    unless kind == .chunk do continue
    let some chunkIndex := byName.get? chunk | continue
    let closure ← match (← closures.get).get? chunkIndex with
      | some closure => pure closure
      | none => do
        let closure := (Arta.Prerequisites.importClosure scope.env byName #[chunkIndex]).foldl
          (init := ({} : Std.HashSet Nat)) fun closure i =>
            if i == chunkIndex then closure else closure.insert i
        closures.modify (·.insert chunkIndex closure)
        pure closure
    if closure.contains index then found := found.push (chunk, closure.size)
  return (found.qsort fun a b => a.2 < b.2).map (·.1)

/-- A module's name as it crosses to the process that judges a book, and back. A type of its own,
so that a name can cross in no other form. -/
structure SentModule where
  name : Name
  deriving BEq

/-- Lean's symbol mangling: ASCII letters, digits and underscores, so a list of these can be
separated by commas and none looks like a flag. No printed form of a name serves: Lean's escaped
one does not read back a component that holds a closing guillemet. -/
def SentModule.encode (module : SentModule) : String := module.name.mangle ""

def SentModule.decode (text : String) : Except String SentModule :=
  match Name.demangle? text with
  | some name => .ok { name }
  | none => .error s!"`{text}` does not encode a module's name"

instance : ToJson SentModule := ⟨fun module => toJson module.encode⟩
instance : FromJson SentModule := ⟨fun json => json.getStr? >>= SentModule.decode⟩

/-- The class that the type of a refused constant concludes in, or an eliminator's type. The texts
in this and the types below are those the JSON rows print. -/
structure RefusedClass where
  name : String
  module : String
  isClass : Bool
  patternOk : Bool
  providers : Array String
  deriving ToJson, FromJson

/-- Why the judgement of a declaration refuses a constant (`Arta.Prerequisites.Refusal`). -/
inductive JudgedReason where
  | outside (kind «from» : String) (isInstance : Bool) (cls : Option RefusedClass)
      (eliminated : Option String)
  | nonstandardAxiom
  | transcribedOutside (library : String)
  | site (eliminator source «from» : String)
  | unknownSite (eliminator : String)
  | procedureLemma
  | procedure (name : String)
  /-- `from` is the module that declares the theorem. -/
  | setup («from» : SentModule)
  | overlappingChunk (chunk libraryRoot : String)
  deriving ToJson, FromJson

/-- One refusal of a book. -/
inductive RefusalRow where
  /-- A transcription whose target the loaded modules do not declare. -/
  | unresolvedTarget (decl target message : String)
  /-- An external chunk inside a library the book transcribes. -/
  | overlappingChunk (chunk transcribed libraryRoot message : String)
  /-- An external chunk that the reader has not consented to. -/
  | untrustedChunk (chunk message : String)
  | judged (decl constant message : String) (providers : Array String) (reason : JudgedReason)
  deriving ToJson, FromJson

/-- The module above whose `arta_book` the refused theorem stands, if that is why it is refused. -/
def RefusalRow.setupModule? : RefusalRow → Option SentModule
  | .judged _ _ _ _ (.setup from_) => some from_
  | _ => none

def RefusalRow.message : RefusalRow → String
  | .unresolvedTarget _ _ message | .overlappingChunk _ _ _ message | .untrustedChunk _ message
  | .judged _ _ message _ _ => message

/-- The JSON of one refusal of the book `book`, which `module` names in every row. -/
def RefusalRow.json (book : Name) (row : RefusalRow) : Json :=
  let fields : List (String × Json) := match row with
    | .unresolvedTarget decl target _ => [("decl", toJson decl), ("constant", toJson target),
        ("reason", toJson "unresolvedTranscriptionTarget")]
    | .overlappingChunk chunk transcribed libraryRoot _ => [("decl", Json.null),
        ("constant", Json.null), ("reason", toJson "overlappingChunk"),
        ("externalChunk", toJson chunk), ("transcribed", toJson transcribed),
        ("libraryRoot", toJson libraryRoot)]
    | .untrustedChunk chunk _ => [("decl", Json.null), ("constant", Json.null),
        ("reason", toJson "externalChunk"), ("externalChunk", toJson chunk)]
    | .judged decl constant _ providers reason =>
      [("decl", toJson decl), ("constant", toJson constant), ("providers", toJson providers)] ++
      match reason with
      | .outside kind from_ isInstance cls eliminated =>
        [("reason", toJson "outside"), ("kind", toJson kind), ("from", toJson from_),
          ("instance", toJson isInstance), ("class", toJson (cls.map (·.name)))] ++
        (eliminated.map fun ind => ("inductive", toJson ind)).toList ++
        match cls with
        | some cls => [("classModule", toJson cls.module), ("isClass", toJson cls.isClass),
            ("patternOk", toJson cls.patternOk), ("classProviders", toJson cls.providers)]
        | none => []
      | .nonstandardAxiom => [("reason", toJson "axiom")]
      | .transcribedOutside library =>
        [("reason", toJson "transcribedOutside"), ("library", toJson library)]
      | .site eliminator source from_ => [("reason", toJson "site"),
          ("eliminator", toJson eliminator), ("source", toJson source), ("from", toJson from_)]
      | .unknownSite eliminator =>
        [("reason", toJson "unknownSite"), ("eliminator", toJson eliminator)]
      | .procedureLemma => [("reason", toJson "procedureLemma")]
      | .procedure name => [("reason", toJson "procedure"), ("procedure", toJson name)]
      | .setup from_ => [("reason", toJson "setup"), ("from", toJson (moduleText from_.name))]
      | .overlappingChunk chunk libraryRoot => [("reason", toJson "overlappingChunk"),
          ("externalChunk", toJson chunk), ("libraryRoot", toJson libraryRoot)]
  Json.mkObj ([("module", toJson (moduleText book)), ("message", toJson row.message)] ++ fields)

/-- The row of one refusal of `decl`. -/
def refusalRow (scope : Arta.Prerequisites.Scope)
    (closures : IO.Ref (Std.HashMap Nat (Std.HashSet Nat))) (decl : Name)
    (refusal : Arta.Prerequisites.Refusal) (message : String) : MetaM RefusalRow := do
  let subject := match refusal.reason with
    | .site _ source => source
    | _ => refusal.constant
  let providersOf (constant : Name) : MetaM (Array String) :=
    return (← providers scope closures constant).map moduleText
  let subjectProviders ← providersOf subject
  let reason : JudgedReason ← match refusal.reason with
    | .outside kind from_ => do
      let kindName := match kind with
        | .proof => "proof" | .proofData => "proofData" | .eliminator _ => "eliminator"
        | .typeFormer => "typeFormer" | .notion => "notion"
        | .nonstandardAxiom => "axiom" | .standardAxiom => "standardAxiom" | .admitted => "sorry"
      let eliminated := match kind with
        | .eliminator ind => some ind
        | _ => none
      -- The class its type concludes in, or the eliminator's type, with the chunks that import it.
      let cls ← match eliminated with
        | some ind => pure (some ind)
        | none => do
          let some info := scope.find? refusal.constant | pure none
          let head ← Arta.Prerequisites.classOfInstanceType info.type
          pure (head.filter scope.isClass)
      let cls ← cls.mapM fun c => return {
        name := c.toString
        module := moduleText (scope.moduleOf c)
        isClass := scope.isClass c
        patternOk := (← Arta.Prerequisites.patternRefusal c).isNone
        providers := ← providersOf c }
      pure (.outside kindName (moduleText from_) (scope.isInstance refusal.constant) cls
        (eliminated.map (·.toString)))
    | .nonstandardAxiom => pure .nonstandardAxiom
    | .transcribedOutside library => pure (.transcribedOutside (moduleText library))
    | .site eliminator source => pure (.site eliminator.toString source.toString
        (moduleText (scope.moduleOf source)))
    | .unknownSite eliminator => pure (.unknownSite eliminator.toString)
    | .procedureLemma _ => pure .procedureLemma
    | .procedure name => pure (.procedure name.toString)
    | .setup declaring => pure (.setup { name := declaring })
    | .overlappingChunk chunk libraryRoot =>
      pure (.overlappingChunk (moduleText chunk) (moduleText libraryRoot))
  return .judged (privateToUserName decl).toString refusal.constant.toString message
    subjectProviders reason

/-- A module whose record of what it is cannot be believed (`Arta.Prerequisites.ProvenanceError`). -/
structure ProvenanceRow where
  module : SentModule
  message : String
  deriving BEq, ToJson, FromJson

/-- A module's compiled file can say another name than the module's only because of its letter case, or its
Unicode form: the file was built before its source was renamed, and the disk still opens it. The row then says
which directory or file of the build has the old name. -/
def ProvenanceRow.of (error : Arta.Prerequisites.ProvenanceError) : IO ProvenanceRow := do
  let row := { module := { name := error.module }, message := error.message }
  let .forgedModuleIdentity claimed _ := error.origin | return row
  let some directory ← (← searchPathRef.get).findRootWithExt "olean" error.module | return row
  let fileOf (module : Name) : IO (Option System.FilePath) := realPath? (modToFilePath directory module "olean")
  let some file ← fileOf error.module | return row
  unless (← fileOf claimed) == some file do return row
  let shared := (error.module.components.zip claimed.components).takeWhile fun (now, before) => now == before
  let old := (claimed.components.take (shared.length + 1)).foldl (fun path part =>
    path / part.toString (escape := false)) directory
  let old := if shared.length + 1 == claimed.components.length then old.addExtension "olean" else old
  return { row with message := s!"the compiled file of `{moduleText error.module}` was built as \
    `{moduleText claimed}`, before its source was renamed. Remove `{old}`, and build again" }

/-- A provenance error as a report writes it. -/
def ProvenanceRow.line (json : Bool) (row : ProvenanceRow) : String :=
  let module := moduleText row.module.name
  if json then
    (Json.mkObj [
      ("module", toJson module),
      ("decl", Json.null),
      ("constant", Json.null),
      ("reason", toJson "forgedChunk"),
      ("message", toJson row.message)
    ]).compress
  else s!"{module}: {row.message}"

/-- What a report says of a book: a refusal, or a line that refuses nothing. -/
inductive ReportEntry where
  | refusal (row : RefusalRow)
  /-- The adoptions a declaration relies on. -/
  | adoptions (text : String)
  deriving ToJson, FromJson

/-- What the check of one book found. It holds no count of the refusals: the entries give it. -/
structure BookVerdict where
  /-- The provenance errors among the modules the book loads. -/
  provenance : Array ProvenanceRow
  /-- The external chunks that the book imports or that are assumed for it. Each needs the reader's
  consent, which `scopeCommand` has. -/
  externalChunks : Array SentModule
  /-- Whether the book transcribes a library (`externalChunkDisclosure`). -/
  isTranscription : Bool
  /-- In the order of a report. -/
  entries : Array ReportEntry
  /-- How many declarations were judged. -/
  declarations : Nat
  deriving ToJson, FromJson

/-- The refusals of the book, in the order of a report. -/
def BookVerdict.refusals (verdict : BookVerdict) : Array RefusalRow :=
  verdict.entries.filterMap fun
    | .refusal row => some row
    | .adoptions _ => none

/-- `verdict` with a refusal of the book for each of `chunks`, external chunks that its reader does
not trust. `reaches` is how it reaches them (`untrustedChunkMessage`). -/
def BookVerdict.refuseChunks (verdict : BookVerdict) (chunks : Array Name) (reaches : String) :
    BookVerdict :=
  let rows : Array ReportEntry := chunks.map fun chunk =>
    .refusal (.untrustedChunk (moduleText chunk) (untrustedChunkMessage chunk reaches))
  { verdict with entries := rows ++ verdict.entries }

/-- What the process that judges a book (`judgeBookCommand`) tells the one that reports it
(`judgeAlone`): the module it was given, and the verdict if that module is a book in its load. -/
inductive BookRecord where
  | notABook (module : SentModule)
  | judged (module : SentModule) (verdict : BookVerdict)
  deriving ToJson, FromJson

/-- Judge the module `index` of `env`, if it is a built book, against what its imports and the
modules `assumed` provide. -/
def judgeBook (env : Environment) (index : Nat) (assumed : Array Name)
    (checkerLib : System.FilePath) : IO BookRecord := do
  let provenanceErrors ← Arta.Prerequisites.verifyChunkProvenance env (some checkerLib)
  let closures ← IO.mkRef ({} : Std.HashMap Nat (Std.HashSet Nat))
  runMetaIn env do
    let scope ← Arta.Prerequisites.scopeIn env (some index) assumed
    unless scope.isBook do return .notABook { name := scope.module }
    let judged ← scope.judgeModule
    let mut entries : Array ReportEntry := #[]
    for (target, decl) in scope.unresolvedTranscriptionTargets do
      entries := entries.push <| .refusal <| .unresolvedTarget (privateToUserName decl).toString
        target.toString s!"this book's transcription `{privateToUserName decl}` names `{target}`, \
          which cannot be resolved in the loaded modules: rebuild the book"
    for ov in scope.overlappingChunks do
      entries := entries.push <| .refusal <| .overlappingChunk (moduleText ov.chunk)
        (moduleText ov.transcribed) (moduleText ov.libraryRoot)
        ov.message
    -- The adoption statements on which accepted proofs rely, each once, by its sentence.
    for (label, judgement) in reportedJudgements env judged do
      unless judgement.identifications.isEmpty do
        let descriptions := Arta.Identification.adoptionDescriptions env
          judgement.identifications
        entries := entries.push <| .adoptions
          s!"{label}: under identifications {", ".intercalate descriptions}"
    for (decl, judgement) in judged do
      for refusal in judgement.refusals do
        let what := Arta.Identification.reportedName env decl
        let message ← (← scope.refusalMessage m!"`{what}`" #[refusal]).toString
        entries := entries.push <| .refusal (← refusalRow scope closures decl refusal message)
    return .judged { name := scope.module } {
      provenance := ← provenanceErrors.mapM (ProvenanceRow.of ·)
      externalChunks := scope.externalChunks.map ({ name := · })
      isTranscription := isTranscription scope
      entries, declarations := judged.size }

/-- The lines of a report on `book`. JSON is the refusal stream that the migration tool reads, one
row for each refusal. A plain report says a message once, however many refusals it is the message
of, and names the adoptions too. So its lines do not count the refusals: `BookVerdict.refusals`
does. -/
def BookVerdict.report (verdict : BookVerdict) (book : Name) (json : Bool) : Array String :=
  if json then verdict.refusals.map fun row => (row.json book).compress
  else Id.run do
    let mut lines : Array String := #[]
    let mut said : Std.HashSet String := {}
    for entry in verdict.entries do
      match entry with
      | .adoptions text => lines := lines.push s!"{moduleText book}: {text}"
      | .refusal row =>
        if said.contains row.message then continue
        said := said.insert row.message
        lines := lines.push s!"{moduleText book}: {row.message}"
    return lines

/-- `arta-lean dev scope --alone BOOK`, which `judgeAlone` runs: judge `book` in an environment
imported for it and `assumed` alone, and print its `BookRecord`. -/
def judgeBookCommand (book : Name) (assumed : Array Name) : IO UInt32 := do
  -- What an imported module's initializers print must not mix with the record. This is a guard
  -- against accidents only: see `judgeAlone`.
  let record ← IO.withStdout (← IO.getStderr) do
    let checkerLib ← authoritativeCheckerLib
    let env ← importModules ((#[book] ++ assumed).map ({ module := · })) {} (loadExts := true)
    let some index := env.getModuleIdx? book
      | throw <| IO.userError s!"`{moduleText book}` is not among the modules loaded for it"
    judgeBook env index.toNat assumed checkerLib
  IO.println (toJson record).compress
  return 0

/-- The arguments that give `book` and `assumed` to `judgeBookCommand`, or the name that would
reach it as another. -/
def judgeArguments (book : Name) (assumed : Array Name) : Except String (Array String) := do
  let encode (module : Name) : Except String String := do
    let text := SentModule.encode { name := module }
    unless (SentModule.decode text).toOption == some { name := module } do
      throw s!"the name `{moduleText module}` cannot be passed to its check"
    return text
  let assumed ← assumed.mapM encode
  return #["dev", "scope", "--alone"] ++
    (if assumed.isEmpty then #[] else #["--assume", ",".intercalate assumed.toList]) ++
    #["--", ← encode book]

/-- Fails unless the text that a report gives for the name of `book` reads back as that name. A
reader gives the text back to check the book, and would check another. -/
def requireReadableName (book : Name) : Except String Unit := do
  unless (moduleText book).toName == book do
    let components := (toJson (book.components.map (·.toString (escape := false)))).compress
    throw s!"the book whose name has the components {components} prints as `{moduleText book}`, \
      which does not read back as that name: rename its file"

/-- The verdict on `book` in the output of the process that judged it. The whole record is read
before any of it is used. `loads` says whether that process loads a module. The name of each book
that a refusal gives for a theorem above its `arta_book` reads back from its row. -/
def BookRecord.verdictOn (book : Name) (loads : Name → Bool) (output : String) :
    Except String BookVerdict := do
  let record : BookRecord ← match Json.parse output >>= fromJson? with
    | .ok record => pure record
    | .error why => throw s!"its check's record cannot be read: {why}"
  let module := match record with
    | .notABook module | .judged module _ => module.name
  unless module == book do throw s!"its check judged `{moduleText module}`"
  let .judged _ verdict := record | throw "it is not a book in its own load"
  let declaring := verdict.refusals.filterMap (·.setupModule?)
  for module in verdict.provenance.map (·.module) ++ verdict.externalChunks ++ declaring do
    unless loads module.name do
      throw s!"its check reports on `{moduleText module.name}`, which it does not load"
  for module in declaring do requireReadableName module.name
  return verdict

/-- What the process `args` writes to its standard output, with its exit code, or `none` if it has
not closed that output and ended within `bound`. It is then killed.

Lean 4.36 has no wait with a bound: `IO.Process.output` and `Child.wait` wait for ever, and
`Child.tryWait` has to be polled. So this races the wait against `Std.Async`'s timer. The task that
lost may still be reading, from a process that the one killed here started, and Lean waits for
such a task when `main` returns: a caller that gives up ends with `IO.Process.exit`.

`Child.kill` sends SIGKILL, though its documentation says SIGTERM, and to that one process. So a
process that it started, which a book's code may do, can outlive it and hold its output open. The
output then ends only when that process does, or at `bound`, however soon the check itself was
done. That can turn a verdict into a failure, by the bound or by adding to the record so that it
cannot be read. It cannot turn a refusal into a pass, which takes a whole record and exit code 0.
Such a process holds this command's standard error too, and a caller that reads that to its end
waits for it. -/
def outputWithin (bound : Std.Time.Millisecond.Offset) (args : IO.Process.SpawnArgs) :
    IO (Option (UInt32 × String)) := do
  let child ← IO.Process.spawn { args with stdin := .null, stdout := .piped }
  let ended ← IO.asTask (prio := .dedicated) do
    let output ← child.stdout.readToEnd
    return some (← child.wait, output)
  let timer ← (Std.Async.Sleep.mk bound).block
  let result ← (Std.Async.Async.race (Std.Async.Async.ofAsyncTask ended)
    (do timer.wait; return none)).block
  if result.isSome then timer.stop
  else
    -- It may have ended since, and then there is nothing to stop.
    try child.kill catch _ => pure ()
  return result

/-- How long the check of one book may take. The slowest of the 99 shipped books,
`Corpus.Axler.Ch7F`, took 13 s on a machine running a dozen other Lean processes. -/
def bookBound : Std.Time.Second.Offset := 3600

/-- The verdict on `book` judged by itself, as `arta-lean check` judges it: in an environment
imported for it and `assumed` alone, so that no other module can change it,
whatever Lean or ArtaReader reads. This is the one place that promises so. `loads` says whether
that environment has a module.

Each book has a process of its own. Loading its environment in this one would not do: an
`initialize` block runs once in a process and may change state that no environment holds, and Lean
cannot safely free an environment loaded with its extensions (`Lean.withImportModules`), so each
book on Mathlib would keep some 4 GB more. The process has `bookBound` to end, and finds modules where this
one does.

The process keeps one book's state from another. It does not guard against the book's own code: a
module's initializer runs there as the checker does, and one that writes to the process's output
and ends it can forge a whole record. Arta Lean is for cooperative authors. -/
def judgeAlone (book : Name) (assumed : Array Name) (loads : Name → Bool) : IO BookVerdict := do
  let orFail {α : Type} : Except String α → IO α
    | .ok value => return value
    | .error why => throw <| IO.userError s!"`{moduleText book}` could not be judged: {why}"
  let args ← orFail (judgeArguments book assumed)
  let some (code, output) ← outputWithin bookBound.toMilliseconds
      { cmd := (← IO.appPath).toString, args, env := #[("LEAN_PATH", (← searchPathRef.get).toString)] }
    | orFail (.error s!"its check had not ended after {bookBound} s and was stopped")
  unless code == 0 do orFail (.error s!"its check exited {code}")
  orFail (BookRecord.verdictOn book loads output)

/-- Fails unless `module` is the name that the disk has for its source, which lies below one of `sources`, or,
where there is none, for the compiled file that Lean opens for it. Where the disk has `Leaf` and opens it for
`leaf` too, the books that the file loads are below `Leaf`, and a run on `leaf` would not judge them. A module
without a file is left for its import to report. -/
def requireStoredName (sources : SearchPath) (module : Name) : IO Unit := do
  unless module matches .str .. do throw <| IO.userError s!"`{moduleText module}` cannot be a file's name"
  let refuse (file : String) (stored? : Option Name) : IO Unit := throw <| IO.userError <| file ++ " has " ++
    match stored? with
    | some stored => s!"the name `{moduleText stored}` on the disk: write `{moduleText stored}`"
    | none => "another name on the disk"
  match ← sourceSpelling sources module with
  | .asWritten => return
  | .otherwise stored? => refuse s!"the source of `{moduleText module}`" stored?
  | .absent =>
    if let .otherwise stored? ← compiledSpelling module then
      refuse s!"the file that Lean opens for `{moduleText module}`" stored?

/-- What `arta-lean dev scope` finds before it judges anything. -/
structure ScopeTargets where
  /-- The provenance errors of the modules that the roots and the assumed modules load. -/
  provenance : Array ProvenanceRow
  /-- Each recorded book that is a root, or one below a root that the root loads, in the order of
  their names. The printed name of each, `moduleText`, reads back as that name. -/
  books : Array Name
  /-- The roots that select none of the books. -/
  bookless : List Name
  /-- Whether loading a book with the assumed modules, and nothing else, loads a module. -/
  loads : (book module : Name) → Bool

/-- Why nothing that a run of `dev scope` is asked about can be judged. -/
inductive ScopeStop where
  | cycle (found : ImportCycle)
  | misspelled (found : MisspelledImport)

/-- The module at fault, the code of the fault, and the message. -/
def ScopeStop.report : ScopeStop → IO (Name × String × String)
  | .cycle found => return (found.module, "ambiguousModule", ← found.message)
  | .misspelled found => return (found.importer?.getD found.module, "misspelledImport", found.message)

/-- What the modules `roots` load, with `assumed`. This judges nothing, and loads no extension, so
it runs none of the modules' initializers. A root selects a book by the components of its name, not
by its text: `Shelf` selects `Shelf.Good` and not `Shelfish`. And it selects among the modules that
it loads by itself, so that it selects the same books whatever other modules are given with it.
The error is the import cycle that loading them would meet (`importCycle?`), and nothing is then loaded, or a
misspelled import of a module that is built where one of them is. The modules' sources lie below `sources`. -/
def scopeTargets (roots : List Name) (assumed : Array Name) (checkerLib : System.FilePath)
    (sources : SearchPath) : IO (Except ScopeStop ScopeTargets) := do
  let named := roots.toArray ++ assumed
  for module in named do requireStoredName sources module
  if let some found ← importCycle? named then return .error (.cycle found)
  let env ← importModules (named.map ({ module := · })) {}
  let builtIn (module : Name) : IO (Option System.FilePath) := do
    (← searchPathRef.get).findRootWithExt "olean" module
  let own ← named.filterMapM builtIn
  let imports ← (env.header.moduleNames.zip env.header.moduleData).flatMapM fun (module, data) => do
    unless (← builtIn module).any own.contains do return #[]
    return data.imports.map fun imported => (some module, imported.module)
  if let some found ← misspelledImport? (fun _ => sources) imports then return .error (.misspelled found)
  let provenanceErrors ← Arta.Prerequisites.verifyChunkProvenance env (some checkerLib)
  let (libraries, _) := Arta.Prerequisites.verifiedImportedLibraries env
  let byName := Arta.Prerequisites.moduleIndices env
  let loadOf (modules : Array Name) : Array Nat :=
    Arta.Prerequisites.importClosure env byName (modules.filterMap byName.get?)
  let moduleNames := env.header.moduleNames
  let selected := roots.map fun root => (root, (loadOf #[root]).filterMap fun index =>
    let module := moduleNames[index]!
    if libraries.get? module == some .book && root.isPrefixOf module then some module else none)
  let books := (selected.flatMap (·.2.toList)).eraseDups.toArray.qsort
    fun a b => moduleText a < moduleText b
  for book in books do IO.ofExcept (requireReadableName book)
  let loads (book module : Name) : Bool :=
    (byName.get? module).any (loadOf (#[book] ++ assumed)).contains
  let bookless := (selected.filter (·.2.isEmpty)).map (·.1)
  return .ok { provenance := ← provenanceErrors.mapM ProvenanceRow.of, books, bookless, loads }

/-- `arta-lean dev scope`: the scope of the books at and below `roots`, whose sources, and those of what they
import, lie below `sources`. -/
def scopeCommand (roots : List Name) (json : Bool) (sources : SearchPath) (assumed : Array Name := #[])
    (trust : Arta.Prerequisites.TrustPolicy := {}) : IO UInt32 := do
  let checkerLib ← try authoritativeCheckerLib
    catch e => return ← finish "arta-lean dev scope" 3 e.toString
  let report (line : String) : IO Unit := if json then IO.println line else IO.eprintln line
  let targets ← match ← scopeTargets roots assumed checkerLib sources with
    | .ok targets => pure targets
    | .error stop =>
      let (module, reason, message) ← stop.report
      if json then
        IO.println (Json.mkObj [("module", toJson (moduleText module)), ("decl", Json.null),
          ("constant", Json.null), ("reason", toJson reason), ("message", toJson message)]).compress
      return ← finish "arta-lean dev scope" 1 message
  -- A check that found nothing to check has not passed.
  let noBook? := if targets.bookless.isEmpty then none else
    some s!"no book at or below {", ".intercalate (targets.bookless.map (s!"`{moduleText ·}`"))}"
  if let some noBook := noBook? then IO.eprintln s!"arta-lean dev scope: {noBook}"
  -- A provenance error is a fault of a module, not of the books that load it: one row for the run.
  let reportNew (reported rows : Array ProvenanceRow) : IO (Array ProvenanceRow) :=
    rows.foldlM (init := reported) fun reported row => do
      if reported.contains row then return reported
      report (row.line json)
      return reported.push row
  let mut provenance ← reportNew #[] targets.provenance
  let mut refused := 0
  let mut declarations := 0
  let start ← IO.monoMsNow
  for book in targets.books do
    let verdict ← judgeAlone book assumed (targets.loads book)
    provenance ← reportNew provenance verdict.provenance
    let chunks := verdict.externalChunks.map (·.name)
    let untrusted := untrustedChunks trust chunks
    let verdict := verdict.refuseChunks untrusted
      (if assumed.isEmpty then "imports" else "imports or assumes")
    for line in verdict.report book json do report line
    if untrusted.isEmpty then
      if let some disclosure := externalChunkDisclosure verdict.isTranscription chunks then
        -- Standard error in both forms: with `--json`, standard output carries refusals alone.
        for line in disclosure.lines scopeBoundary do IO.eprintln s!"{moduleText book}:{line}"
    let refusals := verdict.refusals.size
    refused := refused + refusals
    declarations := declarations + verdict.declarations
    (← IO.getStdout).flush
    IO.eprintln s!"arta-lean dev scope: {moduleText book}: {verdict.declarations} declarations, \
      {refusals} refusals ({((← IO.monoMsNow) - start) / 1000} s)"
  let failures := provenance.size + refused
  finish "arta-lean dev scope" (if failures == 0 && noBook?.isNone then 0 else 1) <|
    s!"{targets.books.size} books, {declarations} declarations, {failures} refusals" ++
      (noBook?.map ("; " ++ ·)).getD ""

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

/-! ## The catalogs that the documentation is made from

`arta-lean dev reasons [--json]` prints every reason a check can give, with its code and its meaning
(`Reason.entry`): with `--json`, one object whose `reasons` are in the catalog's order.
`arta-lean dev mode-m-summary` prints in Markdown what an indexed manuscript can use, in two sections:
`## Closers`, and `## Forms`, the sentences it reads and does not read. -/

def reasonsCommand (json : Bool) : IO UInt32 := do
  let entries := Reason.all.map Reason.entry
  if json then
    IO.println (json% { "schemaVersion": 1, "reasons": $(entries) }).compress
  else
    for entry in entries do IO.println s!"{entry.code}: {entry.meaning}"
  finish "arta-lean dev reasons" 0 "reasons listed"

/-- The indexed reader makes the summary from its own tables when it is built
(`ArtaCore/Input/ModeM.lean`). It imports this module, so the text is read from its build. -/
def modeMSummary : IO UInt32 := do
  let env ← importModules #[{ module := `ArtaCore.Input.ModeM }] {}
  let some (.lit (.strVal summary)) := (env.find? `ArtaCore.Input.modeMSummary).bind (·.value?)
    | throw <| IO.userError "the built indexed reader has no summary"
  IO.print summary
  finish "arta-lean dev mode-m-summary" 0 "summary listed"

end ArtaCli
