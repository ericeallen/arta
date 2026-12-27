import ArtaCli
import ArtaCli.ConvertPeriods
import ArtaCli.RenderDocument

open Lean Elab

namespace ArtaCli.CommandLine

/-- Parsed flags retain their values, so dispatch does not depend on their positions. -/
inductive Flag where
  | help | notABook | proseStrict | measure | json | elaborated | parseOnly | core | index
  | alone | unchecked | classifyOnly | apply | worker
  | junk (mode : Arta.Junk.Mode)
  | theoremName (name : String)
  | explain (name : String)
  | output (path : String)
  /-- As written: a user writes names, and `judgeAlone` their encoding. -/
  | assume (modules : List String)
  | trustChunks (prefixes : List Name)

def Flag.name : Flag → String
  | .help => "--help" | .notABook => "--not-a-book" | .measure => "--measure"
  | .json => "--json" | .elaborated => "--elaborated" | .parseOnly => "--parse-only"
  | .proseStrict => "--prose-strict"
  | .core => "--core" | .index => "--index" | .alone => "--alone"
  | .unchecked => "--unchecked" | .classifyOnly => "--classify-only" | .junk _ => "--junk"
  | .apply => "--apply" | .worker => "--worker"
  | .theoremName _ => "--theorem" | .output _ => "--output"
  | .explain _ => "--explain" | .assume _ => "--assume"
  | .trustChunks _ => "--trust-chunks"

/-- The flags that say how an author file is judged, the same for each command that judges one. -/
structure AuthorFlags where
  junk : Arta.Junk.Mode
  notABook : Bool
  proseStrict : Bool
  trust : Arta.Prerequisites.TrustPolicy

/-- A command after its flags and operand counts have been checked. -/
inductive Command where
  | erase (file : String)
  | check (file : String) (flags : AuthorFlags) (json : Bool)
  | manuscript (file target : String) (json : Bool)
  | newFile (file : String) (target : Option String)
  | theorems (book : Option String)
  /-- Takes the periods of v0.4.1 out of the book `source`, or out of the heading of a manuscript for
  the theorem `target?`. Writes the new directory `output` only if `apply`. -/
  | convertPeriods (source output : String) (target? : Option String) (apply : Bool)
  /-- One step of a conversion, which its driver starts (`ConvertPeriods.serve`): an internal command,
  which the usage does not list. -/
  | convertStep (request reply : String)
  | replay | doctor
  | extract (file : String) (measure : Bool)
  | certify (file : String) (flags : AuthorFlags) (explain : Option String) (json : Bool)
  | tokens (file : String)
  | core (file : String) (elaborated : Bool)
  | justifications (file : String) (parseOnly : Bool)
  | vocabulary
  | reasons (json : Bool)
  | modeMSummary
  | junk (root pfx : Name) (mode : Arta.Junk.Mode)
  | citations (root pfx : Name)
  | scope (roots : List Name) (json : Bool) (assumed : Array Name)
      (trust : Arta.Prerequisites.TrustPolicy)
  /-- What `scope` runs for each book it finds (`judgeAlone`), and prints a record for it to read:
  an internal command, which the usage does not list. -/
  | scopeAlone (book : Name) (assumed : Array Name)
  | scopeCore
  | scopeIndex (roots : List Name)
  | renderDocument (file : String) (output? : Option String) (junk : Arta.Junk.Mode)
      (notABook proseStrict unchecked classifyOnly : Bool) (trust : Arta.Prerequisites.TrustPolicy)
  | chapters (file : String)
  | verifyDigests

def Command.target : Command → String
  | .newFile file .. | .manuscript file .. | .erase file | .check file .. | .extract file .. | .certify file .. | .tokens file
  | .core file .. | .justifications file .. | .renderDocument file .. | .chapters file => file
  | .convertPeriods source .. => source | .convertStep .. => "arta-lean convert-periods"
  | .theorems .. => "arta-lean theorems" | .replay => "arta-lean replay" | .doctor => "arta-lean doctor"
  | .vocabulary => "arta-lean vocabulary" | .reasons .. => "arta-lean dev reasons"
  | .modeMSummary => "arta-lean dev mode-m-summary" | .junk .. => "arta-lean dev junk"
  | .citations .. => "arta-lean dev citations"
  | .scope .. | .scopeAlone .. | .scopeCore | .scopeIndex .. => "arta-lean dev scope"
  | .verifyDigests => "arta-lean dev verify-digests"

def Command.isScope : Command → Bool
  | .scope .. | .scopeAlone .. | .scopeCore | .scopeIndex .. => true
  | _ => false

/-- The same command descriptions drive global and per-command help. -/
def devUsages : List (String × String) :=
  [("erase", "erase FILE"),
   ("extract", "extract [--measure] FILE"),
   ("certify", "certify [--json] [--explain THEOREM] FILE [--not-a-book] [--junk=report|fail] [--prose-strict] \
     [--trust-chunks PFX[,PFX…]]"),
   ("tokens", "tokens FILE"), ("core", "core [--elaborated] FILE"),
   ("justifications", "justifications [--parse-only] FILE"),
   ("junk", "junk [--junk=report|fail] ROOT [PREFIX]"),
   ("citations", "citations ROOT [PREFIX]"),
   ("scope", "scope [--json] [--assume M₁,M₂,…] [--trust-chunks PFX[,PFX…]] MODULE… | arta-lean dev scope --core | \
     arta-lean dev scope --index MODULE…"),
   ("reasons", "reasons [--json]"), ("mode-m-summary", "mode-m-summary"),
   ("render-document", "render-document FILE [--output PATH] [--not-a-book] [--prose-strict] \
     [--junk=report|fail] [--trust-chunks PFX[,PFX…]] [--unchecked] [--classify-only]"),
   ("chapters", "chapters FILE"),
   ("verify-digests", "verify-digests")]

def usages : List (String × String) :=
  -- `--theorem` refuses the author-file options (`parse`), so it has a usage line of its own.
  -- `scripts/test_tracks.py` reads the `check` and `new` lines from this source: no `\` breaks in them.
  [("check", "check FILE [--not-a-book] [--json] [--junk=report|fail] [--prose-strict] [--trust-chunks PFX[,PFX…]]"),
   ("check", "check FILE --theorem T [--json]"),
   ("new", "new FILE [--theorem T]"),
   ("theorems", "theorems [BOOK]"),
   ("vocabulary", "vocabulary"),
   ("explain", "explain FILE [--not-a-book] [--trust-chunks PFX[,PFX…]]"),
   ("explain", "explain FILE --theorem T"),
   ("convert-periods", "convert-periods [--apply] [--theorem T] SRC OUT"),
   -- The launcher hands `render` to `scripts/render_command.py`, whose options `scripts/test_command.py` compares
   -- with this line.
   ("render", "render FILE [-o OUT] [--only RESULT] [--draft] [--pdf] [--trust-chunks PFX[,PFX…]]"),
   ("replay", "replay"), ("doctor", "doctor"), ("dev", "dev COMMAND [ARGS]")]

def warning : String :=
  "Arta Lean is for cooperative authors. Checking an author file runs its Lean code. " ++
  "Use only files you trust."

def usage (command : Option String := none) : String :=
  let dev := command == some "dev" || devUsages.any (fun u => some u.1 == command)
  let selected := (if dev then devUsages else usages).filter fun (name, _) =>
    command.isNone || command == some "dev" || command == some name
  let tool := if dev then "arta-lean dev " else "arta-lean "
  let assume := if selected.any (·.1 == "scope") then
      "\nscope --assume splits its list at every comma: it cannot take a name that holds a comma."
    else ""
  let convert := if command == some "convert-periods" then
      "\nIt takes out the periods that ended the sentences of a statement in Arta v0.4.1. SRC is a book's \
        file or\nthe directory of all its files, or with --theorem T a manuscript, of which the heading \
        is converted.\nSRC stays as it is. The converted files go to the new directory OUT, and only \
        with --apply.\nWithout --apply too the book's Lean code runs. The command is no check: use \
        arta-lean check after it."
    else ""
  "usage: " ++ "\n       ".intercalate (selected.map fun (_, form) => tool ++ form) ++
    "\nUse -- before a path beginning with '-'. See checker/README.md." ++ assume ++ convert ++
    "\n\n" ++ warning ++
    "\nAuthor files need the built package and imports, no Git checkout. Start with arta-lean new FILE.\n" ++
    "Use arta-lean check FILE for a book. --not-a-book allows a draft with scope unchecked.\n" ++
    "Use arta-lean render FILE for a web page of a chapter that check accepts, or for the pages of a book, " ++
    "whose FILE only imports its chapters. --draft leaves the check out, and the pages say so. " ++
    "Of one chapter, --only shows one result (repeat it for more), and --pdf makes a PDF with LuaLaTeX.\n" ++
    "Indexed manuscripts use --theorem T with new or check. Supply only the heading and proof.\n" ++
    "These commands, theorems and replay require Git and a release checkout. " ++
    "--junk, --prose-strict and --trust-chunks apply only to author files.\n" ++
    "A book that imports external chunks is refused unless --trust-chunks names a prefix of each. " ++
    "Pass it only for chunks you have inspected, with their imports: their internals are not checked.\n" ++
    "The Arta engine reads a fixed grammar without running author code. " ++
    "For its supported statements use arta check PAGE --theorem T --export FILE."

/-- Read a value either as `--flag=value` or as the next argument. A following flag is not a
value; the resulting error names the missing value instead of misdiagnosing the next flag. -/
def flagValue (name arg : String) (rest : List String) : Except String (String × List String) := do
  if let some value := arg.dropPrefix? (name ++ "=") then
    if value.isEmpty then throw s!"{name} needs a value"
    return (value.toString, rest)
  match rest with
  | value :: tail =>
    if value.isEmpty || value.startsWith "-" then throw s!"{name} needs a value"
    return (value, tail)
  | [] => throw s!"{name} needs a value"

/-- The module that `text` names, where a command takes one. No module has any other name: Lean
panics on the import of a name with a number for a component, and drops an empty component from the
path of the file, so that it opens another module's. -/
def moduleNamed (text : String) : Except String Name := do
  let name := text.toName
  if name.isAnonymous then throw s!"`{text}` cannot be read as a module's name"
  -- Each component with its text, since `3` and `03` are one number and the names of two files.
  for component in name.components, written in Syntax.splitNameLit text.toRawSubstring do
    match component with
    | .num .. => throw s!"`{text}` has the number {written} for a component, and no module's name \
        has: write `«{written}»` for a file or a directory called {written}"
    | .str _ "" => throw s!"`{text}` has an empty component, and no module's name has"
    | _ => pure ()
  return name

/-- The module prefixes `--trust-chunks` names. Consent covers project-owned chunks alone, so a
prefix no external chunk can have is an error, not a consent without effect. -/
def trustedPrefixes (value : String) : Except String (List Name) :=
  (value.splitOn ",").mapM fun part => do
    let module ← (moduleNamed part).mapError
      (s!"--trust-chunks needs comma-separated module prefixes: {·}")
    if Arta.Prerequisites.reservedExternalRoots.contains module.getRoot then
      throw s!"--trust-chunks cannot trust `{module}`: `{module.getRoot}` is a reserved root, \
        which holds no external chunk"
    return module

def parseFlag (arg : String) (rest : List String) : Except String (Flag × List String) := do
  match arg with
  | "--help" | "-h" => return (.help, rest)
  | "--not-a-book" => return (.notABook, rest)
  | "--prose-strict" => return (.proseStrict, rest)
  | "--measure" => return (.measure, rest)
  | "--json" => return (.json, rest)
  | "--elaborated" => return (.elaborated, rest)
  | "--parse-only" => return (.parseOnly, rest)
  | "--core" => return (.core, rest)
  | "--index" => return (.index, rest)
  | "--alone" => return (.alone, rest)
  | "--apply" => return (.apply, rest)
  | "--worker" => return (.worker, rest)
  | "--unchecked" => return (.unchecked, rest)
  | "--classify-only" => return (.classifyOnly, rest)
  | _ =>
    if arg == "--output" || arg.startsWith "--output=" then
      let (value, rest) ← flagValue "--output" arg rest
      return (.output value, rest)
    if arg == "--theorem" || arg.startsWith "--theorem=" then
      let (value, rest) ← flagValue "--theorem" arg rest
      return (.theoremName value, rest)
    if arg == "--junk" || arg.startsWith "--junk=" then
      let (value, rest) ← flagValue "--junk" arg rest
      let some mode := Arta.Junk.Mode.ofString? value
        | throw "--junk takes `fail` or `report`"
      return (.junk mode, rest)
    if arg == "--explain" || arg.startsWith "--explain=" then
      let (value, rest) ← flagValue "--explain" arg rest
      return (.explain value, rest)
    if arg == "--assume" || arg.startsWith "--assume=" then
      let (value, rest) ← flagValue "--assume" arg rest
      let modules := value.splitOn ","
      if modules.any String.isEmpty then throw "--assume needs comma-separated module names"
      return (.assume modules, rest)
    if arg == "--trust-chunks" || arg.startsWith "--trust-chunks=" then
      let (value, rest) ← flagValue "--trust-chunks" arg rest
      return (.trustChunks (← trustedPrefixes value), rest)
    throw s!"unknown flag {arg}"

/-- Consume each argument once, preserving positional order and rejecting repeated flags. -/
partial def collect (args : List String) (operands : List String := [])
    (flags : List Flag := []) : Except String (List String × List Flag) := do
  match args with
  | [] => return (operands.reverse, flags.reverse)
  | "--" :: rest => return (operands.reverse ++ rest, flags.reverse)
  | arg :: rest =>
    if arg.startsWith "-" && arg != "-" then
      let (flag, rest) ← parseFlag arg rest
      if flags.any (·.name == flag.name) then throw s!"duplicate flag {flag.name}"
      collect rest operands (flag :: flags)
    else collect rest (arg :: operands) flags

def allowedFlags : String → List String
  | "check" => ["--theorem", "--json", "--junk", "--not-a-book", "--prose-strict", "--trust-chunks"]
  | "explain" => ["--theorem", "--not-a-book", "--trust-chunks"]
  | "new" => ["--theorem"]
  | "convert-periods" => ["--apply", "--theorem", "--worker"]
  | "extract" => ["--measure"]
  | "certify" => ["--json", "--explain", "--junk", "--not-a-book", "--prose-strict", "--trust-chunks"]
  | "core" => ["--elaborated"]
  | "justifications" => ["--parse-only"]
  | "junk" => ["--junk"]
  | "scope" => ["--json", "--assume", "--trust-chunks", "--core", "--index", "--alone"]
  | "reasons" => ["--json"]
  | "render-document" =>
    ["--output", "--not-a-book", "--prose-strict", "--junk", "--trust-chunks", "--unchecked", "--classify-only"]
  | _ => []

inductive Request where
  | help (command : Option String)
  | run (command : Command) (explain : Bool)

def parse (args : List String) (cwd : System.FilePath) : Except String Request := do
  if args.head? == some "render" && !args.any (["--help", "-h"].contains ·) then
    throw "render needs its launcher: start it as checker/arta-lean render FILE"
  let (operands, flags) ← collect args
  let has (name : String) := flags.any (·.name == name)
  let dev := operands.head? == some "dev"
  let operands := if dev && !operands.tail.isEmpty then operands.tail else operands
  let command? := operands.head?
  let tool := if dev && command? != some "dev" then "arta-lean dev" else "arta-lean"
  if let some command := command? then
    let commands := if dev && command != "dev" then devUsages else usages
    unless commands.any (·.1 == command) do throw s!"unknown {tool} command {command}"
  for flag in flags do
    unless flag.name == "--help" || (allowedFlags (command?.getD "")).contains flag.name do
      throw s!"{flag.name} is not an option of {tool}{command?.map (" " ++ ·) |>.getD ""}"
  if has "--core" && flags.any (fun f => f.name != "--core" && f.name != "--help") then
    throw "scope --core cannot be combined with other flags"
  if has "--index" && flags.any (fun f => f.name != "--index" && f.name != "--help") then
    throw "scope --index cannot be combined with other flags"
  for other in ["--json", "--trust-chunks"] do
    if has "--alone" && has other then throw s!"scope --alone cannot be combined with {other}"
  if has "--worker" && flags.any (fun f => f.name != "--worker") then
    throw "convert-periods --worker cannot be combined with other flags"
  if has "--help" then return .help command?
  let junk := (flags.findSome? fun f => match f with | .junk mode => some mode | _ => none).getD .fail
  let explain := flags.findSome? fun f => match f with | .explain name => some name | _ => none
  let assumed := (flags.findSome? fun f => match f with
    | .assume modules => some modules.toArray | _ => none).getD #[]
  let target := flags.findSome? fun f => match f with | .theoremName name => some name | _ => none
  let output? := flags.findSome? fun f => match f with | .output p => some p | _ => none
  let trust : Arta.Prerequisites.TrustPolicy := ⟨(flags.findSome? fun f => match f with
    | .trustChunks prefixes => some prefixes.toArray | _ => none).getD #[]⟩
  if target.isSome && ["--not-a-book", "--junk", "--prose-strict", "--trust-chunks"].any has then
    throw "--theorem selects an indexed manuscript. Author-file options do not apply."
  let path := fun (file : String) => (cwd / file).toString
  let author : AuthorFlags :=
    { junk, notABook := has "--not-a-book", proseStrict := has "--prose-strict", trust }
  let command : Command ← match operands with
    | ["erase", file] => pure (.erase (path file))
    | ["check", file] | ["explain", file] =>
      match target with
      | some name => pure (.manuscript (path file) name (has "--json"))
      | none => pure (.check (path file) author (has "--json"))
    | ["new", file] => pure (.newFile (path file) target)
    | ["theorems"] => pure (.theorems none)
    | ["theorems", book] => pure (.theorems (some book))
    | ["convert-periods", source, output] =>
      if has "--worker" then pure (.convertStep (path source) (path output))
      else pure (.convertPeriods (path source) (path output) target (has "--apply"))
    | ["doctor"] => pure .doctor
    | ["replay"] => pure .replay
    | ["extract", file] => pure (.extract (path file) (has "--measure"))
    | ["certify", file] => pure (.certify (path file) author explain (has "--json"))
    | ["tokens", file] => pure (.tokens (path file))
    | ["core", file] => pure (.core (path file) (has "--elaborated"))
    | ["justifications", file] => pure (.justifications (path file) (has "--parse-only"))
    | ["vocabulary"] => pure .vocabulary
    | ["reasons"] => pure (.reasons (has "--json"))
    | ["mode-m-summary"] => pure .modeMSummary
    | ["junk", root] => let root ← moduleNamed root; pure (.junk root root junk)
    | ["junk", root, pfx] => pure (.junk (← moduleNamed root) (← moduleNamed pfx) junk)
    | ["citations", root] => let root ← moduleNamed root; pure (.citations root root)
    | ["citations", root, pfx] => pure (.citations (← moduleNamed root) (← moduleNamed pfx))
    | "scope" :: modules =>
      if has "--core" then
        if modules.isEmpty then pure .scopeCore else throw "scope --core takes no module operands"
      else if modules.isEmpty then throw "scope needs at least one module operand"
      else if has "--index" then pure (.scopeIndex (← modules.mapM moduleNamed))
      else if has "--alone" then
        let [book] := modules | throw "scope --alone takes one book"
        let decode (text : String) : Except String Name := return (← SentModule.decode text).name
        pure (.scopeAlone (← decode book) (← assumed.mapM decode))
      else
        let assumed ← assumed.mapM fun text => (moduleNamed text).mapError
          (s!"in the list of --assume, which is split at every comma, {·}")
        pure (.scope (← modules.mapM moduleNamed) (has "--json") assumed trust)
    | ["render-document", file] =>
      pure (.renderDocument (path file) (output?.map path) junk (has "--not-a-book")
        (has "--prose-strict") (has "--unchecked") (has "--classify-only") trust)
    | ["chapters", file] => pure (.chapters (path file))
    | ["verify-digests"] => pure .verifyDigests
    | [] => throw "a command is required"
    | command :: _ => throw s!"wrong number of operands for {tool} {command}"
  return .run command (command? == some "explain")

/-- A Python program of `scripts/`, by default the one for release operations. It gets our process id, so that it ends
with us: a signal ends this process alone. -/
def installed (args : List String) (script : String := "installed.py") : IO IO.Process.SpawnArgs := do
  let checker ← match ← IO.getEnv "ARTA_LEAN_CHECKER" with
    | some directory => pure (System.FilePath.mk directory)
    | none => installation
  let script := (checker / "scripts" / script).toString
  return { cmd := "python3", args := #["-I", script] ++ args.toArray
           env := #[("ARTA_LEAN_CHECKER_PID", some (toString (← IO.Process.getPID)))] }

def releaseCommand (args : List String) : IO UInt32 := do
  (← IO.Process.spawn (← installed args)).wait

/-- Runs the driver of `convert-periods` and returns the command's exit code: 0 if the source is
converted, 1 if it cannot be, 2 for a theorem that the index does not list, and 3 if the conversion
could not be carried out, also when the driver cannot start or fails itself. -/
def convertPeriods (source output : String) (target? : Option String) (apply : Bool) : IO UInt32 := do
  let options := (if apply then ["--apply"] else []) ++
    (target?.map (s!"--theorem={·}")).toList
  let code ← try
      (← IO.Process.spawn (← installed (options ++ ["--", source, output])
        (script := "period_conversion.py"))).wait
    catch error =>
      IO.eprintln s!"convert-periods cannot start its driver: {error}"
      return 3
  -- Python itself ends with 1 or 2 when it fails, so the driver says the same with other codes.
  return match code with
    | 0 => 0
    | 10 => 1
    | 12 => 2
    | _ => 3

private structure ManuscriptResult where
  target : String
  stage : String
  error : String
  span : Option Span
  unsupported : Bool
  unanswered : Option Arta.Unanswered
  deriving FromJson

/-- How far the driver came with a manuscript, read once from the stage in its record. -/
private inductive Progress where
  | startup | complete
  | failed (stage : ManuscriptStage)
  deriving BEq

private def Progress.ofRecord? : String → Option Progress
  | "startup" => some .startup
  | "complete" => some .complete
  | name => (ManuscriptStage.all.find? (·.name == name)).map .failed

private def manuscript (file name : String) : IO CheckResult := do
  let out ← IO.Process.output (← installed ["check", file, name])
  if out.exitCode != 0 then
    let stderr := out.stderr.trimAscii.toString
    return failedCheck .indexed name
      (if stderr.isEmpty then s!"The indexed manuscript driver exited {out.exitCode} without a diagnostic." else stderr)
  let response ← IO.ofExcept <| Json.parse out.stdout
  discard <| IO.ofExcept (response.getObjVal? "unanswered")
  let r : ManuscriptResult ← IO.ofExcept <| fromJson? response
  let some progress := Progress.ofRecord? r.stage
    | throw <| IO.userError "inconsistent manuscript record"
  unless (progress == .complete && r.unanswered.isNone) == r.error.isEmpty do
    throw <| IO.userError "inconsistent manuscript record"
  -- The interface stage is named only when it failed, or when the check could not start.
  let named : List ManuscriptStage := match progress with
    | .startup | .failed .interface => ManuscriptStage.all
    | .complete | .failed _ => ManuscriptStage.all.filter (· != .interface)
  let reached := match progress with
    | .startup => 1
    | .complete => named.length
    | .failed stage => named.idxOf stage
  let stages := named.zipIdx.map fun (stage, i) =>
    (stage.name, if i < reached then "passed"
      else if progress == .failed stage then "failed" else "unreached")
  if let some why := r.unanswered then
    if r.unsupported then throw <| IO.userError "inconsistent manuscript record"
    return unansweredCheck .indexed r.target stages why r.error r.span
  match progress with
  | .startup => return { failedCheck .indexed r.target r.error with stages }
  | .complete =>
    return {
      mode := .indexed, target := r.target, scope := "selected theorem only", stages
      -- The manuscript's grammar has no form that switches a check off.
      qualifications := [], optOuts := some [], standings := none
      reasons := [], outcome := .accepted
      summary := "The heading, kernel, independent artifact and surface checks passed." }
  | .failed stage =>
    let selected := stage != .selection
    return {
      mode := .indexed, target := r.target
      scope := if selected then "selected theorem only" else "no target selected"
      stages, qualifications := [], optOuts := if selected then some [] else none, standings := none
      reasons := [⟨if selected && r.unsupported then .indexedGrammar else stage.reason, r.error, r.span⟩]
      outcome := if r.unsupported then .unsupported else .defective
      summary := s!"Failed during {stage.name}." }

@[extern "arta_take_stdout"] private opaque takeStdout : BaseIO UInt32

@[extern "arta_owe_report"] private opaque oweReport (descriptor code : UInt32) (instead : ByteArray) : BaseIO Unit

@[extern "arta_write_report"] private opaque writeReport (descriptor : UInt32) (bytes : @& ByteArray) : BaseIO Bool

@[extern "arta_settle_report"] private opaque settleReport : BaseIO Unit

@[extern "arta_abort_at_panics"] private opaque abortAtPanics : BaseIO Unit

/-- Why a command has no result whose process ended before it did. -/
private def endedEarly : String :=
  "The process ended before its work was done. Either Lean stopped with an error of its own, which standard \
    error shows, or the file's own code ended the process."

/-- Run `action`, which writes its report to the stream it is given. The process's standard output
is first made a copy of standard error, so that what the checked file's code prints cannot join the
report, whichever thread or process prints it: `IO.withStdout` redirects one thread.

If the process ends before `action` has, its exit status says that there is no verdict, and `instead?` stands
where the report would have. A command whose report has no such form says `endedEarly` on standard error. -/
private def withReport (instead? : Option String) (action : IO.FS.Stream → IO UInt32) : IO UInt32 := do
  let stdout ← IO.getStdout
  stdout.flush
  let descriptor ← takeStdout
  if descriptor == 0 then
    throw <| IO.userError "the report cannot have standard output to itself"
  let (place, instead) := match instead? with
    | some report => (descriptor, report)
    | none => (2, endedEarly ++ "\n")
  oweReport place Outcome.inconclusive.exitCode instead.toUTF8
  let write (bytes : ByteArray) : IO Unit := do
    unless ← writeReport descriptor bytes do throw <| IO.userError "the report cannot be written"
  try
    IO.withStdout (← IO.getStderr) <|
      action { stdout with flush := pure (), write, putStr := (write ·.toUTF8) }
  finally settleReport

/-- What `action` finds of `target`, or that it did not come to its end. -/
private def completed (mode : Mode) (target : String) (action : IO CheckResult) : IO CheckResult := do
  IO.eprintln warning
  (← IO.getStderr).flush
  return (← catchCheckError mode target (return (← action, (none : Option Unit)))).1

private def runCheck (mode : Mode) (target : String) (json : Bool) (action : IO CheckResult) :
    IO UInt32 := withReport ((failedCheck mode target endedEarly).text json) fun report => do
  let result ← completed mode target action
  IO.withStdout report <| result.emit json

/-- Makes the modules that a command names those of the project that it is called in, or of the checker where
there is none, and gives the directories below which their sources lie. If the environment gives Lean's search
paths, as `lake env` and `lake exe` do, that is where both are sought, the project's own modules first. -/
private def enterCallersProject : IO SearchPath := do
  let caller ← match ← IO.getEnv "ARTA_LEAN_CALLER" with
    | some directory => pure (System.FilePath.mk directory)
    | none => IO.currentDir
  let above? ← projectAbove? (← IO.FS.realPath caller)
  if (← IO.getEnv "LEAN_PATH").isSome then
    initSearchPath (← findSysroot)
    if let some directory := above? then
      let own := directory / ".lake" / "build" / "lib" / "lean"
      if ← own.isDir then searchPathRef.set (← ownFirst own (← searchPathRef.get))
    return ((← IO.getEnv "LEAN_SRC_PATH").map System.SearchPath.parse).getD []
  else
    let project ← Project.load (above?.getD (← installation))
    if let some why := project.unfetched? then throw <| IO.userError why
    project.enter
    return project.workspace.leanSrcPath

/-- Makes the modules that a command reads the checker's own. -/
private def enterChecker : IO Unit := do
  (← Project.load (← installation)).enter

/-- What `project` gives, which sets where Lean finds modules, with the reader made ready. -/
private unsafe def prepareReader {α : Type} (project : IO α) : IO α := do
  let found ← project
  enableInitializersExecution
  return found

/-- Judge the author file `file` as its reader's `flags` say. -/
private unsafe def judge (file : String) (flags : AuthorFlags) (certifying : Certifying := {}) :
    IO CheckResult := do
  let setup ← prepareReader (fileSetup file)
  ArtaCli.check file (if flags.proseStrict then setup.withStrictProse else setup) (junk := flags.junk)
    (notABook := flags.notABook) (trust := flags.trust) (certifying := certifying)

unsafe def run (command : Command) : IO UInt32 := do
  if !command.isScope && (← IO.getEnv "ARTA_SCOPE_MIGRATION").isSome then
    let why := "Unset ARTA_SCOPE_MIGRATION before checking."
    match command with
    | .check file _ json => return ← (failedCheck .author file why).emit json
    | .manuscript _ name json => return ← (failedCheck .indexed name why).emit json
    | .renderDocument file _ _ _ _ false false _ =>
      let refused := failedCheck .author file why
      IO.print (ArtaCli.RenderDocument.checkedRefusal refused)
      return refused.outcome.exitCode
    | _ => return ← finish command.target 2 why
  let setupFor (file : String) : IO FileSetup := do
    IO.eprintln warning
    prepareReader (fileSetup file)
  match command with
  | .check file flags json => runCheck .author file json (judge file flags)
  | .manuscript file name json => runCheck .indexed name json (manuscript file name)
  | .newFile file name => return ← releaseCommand (["new", file] ++ name.toList)
  | .theorems book => return ← releaseCommand ("theorems" :: book.toList)
  | .convertPeriods source output target? apply =>
    IO.eprintln warning
    return ← convertPeriods source output target? apply
  | .convertStep request reply => do
    let checker ← prepareReader do enterProjectOf ((← installation) / "ArtaReader.lean")
    ConvertPeriods.serve (ConvertPeriods.answer checker) request reply
    return 0
  | .replay =>
    IO.eprintln warning
    return ← releaseCommand ["replay"]
  | .doctor => return ← releaseCommand ["doctor"]
  | .erase file => do erase file (← setupFor file)
  | .extract file measure => do extractCommand file (← setupFor file) (measure := measure)
  | .certify file flags explain json =>
    withReport none fun report => certifyFileCommand report file json explain fun certifying =>
      completed .author file (judge file flags certifying)
  | .tokens file => do tokensCommand file (← setupFor file)
  | .core file elaborated => do
    let setup ← setupFor file
    if elaborated then coreSlotsCommand file setup else coreTextCommand file setup
  | .justifications file parseOnly => do justificationsCommand file (← setupFor file) (parseOnly := parseOnly)
  | .vocabulary => do prepareReader enterChecker; vocabulary
  | .reasons json => reasonsCommand json
  | .modeMSummary => do prepareReader enterChecker; modeMSummary
  | .junk root pfx mode => do discard <| prepareReader enterCallersProject; junkCommand root pfx mode
  | .citations root pfx => do
    -- Importing the book's modules runs the code they register for that.
    IO.eprintln warning
    discard <| prepareReader enterCallersProject
    citationsCommand root pfx
  | .scope roots json assumed trust => do
    scopeCommand roots json (← prepareReader enterCallersProject) assumed trust
  | .scopeAlone book assumed => do discard <| prepareReader enterCallersProject; judgeBookCommand book assumed
  | .scopeCore => do prepareReader enterChecker; scopeCoreCommand
  | .scopeIndex roots => do discard <| prepareReader enterCallersProject; scopeIndexCommand roots
  | .chapters file => withReport none fun report =>
    ArtaCli.RenderDocument.chaptersCommand report file <| prepareReader do
      let project ← enterProjectOf file
      if let some why := project.unfetched? then throw <| IO.userError why
      return project.workspace.root
  | .verifyDigests => ArtaCli.RenderDocument.verifyDigestsCommand
  | .renderDocument file output? junk notABook proseStrict unchecked classifyOnly trust =>
    let loadSetup : IO FileSetup := do
      let setup ← setupFor file
      return if proseStrict then setup.withStrictProse else setup
    let instead? := if unchecked || classifyOnly then none else
      some (ArtaCli.RenderDocument.checkedRefusal (failedCheck .author file endedEarly))
    withReport instead? fun report =>
      ArtaCli.RenderDocument.renderDocumentCommand report file output? loadSetup junk notABook
        unchecked classifyOnly trust

end ArtaCli.CommandLine

open ArtaCli ArtaCli.CommandLine in
unsafe def main (args : List String) : IO UInt32 := do
  abortAtPanics
  let cwd := (← IO.getEnv "ARTA_LEAN_CALLER").map System.FilePath.mk
  match parse args (cwd.getD (← IO.currentDir)) with
  | .error why =>
    IO.eprintln (usage none)
    finish "arta-lean" 2 why
  | .ok (.help command) =>
    IO.println (usage command)
    return 0
  | .ok (.run command explain) =>
    if explain then
      match command with
      | .manuscript .. =>
        IO.println "The heading must match the selected theorem. The proof can use only its reviewed \
          interface. Use terms, tuples or declared closers in place of tactic blocks."
      | _ =>
        IO.println "An author file declares arta_book in a namespace. Each justification starts \
          on its own indented line. The imports determine which facts the book may cite."
      IO.println "See checker/README.md for examples and the proof rules."
    try run command
    catch e =>
      let code ← finish command.target 1 e.toString
      -- Returning would wait for a task that still reads from a process given up on (`outputWithin`).
      IO.Process.exit code.toUInt8
