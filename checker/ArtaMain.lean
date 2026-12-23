import ArtaCli

open Lean Elab

namespace ArtaCli.CommandLine

/-- Parsed flags retain their values, so dispatch does not depend on their positions. -/
inductive Flag where
  | help | notABook | proseStrict | measure | json | elaborated | parseOnly | core | index
  | junk (mode : Arta.Junk.Mode)
  | theoremName (name : String)
  | explain (name : String)
  | assume (modules : List Name)

def Flag.name : Flag → String
  | .help => "--help" | .notABook => "--not-a-book" | .measure => "--measure"
  | .json => "--json" | .elaborated => "--elaborated" | .parseOnly => "--parse-only"
  | .proseStrict => "--prose-strict"
  | .core => "--core" | .index => "--index" | .junk _ => "--junk"
  | .theoremName _ => "--theorem"
  | .explain _ => "--explain" | .assume _ => "--assume"

/-- A command after its flags and operand counts have been checked. -/
inductive Command where
  | erase (file : String)
  | check (file : String) (junk : Arta.Junk.Mode) (notABook proseStrict json : Bool)
  | manuscript (file target : String) (json : Bool)
  | newFile (file : String) (target : Option String)
  | theorems (book : Option String)
  | replay | doctor
  | extract (file : String) (measure : Bool)
  | certify (file : String) (explain : Option String) (json : Bool)
  | tokens (file : String)
  | core (file : String) (elaborated : Bool)
  | justifications (file : String) (parseOnly : Bool)
  | vocabulary
  | junk (root pfx : Name) (mode : Arta.Junk.Mode)
  | citations (root pfx : Name)
  | scope (roots : List Name) (json : Bool) (assumed : Array Name)
  | scopeCore
  | scopeIndex (roots : List Name)

def Command.target : Command → String
  | .newFile file .. | .manuscript file .. | .erase file | .check file .. | .extract file .. | .certify file .. | .tokens file
  | .core file .. | .justifications file .. => file
  | .theorems .. => "arta-lean theorems" | .replay => "arta-lean replay" | .doctor => "arta-lean doctor"
  | .vocabulary => "arta-lean vocabulary" | .junk .. => "arta-lean dev junk"
  | .citations .. => "arta-lean dev citations"
  | .scope .. | .scopeCore | .scopeIndex .. => "arta-lean dev scope"

def Command.isScope : Command → Bool
  | .scope .. | .scopeCore | .scopeIndex .. => true
  | _ => false

/-- The same command descriptions drive global and per-command help. -/
def devUsages : List (String × String) :=
  [("erase", "erase FILE"),
   ("extract", "extract [--measure] FILE"),
   ("certify", "certify [--json] [--explain THEOREM] FILE"),
   ("tokens", "tokens FILE"), ("core", "core [--elaborated] FILE"),
   ("justifications", "justifications [--parse-only] FILE"),
   ("junk", "junk [--junk=report|fail] ROOT [PREFIX]"),
   ("citations", "citations ROOT [PREFIX]"),
   ("scope", "scope [--json] [--assume M₁,M₂,…] MODULE… | arta-lean dev scope --core | \
     arta-lean dev scope --index MODULE…")]

def usages : List (String × String) :=
  -- `--theorem` refuses the author-file options (`parse`), so it has a usage line of its own.
  [("check", "check FILE [--not-a-book] [--json] [--junk=report|fail] [--prose-strict]"),
   ("check", "check FILE --theorem T [--json]"),
   ("new", "new FILE [--theorem T]"),
   ("theorems", "theorems [BOOK]"),
   ("vocabulary", "vocabulary"),
   ("explain", "explain FILE [--theorem T | --not-a-book]"),
   ("replay", "replay"), ("doctor", "doctor"), ("dev", "dev COMMAND [ARGS]")]

def warning : String :=
  "Arta Lean is for cooperative authors. Checking an author file runs its Lean code. " ++
  "Use only files you trust."

def usage (command : Option String := none) : String :=
  let dev := command == some "dev" || devUsages.any (fun u => some u.1 == command)
  let selected := (if dev then devUsages else usages).filter fun (name, _) =>
    command.isNone || command == some "dev" || command == some name
  let tool := if dev then "arta-lean dev " else "arta-lean "
  "usage: " ++ "\n       ".intercalate (selected.map fun (_, form) => tool ++ form) ++
    "\nUse -- before a path beginning with '-'. See checker/README.md.\n\n" ++ warning ++
    "\nAuthor files need the built package and imports, no Git checkout. Start with arta-lean new FILE.\n" ++
    "Use arta-lean check FILE for a book. --not-a-book allows a draft with scope unchecked.\n" ++
    "Indexed manuscripts use --theorem T with new or check. Supply only the heading and proof.\n" ++
    "These commands, theorems and replay require Git and a release checkout. " ++
    "--junk and --prose-strict apply only to author files.\n" ++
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
  | _ =>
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
      return (.assume (modules.map String.toName), rest)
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
  | "check" => ["--theorem", "--json", "--junk", "--not-a-book", "--prose-strict"]
  | "explain" => ["--theorem", "--not-a-book"]
  | "new" => ["--theorem"]
  | "extract" => ["--measure"]
  | "certify" => ["--json", "--explain"]
  | "core" => ["--elaborated"]
  | "justifications" => ["--parse-only"]
  | "junk" => ["--junk"]
  | "scope" => ["--json", "--assume", "--core", "--index"]
  | _ => []

inductive Request where
  | help (command : Option String)
  | run (command : Command) (explain : Bool)

def parse (args : List String) (cwd : System.FilePath) : Except String Request := do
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
  if has "--help" then return .help command?
  let junk := (flags.findSome? fun f => match f with | .junk mode => some mode | _ => none).getD .fail
  let explain := flags.findSome? fun f => match f with | .explain name => some name | _ => none
  let assumed := (flags.findSome? fun f => match f with
    | .assume modules => some modules.toArray | _ => none).getD #[]
  let target := flags.findSome? fun f => match f with | .theoremName name => some name | _ => none
  if target.isSome && (has "--not-a-book" || has "--junk" || has "--prose-strict") then
    throw "--theorem selects an indexed manuscript. Author-file options do not apply."
  let path := fun (file : String) => (cwd / file).toString
  let command : Command ← match operands with
    | ["erase", file] => pure (.erase (path file))
    | ["check", file] | ["explain", file] =>
      match target with
      | some name => pure (.manuscript (path file) name (has "--json"))
      | none => pure (.check (path file) junk (has "--not-a-book") (has "--prose-strict") (has "--json"))
    | ["new", file] => pure (.newFile (path file) target)
    | ["theorems"] => pure (.theorems none)
    | ["theorems", book] => pure (.theorems (some book))
    | ["doctor"] => pure .doctor
    | ["replay"] => pure .replay
    | ["extract", file] => pure (.extract (path file) (has "--measure"))
    | ["certify", file] => pure (.certify (path file) explain (has "--json"))
    | ["tokens", file] => pure (.tokens (path file))
    | ["core", file] => pure (.core (path file) (has "--elaborated"))
    | ["justifications", file] => pure (.justifications (path file) (has "--parse-only"))
    | ["vocabulary"] => pure .vocabulary
    | ["junk", root] => pure (.junk root.toName root.toName junk)
    | ["junk", root, pfx] => pure (.junk root.toName pfx.toName junk)
    | ["citations", root] => pure (.citations root.toName root.toName)
    | ["citations", root, pfx] => pure (.citations root.toName pfx.toName)
    | "scope" :: modules =>
      if has "--core" then
        if modules.isEmpty then pure .scopeCore else throw "scope --core takes no module operands"
      else if modules.isEmpty then throw "scope needs at least one module operand"
      else if has "--index" then pure (.scopeIndex (modules.map String.toName))
      else pure (.scope (modules.map String.toName) (has "--json") assumed)
    | [] => throw "a command is required"
    | command :: _ => throw s!"wrong number of operands for {tool} {command}"
  return .run command (command? == some "explain")

def installed (args : List String) : IO IO.Process.SpawnArgs := do
  let checker := (← IO.getEnv "ARTA_LEAN_CHECKER").map System.FilePath.mk |>.getD "."
  let script := (checker / "scripts/installed.py").toString
  return { cmd := "python3", args := #["-I", script] ++ args.toArray }

def releaseCommand (args : List String) : IO UInt32 := do
  (← IO.Process.spawn (← installed args)).wait

private structure ManuscriptResult where
  target : String
  stage : String
  error : String
  span : Option Span
  unsupported : Bool
  resourceLimit : Option Arta.ResourceLimit
  deriving FromJson

private def indexedStages := ["selection", "parse", "heading", "interface", "produce", "kernel",
  "independent core check", "surface check"]

private def failedCheck (mode : Mode) (target message : String) : CheckResult :=
  let names := match mode with
    | .author => ["frontend", "validation", "scope"]
    | .indexed => indexedStages
  ⟨mode, target, "no verdict", names.map (·, "unreached"), [],
    [⟨"check-unavailable", message, none⟩], .inconclusive, "Could not complete the check."⟩

private def manuscript (file name : String) : IO CheckResult := do
  let out ← IO.Process.output (← installed ["check", file, name])
  if out.exitCode != 0 then
    let stderr := out.stderr.trimAscii.toString
    return failedCheck .indexed name
      (if stderr.isEmpty then s!"The indexed manuscript driver exited {out.exitCode} without a diagnostic." else stderr)
  let response ← IO.ofExcept <| Json.parse out.stdout
  discard <| IO.ofExcept (response.getObjVal? "resourceLimit")
  let r : ManuscriptResult ← IO.ofExcept <| fromJson? response
  let complete := r.stage == "complete" && r.resourceLimit.isNone
  let startup := r.stage == "startup"
  unless complete == r.error.isEmpty &&
      (startup || r.stage == "complete" || indexedStages.contains r.stage) do
    throw <| IO.userError "inconsistent manuscript record"
  let names := if startup || r.stage == "interface" then indexedStages else indexedStages.erase "interface"
  let failed := names.idxOf r.stage
  let stages := if startup then
    names.map fun stage => (stage, if stage == "selection" then "passed" else "unreached")
  else
    names.zipIdx.map fun (stage, i) =>
      (stage, if i < failed then "passed" else if i == failed then "failed" else "unreached")
  let scope := if r.stage == "selection" then "no target selected" else "selected theorem only"
  if let some limit := r.resourceLimit then
    unless !complete && !r.unsupported do throw <| IO.userError "inconsistent manuscript resource limit"
    return exhaustedCheck .indexed r.target stages limit ⟨limit.code, r.error, r.span⟩
  if startup then
    return { failedCheck .indexed r.target r.error with stages }
  if complete then
    return ⟨.indexed, r.target, scope, stages, [], [], .accepted,
      "The heading, kernel, independent artifact and surface checks passed."⟩
  let code := if r.stage == "selection" then "unknown-theorem"
    else if r.unsupported then "indexed-grammar"
    else "manuscript-" ++ r.stage.replace " " "-"
  return ⟨.indexed, r.target, scope, stages, [], [⟨code, r.error, r.span⟩],
    if r.unsupported then .unsupported else .defective, s!"Failed during {r.stage}."⟩

private def runCheck (mode : Mode) (target : String) (json : Bool) (action : IO CheckResult) :
    IO UInt32 := do
  IO.eprintln warning
  (← IO.getStderr).flush
  let result ← try
    -- A cooperative author's diagnostics and #eval output cannot share the record stream.
    IO.withStdout (← IO.getStderr) action
  catch e =>
    if let .timeExpired .. := e then
      let result := failedCheck mode target e.toString
      pure (exhaustedCheck mode target result.stages .timeout ⟨"timeout", e.toString, none⟩)
    else pure (failedCheck mode target e.toString)
  result.emit json

/-- What `configuration` reads from Lake's configuration, with the reader made ready. Reading it
resets Lean's search path, which is restored after. -/
private unsafe def prepareReader {α : Type} (configuration : IO α) : IO α := do
  let found ← configuration
  initSearchPath (← findSysroot)
  enableInitializersExecution
  return found

unsafe def run (command : Command) : IO UInt32 := do
  if !command.isScope && (← IO.getEnv "ARTA_SCOPE_MIGRATION").isSome then
    let why := "Unset ARTA_SCOPE_MIGRATION before checking."
    match command with
    | .check file _ _ _ json => return ← (failedCheck .author file why).emit json
    | .manuscript _ name json => return ← (failedCheck .indexed name why).emit json
    | _ => return ← finish command.target 2 why
  let setupFor (file : String) : IO FileSetup := do
    IO.eprintln warning
    prepareReader (fileSetup file)
  match command with
  | .check file junk notABook proseStrict json =>
    runCheck .author file json do
      let setup ← prepareReader (fileSetup file)
      -- The flag decides, also over a lakefile that sets the option by its `weak.` name.
      let strict := Arta.Prose.arta.prose.strict
      let options := if proseStrict then strict.set (setup.options.erase (`weak ++ strict.name)) true
        else setup.options
      check file { setup with options }
        (junk := junk) (notABook := notABook)
  | .manuscript file name json => runCheck .indexed name json (manuscript file name)
  | .newFile file name => return ← releaseCommand (["new", file] ++ name.toList)
  | .theorems book => return ← releaseCommand ("theorems" :: book.toList)
  | .replay =>
    IO.eprintln warning
    return ← releaseCommand ["replay"]
  | .doctor => return ← releaseCommand ["doctor"]
  | .erase file => do erase file (← setupFor file)
  | .extract file measure => do extractCommand file (← setupFor file) (measure := measure)
  | .certify file explain json => do certifyFileCommand file (← setupFor file) explain (json := json)
  | .tokens file => do tokensCommand file (← setupFor file)
  | .core file elaborated => do
    let setup ← setupFor file
    if elaborated then coreSlotsCommand file setup else coreTextCommand file setup
  | .justifications file parseOnly => do justificationsCommand file (← setupFor file) (parseOnly := parseOnly)
  | .vocabulary => do prepareReader (pure ()); vocabulary
  | .junk root pfx mode => do prepareReader (pure ()); junkCommand root pfx mode
  | .citations root pfx => do prepareReader (pure ()); citationsCommand root pfx
  | .scope roots json assumed => do
    prepareReader (pure ())
    scopeCommand roots json assumed
  | .scopeCore => do prepareReader (pure ()); scopeCoreCommand
  | .scopeIndex roots => do prepareReader (pure ()); scopeIndexCommand roots

end ArtaCli.CommandLine

open ArtaCli ArtaCli.CommandLine in
unsafe def main (args : List String) : IO UInt32 := do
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
    catch e => finish command.target 1 e.toString
