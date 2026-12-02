import ArtaCli

open Lean Elab

namespace ArtaCli.CommandLine

/-- Parsed flags retain their values, so dispatch does not depend on their positions. -/
inductive Flag where
  | help | notABook | proseStrict | measure | json | elaborated | parseOnly | core | index
  | junk (mode : Arta.Junk.Mode)
  | explain (name : String)
  | assume (modules : List Name)

def Flag.name : Flag → String
  | .help => "--help" | .notABook => "--not-a-book" | .measure => "--measure"
  | .json => "--json" | .elaborated => "--elaborated" | .parseOnly => "--parse-only"
  | .proseStrict => "--prose-strict"
  | .core => "--core" | .index => "--index" | .junk _ => "--junk"
  | .explain _ => "--explain" | .assume _ => "--assume"

/-- A command after its flags and operand counts have been checked. -/
inductive Command where
  | erase (file : String)
  | check (file : String) (junk : Arta.Junk.Mode) (notABook proseStrict : Bool)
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
  | .erase file | .check file .. | .extract file .. | .certify file .. | .tokens file
  | .core file .. | .justifications file .. => file
  | .vocabulary => "arta vocabulary" | .junk .. => "arta junk"
  | .citations .. => "arta citations"
  | .scope .. | .scopeCore | .scopeIndex .. => "arta scope"

def Command.needsPackageOptions : Command → Bool
  | .erase .. | .check .. | .extract .. | .certify .. | .tokens .. | .core ..
  | .justifications .. => true
  | _ => false

def Command.isScope : Command → Bool
  | .scope .. | .scopeCore | .scopeIndex .. => true
  | _ => false

/-- The same command descriptions drive global and per-command help. -/
def usages : List (String × String) :=
  [("erase", "erase FILE"),
   ("check", "check [--junk=report|fail] [--not-a-book] [--prose-strict] FILE"),
   ("extract", "extract [--measure] FILE"),
   ("certify", "certify [--json] [--explain THEOREM] FILE"),
   ("tokens", "tokens FILE"), ("core", "core [--elaborated] FILE"),
   ("justifications", "justifications [--parse-only] FILE"),
   ("junk", "junk [--junk=report|fail] ROOT [PREFIX]"),
   ("citations", "citations ROOT [PREFIX]"),
   ("scope", "scope [--json] [--assume M₁,M₂,…] MODULE… | arta scope --core | \
     arta scope --index MODULE…"),
   ("vocabulary", "vocabulary")]

def usage (command : Option String := none) : String :=
  let selected := usages.filter fun (name, _) => command.isNone || command == some name
  "usage: " ++ "\n       ".intercalate (selected.map fun (_, form) => "arta " ++ form) ++
    "\nFlags may appear before or after operands. Use -- before an operand beginning with '-'.\n\
    Use arta [COMMAND] --help for help."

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
  | "check" => ["--junk", "--not-a-book", "--prose-strict"]
  | "extract" => ["--measure"]
  | "certify" => ["--json", "--explain"]
  | "core" => ["--elaborated"]
  | "justifications" => ["--parse-only"]
  | "junk" => ["--junk"]
  | "scope" => ["--json", "--assume", "--core", "--index"]
  | _ => []

inductive Request where
  | help (command : Option String)
  | run (command : Command)

def parse (args : List String) : Except String Request := do
  let (operands, flags) ← collect args
  let has (name : String) := flags.any (·.name == name)
  let command? := operands.head?
  if let some command := command? then
    unless usages.any (·.1 == command) do throw s!"unknown command {command}"
  for flag in flags do
    unless flag.name == "--help" || (allowedFlags (command?.getD "")).contains flag.name do
      throw s!"{flag.name} is not an option of arta{command?.map (" " ++ ·) |>.getD ""}"
  if has "--core" && flags.any (fun f => f.name != "--core" && f.name != "--help") then
    throw "scope --core cannot be combined with other flags"
  if has "--index" && flags.any (fun f => f.name != "--index" && f.name != "--help") then
    throw "scope --index cannot be combined with other flags"
  if has "--help" then return .help command?
  let junk := (flags.findSome? fun f => match f with | .junk mode => some mode | _ => none).getD .fail
  let explain := flags.findSome? fun f => match f with | .explain name => some name | _ => none
  let assumed := (flags.findSome? fun f => match f with
    | .assume modules => some modules.toArray | _ => none).getD #[]
  let command : Command ← match operands with
    | ["erase", file] => pure (.erase file)
    | ["check", file] => pure (.check file junk (has "--not-a-book") (has "--prose-strict"))
    | ["extract", file] => pure (.extract file (has "--measure"))
    | ["certify", file] => pure (.certify file explain (has "--json"))
    | ["tokens", file] => pure (.tokens file)
    | ["core", file] => pure (.core file (has "--elaborated"))
    | ["justifications", file] => pure (.justifications file (has "--parse-only"))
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
    | command :: _ => throw s!"wrong number of operands for arta {command}"
  return .run command

unsafe def run (command : Command) : IO UInt32 := do
  -- Lake replaces Lean's search path when it reads the package configuration.
  let options ← if command.needsPackageOptions then packageOptions else pure {}
  initSearchPath (← findSysroot)
  enableInitializersExecution
  -- A migration suspends the build's scope check; only the reporting command may run under it.
  if (← IO.getEnv "ARTA_SCOPE_MIGRATION").isSome && !command.isScope then
    return ← finish command.target 2
      "ARTA_SCOPE_MIGRATION is set, which suspends the scope check: unset it"
  match command with
  | .erase file => erase file options
  | .check file junk notABook proseStrict =>
    check file (if proseStrict then Arta.Prose.arta.prose.strict.set options true else options)
      (junk := junk) (notABook := notABook)
  | .extract file measure => extractCommand file options (measure := measure)
  | .certify file explain json => certifyFileCommand file options explain (json := json)
  | .tokens file => tokensCommand file options
  | .core file elaborated =>
    if elaborated then coreSlotsCommand file options else coreTextCommand file options
  | .justifications file parseOnly => justificationsCommand file options (parseOnly := parseOnly)
  | .vocabulary => vocabulary
  | .junk root pfx mode => junkCommand root pfx mode
  | .citations root pfx => citationsCommand root pfx
  | .scope roots json assumed => scopeCommand roots json assumed
  | .scopeCore => scopeCoreCommand
  | .scopeIndex roots => scopeIndexCommand roots

end ArtaCli.CommandLine

open ArtaCli ArtaCli.CommandLine in
unsafe def main (args : List String) : IO UInt32 := do
  match parse args with
  | .error why =>
    IO.eprintln (usage none)
    finish "arta" 2 why
  | .ok (.help command) =>
    IO.println (usage command)
    finish (command.map ("arta " ++ ·) |>.getD "arta") 0 "help"
  | .ok (.run command) =>
    try run command
    catch e => finish command.target 1 e.toString
