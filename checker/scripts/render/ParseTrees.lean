import ArtaCli

/-!
# A ArtaReader file's parse trees, for the renderer

`lake env lean --run scripts/render/ParseTrees.lean FILE.lean [MODULE]` elaborates `FILE` as
`arta check` does, its imports already built, and writes to standard output every command's
parse tree as JSON, one command a line, each node with the byte range of the source it spans.
With `--scopes` in place of `MODULE`, it writes instead each proof sentence's computed level, one
sentence a line, in the order of the source (`Arta.Scopes.Level.toJson`): how many scopes the
scope-indentation rule indents hold it, and for a sentence that opens a scope, whether the rule
indents that scope and where the sentence after it begins.
They show where the rule puts each sentence; the page does not read them, since its indentation is
the source's.
The renderer reads its formulas from these trees, so that a formula
is typeset as Lean parsed it, its precedences Lean's. Elaborating, not only parsing, is what makes
the trees right: a file's own `notation` and `open … in` change how what follows parses.

Its last line, `{"declared": […]}`, reports the notation the file's scope declares, read from each
declaration's parser description: `{"infix": symbol, "prec": p, "rhs": r}` for `syntax:p term symbol
term:r`, and `{"nullary": symbol}`. So the renderer reads a book's operators as Lean does, with no
table of them. It names what the file's formulas use, then all that a module of a book or of ArtaReader
declares, used here or not, since a comment may write it. Mathlib's and Lean's are named only if used.

The script is not part of the build and changes nothing; the file is only read.

A node is `{"k": kind, "r": [start, stop], "a": [children]}`, an atom `{"t": text, "r": …}`, an
identifier `{"i": name, "r": …}`; `r` is null where Lean made the syntax itself.
Lake's `setup-file` supplies the file's options; ArtaReader's CLI frontend observes errors from
asynchronous commands.
-/

open Lean Elab

def range (stx : Syntax) : Json :=
  match stx.getPos?, stx.getTailPos? with
  | some start, some stop => Json.arr #[toJson start.byteIdx, toJson stop.byteIdx]
  | _, _ => Json.null

partial def tree (stx : Syntax) : Json :=
  match stx with
  | .missing => Json.null
  | .atom _ text => Json.mkObj [("t", toJson text), ("r", range stx)]
  | .ident _ _ name _ => Json.mkObj [("i", toJson name.toString), ("r", range stx)]
  | .node _ kind args =>
    Json.mkObj [("k", toJson kind.toString), ("r", range stx), ("a", Json.arr (args.map tree))]

/-- The natural number a parser description writes, `OfNat.ofNat n` or a literal. -/
def natOf? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.appFn!.appArg! with
      | .lit (.natVal n) => some n
      | _ => none
    else none

/-- The symbol of a parser description `ParserDescr.symbol s`. -/
def symbolOf? (e : Expr) : Option String :=
  if e.isAppOfArity ``ParserDescr.symbol 1 then
    match e.appArg! with
    | .lit (.strVal s) => some s.trimAscii.toString
    | _ => none
  else none

/-- What the declaration of the notation `kind` says, if it is `term symbol term` or a symbol alone. -/
def declared? (env : Environment) (kind : Name) : Option Json := do
  let value ← (env.find? kind).bind (·.value?)
  let args := value.getAppArgs
  if value.isAppOfArity ``ParserDescr.trailingNode 4 then
    let prec ← natOf? args[1]!
    guard (args[3]!.isAppOfArity ``ParserDescr.binary 3)
    let parts := args[3]!.getAppArgs
    let symbol ← symbolOf? parts[1]!
    guard (parts[2]!.isAppOfArity ``ParserDescr.cat 2)
    let operand := parts[2]!.getAppArgs
    guard (operand[0]!.isApp && operand[0]!.appArg! == mkStrLit "term")
    let rhs ← natOf? operand[1]!
    return Json.mkObj [("infix", toJson symbol), ("prec", toJson prec), ("rhs", toJson rhs)]
  if value.isAppOfArity ``ParserDescr.node 3 then
    return Json.mkObj [("nullary", toJson (← symbolOf? args[2]!))]
  none

/-- The kinds of `stx`'s nodes. -/
partial def kindsOf (stx : Syntax) (found : NameSet) : NameSet :=
  match stx with
  | .node _ kind args => args.foldl (fun acc arg => kindsOf arg acc) (found.insert kind)
  | _ => found

/-- The libraries whose notation is named only where a file uses it (see the module doc). -/
def libraryRoots : List Name :=
  [`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph,
   `LeanSearchClient, `Cli]

/-- The constants the file and the modules of a book or of ArtaReader declare. -/
def ownConstants (env : Environment) : Array Name := Id.run do
  let mut names := #[]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless libraryRoots.contains module.getRoot do
      names := names ++ data.constNames
  return names ++ env.constants.map₂.toList.toArray.map (·.1)

/-- The report of the module doc: what the file uses first, so that it wins for a shared symbol. -/
def declaredReport (env : Environment) (commands : Array Syntax) : Json :=
  let used := commands.foldl (fun acc stx => kindsOf stx acc) {}
  let kinds := used.toArray ++ ownConstants env
  let (_, entries) := kinds.foldl (init := (({} : NameSet), (#[] : Array Json)))
    fun (seen, entries) kind =>
      if seen.contains kind then (seen, entries)
      else (seen.insert kind, match declared? env kind with
        | some entry => entries.push entry
        | none => entries)
  Json.mkObj [("declared", Json.arr entries)]

unsafe def main (args : List String) : IO UInt32 := do
  let (file, scopes) ← match args with
    | [file, "--scopes"] => pure (System.FilePath.mk file, true)
    | [file] | [file, _] => pure (System.FilePath.mk file, false)
    | _ => throw <| IO.userError "usage: ParseTrees FILE.lean [MODULE | --scopes]"
  -- Lake's workspace loader is native code; it cannot run in `lean --run`'s
  -- interpreter. Ask Lake for its public setup protocol, including library options.
  let setup ← IO.Process.output { cmd := "lake", args := #["setup-file", file.toString] }
  if setup.exitCode != 0 then
    IO.eprintln setup.stderr
    IO.eprintln s!"ParseTrees: {file}: its imports did not load; build them first"
    return 1
  let setup : ModuleSetup ← IO.ofExcept (Json.parse setup.stdout >>= fromJson?)
  -- Re-read in the interpreter, which spends more heartbeats than the build (`interpretedOptions`).
  let options := ArtaCli.interpretedOptions setup.options.toOptions
  -- The computed scopes are recorded only when asked for.
  let options := if scopes then options.setBool `arta.scopes.export true else options
  initSearchPath (← findSysroot)
  enableInitializersExecution
  -- Use the CLI's frontend: it collects asynchronous errors at each command and
  -- matches Lake's options, including guarded commands that inspect async tasks.
  -- Lake calls a file in none of its libraries `_unknown`.
  let module := if setup.name == `_unknown then `_stdin else setup.name
  let (state, messages, _) ← ArtaCli.elaborate file { module, options } (validate := false)
  if messages.hasErrors then
    for message in messages.toList do
      IO.eprintln (← message.toString)
    IO.eprintln s!"ParseTrees: {file}: its commands did not elaborate"
    return 1
  let out ← IO.getStdout
  if scopes then
    let levels := (← Arta.Scopes.exported.get).toArray.qsort (·.1 < ·.1)
    for (_, level) in levels do
      out.putStrLn level.toJson.compress
    return 0
  for command in state.commands do
    out.putStrLn (tree command).compress
  out.putStrLn (declaredReport state.commandState.env state.commands).compress
  return 0
