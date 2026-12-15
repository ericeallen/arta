import Lean

/-!
# The cost log

What ArtaReader's inspections and drafts spend, recorded for study: with `arta.costLog` set to
a directory, each inspection attempt and each closer a draft tries are appended to the file's
log there, `<directory>/<module>.jsonl` (`LogKey`), one JSON object per line. Off by default,
and nothing is recorded or changed when it is off.

A file's logs, this one and the draft log (`arta.draftLog`), and the candidates a prover
proposes for it (`arta.draftCandidates`), are kept under its module's name, never its stem:
two files of one book may share a stem, as a paper's several `Book.lean`s do.

The step and the closer an attempt is made for travel in the options, `arta.costLog.step`
and `arta.costLog.closer`, set around what is measured; an attempt made for a written
justification has neither.

Every record says whether it was made while replaying a block (`Similarly`, `By symmetry`,
and their synonyms). A replay retains the original source positions but changes their
context; its drafts and candidate outcomes must not replace the original source's results.
-/

namespace Arta

open Lean

register_option arta.costLog : String := {
  defValue := ""
  descr := "directory to append the costs of inspections and drafts to, as JSON lines; empty: off"
}

/-- The options key for the step being measured, `line:column`. -/
def costLogStep : Name := `arta.costLog.step

/-- The options key for the closer being tried. -/
def costLogCloser : Name := `arta.costLog.closer

/-- Internal lexical context for logs made while replaying an earlier block. -/
def logReplayed : Name := `arta.log.replayed

/-- Whether costs are recorded. -/
def costLogOn {m : Type → Type} [Monad m] [MonadOptions m] : m Bool :=
  return !(arta.costLog.get (← getOptions)).isEmpty

/-- What a file's logs, and the candidates a prover proposes for it, are kept under. -/
inductive LogKey where
  /-- The file's module, which `lake build`, `arta-lean check`, and `lean` run from the package's
  root name from the file's path: `Corpus.Axler.Ch3A` for `Corpus/Axler/Ch3A.lean`. -/
  | module (name : Name)
  /-- A file with no module's name: one outside the directory Lean runs in, which `lean` and
  `arta-lean check` name `_stdin`, as `lean` names standard input. Its path, made absolute, keeps
  it apart from every other file, whatever its stem; standard input, which has no path, is kept
  under `<stdin>`, as one file whose runs append to one log. -/
  | path (file : System.FilePath)

/-- The current file's key: its module, or its path if Lean gave it none. -/
def logKey : CoreM LogKey := do
  let module := (← getEnv).mainModule
  if module != .anonymous && module != `_stdin then return .module module
  let file := (← read).fileName
  match ← (IO.FS.realPath file).toBaseIO with
  | .ok path => return .path path
  | .error _ => return .path file

/-- The key as a candidates file writes it: the module's name as its path spells it, without
Lean's escapes, or the path. -/
def LogKey.toString : LogKey → String
  | .module name => name.toString (escape := false)
  | .path file => file.toString

/-- The module a record names: the module's name, or `null` for a file with none. -/
def LogKey.moduleJson (key : LogKey) : Json :=
  match key with
  | .module _ => toJson key.toString
  | .path _ => .null

/-- The file's log in `directory`: `<directory>/<module>.jsonl`, or for a file with no module's
name, its path below `<directory>/_stdin/`, `_stdin/tmp/x/Book.lean.jsonl`, where no module's log
is. -/
def LogKey.logFile (key : LogKey) (directory : System.FilePath) : System.FilePath :=
  match key with
  | .module _ => directory / s!"{key.toString}.jsonl"
  | .path file =>
    directory / "_stdin" / System.mkFilePath (file.components.filter (!·.isEmpty))
      |>.addExtension "jsonl"

/-- Append `fields`, with their file, module and replay context, as one line of JSON to the
current file's log in `directory` (`LogKey.logFile`). -/
def appendRecord (directory : String) (fields : List (String × Json)) : CoreM Unit := do
  let key ← logKey
  let replayed : Bool := (← getOptions).get logReplayed false
  let record := Json.mkObj <|
    ("file", toJson (← read).fileName) :: ("module", key.moduleJson) ::
    ("replayed", toJson replayed) :: fields
  let log := key.logFile directory
  if let some parent := log.parent then IO.FS.createDirAll parent
  let handle ← IO.FS.Handle.mk log .append
  handle.putStrLn record.compress

/-- Append `fields`, with the file, step, and closer they were recorded for, to the file's log. -/
def logCost (fields : List (String × Json)) : CoreM Unit := do
  let options ← getOptions
  let directory := arta.costLog.get options
  if directory.isEmpty then return
  appendRecord directory <|
    [("step", toJson (options.get costLogStep "")),
      ("closer", toJson (options.get costLogCloser ""))] ++ fields

end Arta
