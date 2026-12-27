import Lean

/-!
# The cache

A result ArtaReader computes, such as which of inspection's attempts closed a goal, is determined
by what it depends on: the toolchain and the libraries pinned in `lake-manifest.json`, the source
of every module of this project the file imports, and the text it was computed from. With
`arta.cache` naming a directory (`.lake/arta-cache` unless set otherwise; empty turns it
off, and deleting the directory forgets it), a result is stored there under a hash of all of
these and, while none of them changes, read back instead of computed again. Proofs are never
cached: every justification is elaborated and checked as before.

An edit invalidates the results computed from the file after it, and a change to an imported
module those of every file importing it.

`arta-lean check` and `arta-lean dev certify`, the reader's checks, neither read nor write the cache, whatever the file sets
`arta.cache` to. A result
read back changes what is computed after it: the attempt that closed a goal is tried first the
next time, the attempt that closes decides the proof term, and the term decides what the check
finds of it. The key does not hold everything an attempt depends on, as the file's own
declarations before the goal, so a result stored from one file, or from a run under another
budget, can reorder another's attempts. A build may accept that for speed; the reader's verdict
is to depend on the artifact alone, never on what was computed before it. A winner is also
stored only from a run whose order a later run reads (`firstAttempt`), never from one whose
attempts share a budget, where which of them closes depends on what those before it spent.
-/

namespace Arta

open Lean

register_option arta.cache : String := {
  -- On by default, relative to the project root where Lake runs Lean, so that builds share it
  -- however each passes its options; `arta-lean check` and `arta-lean dev certify` never use it (`cacheDisabled`).
  defValue := ".lake/arta-cache"
  descr := "directory in which to cache the results ArtaReader computes; empty: off"
}

/-- The project modules' source and the pinned libraries, hashed once per file elaborated. -/
initialize importsFingerprint : IO.Ref (Option (String × UInt64)) ← IO.mkRef none

/-- A hash of what every result in the file being elaborated depends on besides the file's
own text: the toolchain, the manifest, and the source of each imported module of this project,
found by its name under the working directory. -/
def fingerprint : CoreM UInt64 := do
  let file := (← read).fileName
  if let some (cachedFile, hash) ← importsFingerprint.get then
    if cachedFile == file then return hash
  let mut hash := s!"{Lean.versionString} {Lean.githash}".hash
  if ← System.FilePath.pathExists "lake-manifest.json" then
    hash := mixHash hash (← IO.FS.readFile "lake-manifest.json").hash
  for module in (← getEnv).header.moduleNames do
    let path := System.mkFilePath (module.components.map (·.toString)) |>.addExtension "lean"
    if ← path.pathExists then
      hash := mixHash hash (mixHash module.toString.hash (← IO.FS.readFile path).hash)
  importsFingerprint.set (some (file, hash))
  return hash

/-- Set by `arta-lean check` and `arta-lean dev certify`, so neither reader reads nor writes the cache, whatever
the file sets `arta.cache` to: process state, which no option the file sets reaches. -/
initialize cacheDisabled : IO.Ref Bool ← IO.mkRef false

/-- Where the result of kind `kind` computed from the text `upTo` is stored, if caching is on. -/
def cachePath (kind : String) (upTo : String) : CoreM (Option System.FilePath) := do
  if ← cacheDisabled.get then return none
  let directory := arta.cache.get (← getOptions)
  if directory.isEmpty then return none
  let key := mixHash (← fingerprint) (mixHash kind.hash upTo.hash)
  let hex := String.ofList (Nat.toDigits 16 key.toNat)
  return some (System.FilePath.mk directory / (hex.take 2).toString / s!"{hex}.txt")

/-- Report filesystem failures outside the tactic message log, which speculative proof search
restores when an attempt fails. A failed cache operation must not disappear behind a report
that a mathematical step does not close by inspection. The original error still propagates. -/
private def cacheIO {α : Type} (operation : String) (path : System.FilePath)
    (action : IO α) : IO α := do
  try action
  catch error =>
    IO.eprintln s!"ArtaReader cache {operation} failed at {path}: {error}"
    throw error

/-- The cached result, if there is one. -/
def cachedResult? (path : System.FilePath) : IO (Option String) :=
  cacheIO "read" path do
    if ← path.pathExists then return some (← IO.FS.readFile path) else return none

/-- Store a result, atomically, so that files built in parallel can share the cache. -/
def storeResult (path : System.FilePath) (result : String) : IO Unit :=
  cacheIO "write" path do
    if let some parent := path.parent then IO.FS.createDirAll parent
    let temporary := path.addExtension s!"tmp{← IO.monoNanosNow}"
    IO.FS.writeFile temporary result
    IO.FS.rename temporary path

end Arta
