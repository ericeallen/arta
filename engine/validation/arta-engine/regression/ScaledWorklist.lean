module
import all ArtaEngine.Core.Arena
import ArtaEngine.Kernel.Comparator

open Lean (Json toJson)
open ArtaEngine.Core ArtaEngine.Kernel.Comparator

/-- A proof of True. A leaf is True.intro. Joining two closed proofs with
`let _ : True := left; right` gives another closed proof of True. The complete
binary tree has exactly the requested number of lets and logarithmic depth. -/
private def solutionRows (pins : Export) (lets : Nat) : Work (Array Row) := do
  let nameIndex (name : Lean.Name) : Work Nat := do
    let some i := pins.names.findIdx? (·.name == name) | refuse s!"foundation lacks {name}"
    unless (← pins.findRecord? name).isSome do refuse s!"no foundation record for {name}"
    return i
  let truth ← nameIndex `True
  let intro ← nameIndex `True.intro
  let name := pins.names.size
  let proposition := pins.termCount
  let leaf := proposition + 1
  let mut rows : Array Row := #[.name name (.str 0 "scaledProof"),
    .term proposition (.const truth #[]), .term leaf (.const intro #[])]
  let firstLet := leaf + 1
  -- Number the tree from its root. Children come first in the arena.
  let rootOf (node : Nat) := if node ≤ lets then firstLet + (lets - node) else leaf
  for offset in [0:lets] do
    let node := lets - offset
    let cell := Cell.letE 0 true proposition (rootOf (2 * node)) (rootOf (2 * node + 1))
    rows := rows.push (.term (firstLet + offset) cell)
  let decl := Json.mkObj [("name", toJson name), ("type", toJson proposition),
    ("value", toJson (rootOf 1)), ("levelParams", .arr #[]), ("all", toJson #[name])]
  return rows.push (.decl ⟨.thm, decl⟩)

private def writeExport (path : System.FilePath) (foundation : String) (rows : Array Row) : IO Unit :=
  IO.FS.withFile path .write fun out => do
    out.putStr foundation
    unless foundation.endsWith "\n" do out.putStrLn ""
    for row in rows do out.putStrLn row.json.compress

private def checked {α : Type} (action : Work α) (budget : Nat) : IO (α × Nat) :=
  match action.run budget with
  | .ok result => pure result
  | .refused why => throw (IO.userError why.message)
  | .unavailable why => throw (IO.userError (reprStr why))

public def main (args : List String) : IO UInt32 := do
  let (write, inputs) := match args with
    | "--write" :: rest => (true, rest)
    | rest => (false, rest)
  let [foundation, size, directory] := inputs | throw (IO.userError "expected [--write] FOUNDATION SIZE DIRECTORY")
  let dir := System.FilePath.mk directory
  let lets ← match size with
    | "45000" => pure 45000
    | "90000" => pure 90000
    | _ => throw (IO.userError "expected the 45000- or 90000-cell case")
  let ample := 1000000000
  let prefixText ← IO.FS.readFile foundation
  let (pins, _) ← checked (readExport prefixText) ample
  -- The comparator takes the installation's foundation as the startup brings it: the same file,
  -- under the build's pin.
  let receive ← Artifact.receive (← IO.FS.readBinFile foundation)
  let pin ← IO.ofExcept (Pin.ofRecord (include_str "../../../engine/kernel/foundation.sha256"))
  let (installed, _) ← checked (do Foundation.read (← receive) pin) ample
  if write then
    let heading := Json.arr #[Json.mkObj [("theorem", toJson #["scaledProof"])]]
    let (controlRows, _) ← checked (solutionRows pins 0) ample
    let (proofRows, _) ← checked (solutionRows pins lets) ample
    IO.FS.writeFile (dir / "headings.json") (heading.compress ++ "\n")
    writeExport (dir / "challenge.ndjson") prefixText controlRows
    writeExport (dir / "solution.ndjson") prefixText proofRows
    return 0
  let heading ← IO.FS.readFile (dir / "headings.json")
  let challenge ← IO.FS.readFile (dir / "challenge.ndjson")
  let solution ← IO.FS.readFile (dir / "solution.ndjson")
  let (ref, _) ← checked (do
    let heads ← readHeadings (← readJson heading.toSlice "")
    prepare heads [] installed (← readExport challenge) none none) ample
  let compare (proof : Export) := ArtaEngine.Kernel.Comparator.run ref proof .proofExport
  let (proof, afterRead) ← checked (readExport solution) ample
  let (honest, _) ← checked (compare proof) ample
  unless honest.count == pins.declarationCount + 1 do throw (IO.userError "expected one solution theorem")
  IO.ofExcept honest.comparison
  let (globals, _) ← checked (proof.references `scaledProof) ample
  unless globals == #[`True, `True.intro] do throw (IO.userError "unexpected globals in the solution theorem")
  -- Pay for the full read and leave one comparison unit per added let.
  let allowance := ample - afterRead + lets
  let (baseline, _) ← checked (do compare (← readExport challenge)) allowance
  IO.ofExcept baseline.comparison
  let (submitted, remaining) ← checked (readExport solution) allowance
  match (compare submitted).run remaining with
  | .unavailable .exhausted =>
    IO.eprintln s!"{lets} let cells passed with ample work. After readExport, Comparator.run exhausted the remaining {remaining} units."
    IO.println "no verdict"
    return 2
  | .ok _ => throw (IO.userError "scaled comparison completed within the reduced allowance")
  | .refused why => throw (IO.userError why.message)
  | .unavailable why => throw (IO.userError (reprStr why))
