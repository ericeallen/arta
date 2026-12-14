import Lean.Replay
import LeanExport.Basic
import LeanExport.Parse

open Lean

/-- Untrusted pilot producer for the single written justification of Ch6A, inner_definite.
    All its in-scope binders are already present in the theorem's telescope. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the Ch6A solution or independent heading export")
  let wire ← IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)
  let heading := `Corpus.Axler.inner_definite
  let witness := heading ++ `sentence1
  let some (.thmInfo t) := wire.constMap[heading]? | throw (IO.userError s!"missing {heading}")
  if wire.constMap.contains witness then throw (IO.userError s!"occupied sentence name {witness}")
  let sentence : TheoremVal := { t with name := witness, all := [witness] }
  let assembled := { t with value := Expr.const witness (t.levelParams.map Level.param) }
  let decls := wire.constMap.insert witness (.thmInfo sentence) |>.insert heading (.thmInfo assembled)
  let companions := [`Quot.mk, `Quot.lift, `Quot.ind]
  let env ← (← mkEmptyEnvironment).toKernelEnv.replay (companions.foldl (·.erase ·) decls)
  for n in `Quot :: companions do
    unless env.find? n == wire.constMap[n]? do throw (IO.userError s!"quotient mismatch {n}")
  IO.eprintln s!"{heading}: 1 sentence declaration, {wire.constMap.size} original constants"
  LeanExport.dumpEnv (.ofKernelEnv env) (some wire.constOrder.toList)
