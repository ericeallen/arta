import Lean.Compiler.ExternAttr
import Lean.Compiler.IR.CompilerM
import Lean.Util.Path

/-! # Eager Fin eliminators reachable from compiled trusted modules

`lean --run EagerFinAudit.lean ELIMINATOR… -- MODULE…` imports the modules at `OLeanLevel.private`
and walks the compiled IR's call graph from every IR declaration of each named module, through the
IR of every module they import. A declaration whose name begins with an `ELIMINATOR` is reached
when the eliminator itself, a reduced-arity or boxed variant, or a specialization of it is called;
every trusted declaration that reaches one is refused, with the shortest chain of calls that does.
A module's generated C names only its own calls, so a symbol check cannot see an eliminator that a
library function calls on the module's behalf: a specialization named after its caller,
`f._at_.caller.spec_0`, can reach `Fin.hIterate` through `BitVec.iunfoldr`.

The walk follows calls between compiled Lean functions; a function implemented in C (`@[extern]`)
ends a chain. It visits each declaration once, so it is bounded by the IR of the import closure. It
stops, naming the chain, at a reached Lean function whose compiled body the environment does not
hold, such as a module whose `.ir` was not loaded, which exports only a bodiless stub; at a named
module that has constants but contributes no IR; and at an eliminator with no compiled declaration.
Otherwise it would pass over code it cannot see. -/
open Lean

/-- The constants that an IR body applies, fully or partially, in every alternative and join point.
A closure applied with `ap` was made by a partial application that the walk also reaches. -/
private partial def callees (acc : Array Name) : IR.FnBody → Array Name
  | .vdecl _ _ e k => callees (match e with | .fap f _ | .pap f _ => acc.push f | _ => acc) k
  | .jdecl _ _ v k => callees (callees acc v) k
  | .case _ _ _ alts => alts.foldl (fun a alt => callees a alt.body) acc
  | .set _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k | .inc _ _ _ _ k
  | .dec _ _ _ _ k | .del _ k => callees acc k
  | .ret .. | .jmp .. | .unreachable => acc

/-- The calls of a reached declaration: its body's, none for a function implemented in C, and an
error for a Lean function without a compiled body here. -/
private def reachedCallees (env : Environment) (n : Name) : Except String (Array Name) :=
  match IR.findEnvDecl env n with
  | some (.fdecl _ _ _ body _) => .ok (callees #[] body)
  | some (.extern ..) => if isExtern env n then .ok #[] else .error s!"no compiled body for {n}"
  | none => .error s!"no compiled IR for {n}"

/-- Every IR declaration a module contributes, at each level that records them. -/
private def moduleDecls (env : Environment) (idx : ModuleIdx) : Array IR.Decl :=
  IR.declMapExt.getModuleEntries env idx (level := .exported) ++
    IR.declMapExt.getModuleEntries env idx (level := .server) ++ IR.declMapExt.getModuleIREntries env idx

def main (args : List String) : IO UInt32 := do
  let eliminators := (args.takeWhile (· != "--")).map String.toName
  let modules := ((args.dropWhile (· != "--")).drop 1).map String.toName
  if eliminators.isEmpty || modules.isEmpty then
    throw (IO.userError "usage: lean --run EagerFinAudit.lean ELIMINATOR… -- MODULE…")
  let eager (n : Name) : Bool := eliminators.any (·.isPrefixOf (privateToUserName n))
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules (modules.toArray.map ({ module := · })) {} (loadExts := true) (level := .private)
  for e in eliminators do
    if (IR.findEnvDecl env e).isNone then throw (IO.userError s!"no compiled declaration for the eliminator {e}")
  -- The trusted declarations, each with its module.
  let mut roots : Array (Name × Name) := #[]
  let mut seen : NameSet := {}
  for m in modules do
    let some idx := env.getModuleIdx? m | throw (IO.userError s!"missing compiled module {m}")
    let decls := moduleDecls env idx
    if decls.isEmpty && !env.header.moduleData[idx.toNat]!.constNames.isEmpty then
      throw (IO.userError s!"missing compiled IR for {m}")
    for d in decls do
      unless seen.contains d.name do
        seen := seen.insert d.name
        roots := roots.push (d.name, m)
  -- Breadth-first over the call graph, recording who calls whom among the declarations reached.
  let mut todo := roots.map (·.1)
  let mut callers : NameMap (Array Name) := {}
  let mut parent : NameMap Name := {}
  let mut hits : Array Name := #[]
  let mut i := 0
  while h : i < todo.size do
    let n := todo[i]
    i := i + 1
    if eager n then
      hits := hits.push n
      continue
    match reachedCallees env n with
    | .error e =>
      let mut chain := [n]
      while h : chain.length ≤ todo.size do
        let some p := parent.find? chain.head! | break
        chain := p :: chain
      throw (IO.userError s!"{e}, reached by {" → ".intercalate (chain.map toString)}")
    | .ok ts =>
      for t in ts do
        callers := callers.insert t ((callers.getD t #[]).push n)
        unless seen.contains t do
          seen := seen.insert t
          parent := parent.insert t n
          todo := todo.push t
  -- Backward from the eliminators: each declaration that reaches one, and its next call toward it.
  let mut next : NameMap Name := {}
  let mut queue := hits
  let mut j := 0
  while h : j < queue.size do
    let n := queue[j]
    j := j + 1
    for c in callers.getD n #[] do
      unless next.contains c || hits.contains c do
        next := next.insert c n
        queue := queue.push c
  let mut refused := 0
  for (root, m) in roots do
    if hits.contains root || next.contains root then
      refused := refused + 1
      let mut path := #[root]
      let mut cur := root
      while h : path.size ≤ queue.size do
        let some n := next.find? cur | break
        path := path.push n
        cur := n
      IO.println s!"eager Fin eliminator reachable from {m}: {" → ".intercalate (path.toList.map toString)}"
  if refused == 0 then
    IO.println s!"{roots.size} compiled declarations in {modules.length} modules reach no eager Fin eliminator ({i} walked)"
    return 0
  return 1
