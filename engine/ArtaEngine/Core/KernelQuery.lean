module
public import Lean.Environment
import Lean.Util.CollectLevelParams

/-!
# Disposable kernel queries

Implements the four kernel queries used by `Adapter.lean` (type inference, weak-head function type,
sort extraction, and definitional equality of types) through one checked entry point
(`Kernel.query`, wrapping `Environment.addDeclCore` with `doCheck := true`). `observe` allocates a
fresh universe parameter `u` and forces a `letTypeMismatch` or `appTypeMismatch` to extract the
kernel's diagnostic type without calling lower-level kernel primitives; `equalTypes` checks the
identity function at `a → b`. (`<$>` is functor `map`.) -/
public section
namespace ArtaEngine.Core
open Lean

/-! ## Checked kernel invocation and probe helpers -/

/-- Lean's default heartbeat allowance, in the kernel's units. -/
def Kernel.heartbeatLimit : Nat := 200000000

/-- Lean's default kernel recursion limit. -/
def Kernel.recursionLimit : Nat := 512

/-- The one native checking operation. Drop the elaborator's transient private-name trie
between insertions. An export can span modules with equal private user names.

The toolchain kernel counts its steps per thread and compares the thread's running total with
the limit it is given. Only the start of a task resets that count. So each query runs as its own
task, and both limits are the query's own: its answer depends on the environment and the
declaration, never on what the thread has already checked.

This needs the runtime's task manager, with a worker that may start a thread: the count is
reset where a pool thread starts a task, and nowhere else. Every compiled `main` starts the task
manager. A hand-written start whose worker cannot run, such as the closer worker's, must not
reach this operation; the kernel-budget control fails in a binary where no task starts. -/
def Kernel.query (env : Environment) (decl : Declaration) : Except Lean.Kernel.Exception Environment :=
  (Task.spawn fun _ =>
    (Environment.ofKernelEnv env.toKernelEnv).addDeclCore Kernel.heartbeatLimit.toUSize
      Kernel.recursionLimit.toUSize decl none (doCheck := true)).get

private abbrev Answer := Except Lean.Kernel.Exception

private def probeName (env : Environment) : Answer Name := do
  for i in [:Kernel.recursionLimit] do
    let n := Name.num `Arta.KernelQuery i
    if (env.toKernelEnv.find? n).isNone then return n
  throw .deterministicTimeout

private def levels (type : Expr) : List Name :=
  (collectLevelParams {} type).params.toList

private inductive Observation where | inferred | function

private def checkOperand (e : Expr) : Answer Unit := do
  if e.hasLooseBVars then throw (.other "loose bound variable in kernel query")

/-- Closing a telescope binds every preceding local in its later types and values.
Check those operands before abstraction and require each identity to name its own slot. -/
private def queryLocals (ctx : LocalContext) : Answer (Array Expr) := do
  let mut xs := #[]
  for i in [:ctx.decls.size] do
    let some decl := ctx.decls[i]! | continue
    let some stored := ctx.find? decl.fvarId | throw (.other "missing kernel query local")
    unless decl.index == i && stored.index == i && stored.fvarId == decl.fvarId &&
        stored.type == decl.type && stored.value? true == decl.value? true do
      throw (.other "inconsistent kernel query local")
    checkOperand decl.type
    if let some value := decl.value? true then checkOperand value
    xs := xs.push decl.toExpr
  return xs

/-- A sort at a fresh universe parameter cannot occur in the input or its telescope.
It forces the outer let or application to report the inferred type or function type.
The probe introduces no term variables, so all diagnostic locals belong to the caller. -/
private def observe (env : Environment) (ctx : LocalContext) (which : Observation) (e : Expr) :
    Answer (Array Expr × Array Expr × Expr) := do
  checkOperand e
  let xs ← queryLocals ctx
  let ps := levels (ctx.mkForall xs e (usedLetOnly := false))
  let suffix := ps.foldl (init := 0) fun next p => match p with
    | .num _ i => max next (i + 1)
    | _ => next
  let u := Name.num `Arta.KernelQuery suffix
  let marker := Expr.sort (.param u)
  let body := match which with
    | .inferred => Expr.letE `observed marker e (.sort .zero) false
    | .function => Expr.app e marker
  let type := ctx.mkForall xs body (usedLetOnly := false)
  let n ← probeName env
  let err ← match Kernel.query env (.axiomDecl ⟨⟨n, u :: ps, type⟩, false⟩) with
    | .error ex => pure ex
    | .ok _ => throw (.other "kernel observation did not report its fresh sort")
  let (locals, found, result) ← match which, err with
    | .inferred, .letTypeMismatch _ locals _ inferred expected => pure (locals, expected, inferred)
    | .function, .appTypeMismatch _ locals (.app _ arg) fn _ => pure (locals, arg, fn)
    | _, ex => throw ex
  let ys := locals.getFVars
  unless ys.size == xs.size && found == marker do throw err
  return (ys, xs, result)

/-! ## Adapter-facing type queries

Only `Adapter.lean` may call these operations (enforced by the ownership audit). -/

/-- Return the observation in the caller's local context, preserving binder hints. -/
def Kernel.reopenType (observed : Array Expr × Array Expr × Expr) : Expr :=
  let (fromVars, toVars, result) := observed
  if result.hasFVar then result.replaceFVars fromVars toVars else result

/-- Core charges a returned open type before substituting the caller's local identities. -/
def Kernel.observeType (env : Environment) (ctx : LocalContext) (e : Expr) (function : Bool) :
    Except Lean.Kernel.Exception (Array Expr × Array Expr × Expr) :=
  observe env ctx (if function then .function else .inferred) e

/-- Infer the type of `e` in `ctx` and reopen it in the caller's local variables. -/
def Kernel.infer (env : Environment) (ctx : LocalContext) (e : Expr) : Except Lean.Kernel.Exception Expr :=
  Kernel.reopenType <$> Kernel.observeType env ctx e false

/-- Infer the weak-head function type of `e` in `ctx` and reopen it in the caller's locals. -/
def Kernel.functionType (env : Environment) (ctx : LocalContext) (e : Expr) : Except Lean.Kernel.Exception Expr :=
  Kernel.reopenType <$> Kernel.observeType env ctx e true

/-- For a type A : Sort u, the kernel assigns A → A the sort Sort (imax u u) = Sort u.
Checking the product forces the sort even when the inferred type of A needs reduction. -/
def Kernel.typeSort (env : Environment) (ctx : LocalContext) (e : Expr) : Except Lean.Kernel.Exception Expr :=
  Kernel.infer env ctx (.forallE .anonymous e e .default)

/-- Conversion of two types under the local telescope. The identity on A checks at
A → B exactly when A and B are definitionally equal. Only the final declaration mismatch
answers false. Malformed operands and kernel limits retain their original exceptions. -/
def Kernel.equalTypes (env : Environment) (ctx : LocalContext) (a b : Expr) : Except Lean.Kernel.Exception Bool := do
  checkOperand a
  checkOperand b
  let xs ← queryLocals ctx
  let type := ctx.mkForall xs (.forallE .anonymous a b .default) (usedLetOnly := false)
  let value := ctx.mkLambda xs (.lam .anonymous a (.bvar 0) .default) (usedLetOnly := false)
  let n ← probeName env
  let decl : DefinitionVal := {
    name := n, levelParams := levels type, type, value, hints := .opaque, safety := .safe }
  match Kernel.query env (.defnDecl decl) with
  | .ok _ => return true
  | .error (.declTypeMismatch ..) => return false
  | .error ex => throw ex

end ArtaEngine.Core
