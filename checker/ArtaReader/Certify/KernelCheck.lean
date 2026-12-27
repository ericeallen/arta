import ArtaReader.Budget

/-!
# The kernel, asked again

That Lean added a declaration does not show that its kernel accepted it: Lean leaves the kernel out
under `debug.skipKernelTC`, and wherever Lean code calls `Environment.addDeclCore` with
`doCheck := false`. So a command that gives a verdict on a file asks the kernel itself about
everything that the file adds to its imports (`refusals`).

`Kernel.Environment.replay`, Lean's own, has the last word. It starts from the environment of the
imports and trusts nothing that the file did to it, so it also refuses a theorem that rests on
itself. But it sets the kernel no limit, and a declaration that the kernel has never seen may take
it longer than anyone waits. So the kernel is first asked about each declaration alone, within a
limit (`heartbeats`), among all that the file leaves. When it has finished with each, the replay,
which gives it the same work again, ends too. An inductive type needs no such trial: Lean sends one
to its kernel whenever it adds one, even unchecked.

Where its kernel is not asked, Lean adds a constant even under a name that an import holds. The
kernel refuses a name that is taken, and so does this check, whatever the constant is. It does so
before it asks, because the replay passes over a theorem that has the import's statement.

Neither pass reads what the file declares `unsafe`, an axiom among them, or its `partial` definitions.
These prove nothing: the kernel refuses a theorem that uses one.

Lean elaborates in the background, and shows later commands a declaration before the kernel has it.
One that never reaches the kernel is refused too: nothing rests on it, but the file shows it.
-/

namespace Arta.KernelCheck

open Lean

/-- The heartbeats that the kernel may spend on one declaration, whatever the file sets: a tenth of
Lean's default. The costliest declaration of the corpus takes 110,000 of them. A computation that
does not end reaches the limit within about a minute, and has then taken 3 to 6 GB. At Lean's
default one had not ended after 7 minutes, with 18 GB. -/
def heartbeats : Nat := 20000 * 1000

/-- Marks the error of a declaration that the kernel refuses, for `arta-lean check` to report by its
own code. -/
def refusal : Name := `Arta.kernelRefusal

/-- What the kernel did not accept, and why, for its author. -/
structure Refusal where
  /-- The command that added it. -/
  command : Syntax
  /-- The file's declaration to report it at. None where an import holds one of that name, or where
  the kernel refused what the whole command adds. -/
  declaration? : Option Name
  /-- Marked `refusal`, or with the `ResourceLimit` that kept the kernel from an answer. -/
  message : MessageData

/-- A name that `env` does not hold, whatever the file's code added: under it the kernel is asked about
one declaration, since `env` holds the declaration's own name already. -/
private partial def freeName (env : Kernel.Environment) (index : Nat := 0) : Name :=
  let name := .num `Arta.KernelCheck.trial index
  if (env.find? name).isSome then freeName env (index + 1) else name

/-- The declaration that adds `info` under the name `name`; none for an inductive type, or for what
comes with one. -/
private def declaration? (info : ConstantInfo) (name : Name) : Option Declaration :=
  match info with
  | .axiomInfo value => some (.axiomDecl { value with name })
  | .defnInfo value => some (.defnDecl { value with name })
  | .thmInfo value => some (.thmDecl { value with name })
  | .opaqueInfo value => some (.opaqueDecl { value with name })
  | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => none

/-- `error`, which the kernel gave about `info` under another name, with the declaration's own. -/
private def withOwnName (info : ConstantInfo) (error : Kernel.Exception) : Kernel.Exception :=
  match error with
  | .declTypeMismatch env declaration type =>
    .declTypeMismatch env ((declaration? info info.name).getD declaration) type
  | .declHasMVars env _ term => .declHasMVars env info.name term
  | .declHasFVars env _ term => .declHasFVars env info.name term
  | .thmTypeIsNotProp env _ type => .thmTypeIsNotProp env info.name type
  | error => error

/-- Why the kernel does not accept `info`, asked about it alone in `env`, which holds it and all
that it uses, under the name `trial`, which `env` does not hold; none if the kernel accepts it, or if
it is an inductive type or comes with one. Asked in a task of its own, because the kernel compares its
limit with all the heartbeats it has spent on the thread, a count of its own that Lean resets only
where a task starts. -/
private def ask (env : Kernel.Environment) (trial : Name) (info : ConstantInfo) (heartbeats : Nat) :
    Option Kernel.Exception := do
  let declaration ← declaration? info trial
  -- A depth of 0 is no limit but the stack's.
  match (Task.spawn fun _ => env.addDeclCore heartbeats.toUSize 0 declaration none).get with
  | .ok _ => none
  | .error error => withOwnName info error

/-- The declaration of `env` that `name` belongs to, as its author wrote it: `f` for `f._proof_1`, a lemma of
Lean's own. An author may call a result `proof_1` too. Lean records where that one stands in its file, and records no
place for a lemma of its own. `name` itself, if it belongs to no declaration. -/
def written (env : Environment) (name : Name) : Name :=
  owner name
where
  owner : Name → Name
    | .anonymous => name
    | part@(.str parent _) | part@(.num parent _) =>
      let hasPlace := (declRangeExt.find? (level := .exported) env part <|>
        declRangeExt.find? (level := .server) env part).isSome
      if (privateToUserName part).isInternalDetail && !hasPlace then owner parent
      else if env.contains part then part else name

/-- The constants that `final` adds to `imports`, with the command that added each: the first of
`commands` whose environment holds it. What none of them holds comes last, without a command. A
constant counts also under a name that an imported module holds: Lean adds one there if its kernel
is not asked. -/
private def addedByCommand (imports : Environment) (commands : Array (Syntax × Environment))
    (final : Environment) : Array (Syntax × Std.HashMap Name ConstantInfo) :=
  -- `map₂` is what an environment holds beyond its imported modules.
  let before := imports.constants.map₂
  let held := commands.map fun (_, env) => env.constants.map₂
  let empty := (commands.map fun (command, _) => (command, {})).push (.missing, {})
  final.constants.map₂.foldl (init := empty) fun groups name info =>
    if before.contains name then groups else
    let index := (held.findIdx? (·.contains name)).getD commands.size
    groups.modify index fun (command, constants) => (command, constants.insert name info)

/-- The declarations that `final` shows and does not hold for the kernel, each with the first of
`commands` whose environment shows it. -/
private def neverGiven (commands : Array (Syntax × Environment)) (final : Environment) :
    BaseIO (Array (Syntax × Name)) := do
  let given := final.constants.map₂
  let shown ← final.getLocalConstantInfos
  return (shown.map (·.name)).filter (!given.contains ·) |>.map fun name =>
    ((commands.find? (·.2.contains name)).elim .missing (·.1), name)

/-- What the kernel ran out of, where it reached `limit`. -/
private def reached (limit : ResourceLimit) (heartbeats : Nat) : MessageData :=
  match limit with
  | .heartbeats => m!"its limit of {heartbeats / 10 ^ 6} million heartbeats"
  | .memory => m!"its limit of memory"
  | .recursionDepth => m!"the end of its stack"
  | .timeout | .certificateSearch => m!"a limit"

/-- The limit at which the kernel stopped a replay, if one did. `Kernel.Environment.replay` gives the
kernel's exception only as Lean's text for it, after the names of the declarations, so it is compared
with that text. -/
def replayLimit? (why : IO.Error) : IO (Option ResourceLimit) := do
  for error in [Kernel.Exception.deterministicTimeout, .excessiveMemory, .deepRecursion] do
    if why.toString.endsWith (← (error.toMessageData {}).toString) then
      return ResourceLimit.ofKernel? error
  return none

/-- Why the kernel does not take the constants of `added` when it is given each command's, one command
after another, from the `imports` up; none if it takes them all. -/
def replay (imports : Environment) (added : Array (Syntax × Std.HashMap Name ConstantInfo)) :
    IO (Option Refusal) := do
  let mut env := imports.toKernelEnv
  for (command, constants) in added do
    match ← (env.replay constants).toBaseIO with
    | .ok replayed => env := replayed
    | .error why =>
      let message := match ← replayLimit? why with
        | some limit => limit.tagMessage m!"Lean's kernel reached {reached limit heartbeats} before it \
            finished with what this command adds, asked from the file's imports up: {why}"
        | none => .tagged refusal m!"Lean's kernel refuses what this command adds, when it is \
            asked from the file's imports up: {why}"
      return some { command, declaration? := none, message }
  return none

/-- What the kernel does not accept of the constants that the environment `final` adds to `imports`,
where `commands` are the file's, each with the environment it left. Empty only if the kernel has
accepted them all, one after another, from the imports up. A refusal decides, so a limit is reported
only if nothing is refused. -/
def refusals (imports : Environment) (commands : Array (Syntax × Environment)) (final : Environment)
    (heartbeats : Nat := heartbeats) : IO (Array Refusal) := do
  let added := addedByCommand imports commands final
  let trial := freeName final.toKernelEnv
  let mut refused := (← neverGiven commands final).map fun (command, name) => {
    command, declaration? := none
    message := .tagged refusal m!"The commands after this one see `{privateToUserName name}`, and Lean's \
      kernel was never given it" }
  let mut unfinished := #[]
  for (command, constants) in added do
    for (name, info) in constants.toArray.qsort (·.1.lt ·.1) do
      let error? := if imports.contains name then
          some (Kernel.Exception.alreadyDeclared imports.toKernelEnv name)
        else if info.isUnsafe || info.isPartial then none
        else ask final.toKernelEnv trial info heartbeats
      let some error := error? | continue
      let declaration := written final name
      let declaration? := if imports.contains declaration then none else some declaration
      let shown := privateToUserName declaration
      if let some limit := ResourceLimit.ofKernel? error then
        unfinished := unfinished.push {
          command, declaration?
          message := limit.tagMessage m!"Lean's kernel reached {reached limit heartbeats} before it \
            finished with `{shown}`. Split the step into smaller ones" }
      else
        refused := refused.push {
          command, declaration?
          message := .tagged refusal m!"Lean's kernel refuses `{shown}`, which was added without \
            asking it: {error.toMessageData {}}" }
  unless refused.isEmpty do return refused
  unless unfinished.isEmpty do return unfinished
  return (← replay imports added).toArray

end Arta.KernelCheck
