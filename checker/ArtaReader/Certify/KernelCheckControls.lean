import ArtaReader.Certify.KernelCheck

/-! The limits under which a verdict asks Lean's kernel again (`Arta.KernelCheck.refusals`): that of
heartbeats holds for each declaration by itself, reaching one is no verdict, and a refusal decides all
the same. The limits here are small enough to reach at once. -/

open Lean Elab Command Arta

/-- The commands that add `theorems`, each by its name, statement and proof, without asking the
kernel, each with the environment that it leaves. -/
def adding (theorems : Array (Name × Term × Term)) : CommandElabM (Array (Syntax × Environment)) := do
  let mut env ← getEnv
  let mut commands : Array (Syntax × Environment) := #[]
  for (name, statement, proof) in theorems do
    let declaration ← liftTermElabM do
      let type ← Term.elabTermAndSynthesize statement none
      let value ← Term.elabTermAndSynthesize proof none
      return Declaration.thmDecl { name, levelParams := [], type, value }
    let .ok added := env.addDeclCore 0 0 declaration none (doCheck := false)
      | throwError "{name} is not added"
    env := added
    commands := commands.push (mkIdent name, env)
  return commands

/-- What the check says, within `heartbeats`, of `theorems`, added without asking the kernel. -/
def refused (heartbeats : Nat) (theorems : Array (Name × Term × Term)) :
    CommandElabM (Array KernelCheck.Refusal) := do
  let imports ← getEnv
  let commands ← adding theorems
  KernelCheck.refusals imports commands ((commands.back?.map (·.2)).getD imports) heartbeats

/-- A true theorem for which the kernel counts a list of `length` numbers. -/
def counting (name : Name) (length : Nat) : CommandElabM (Name × Term × Term) := do
  let length := quote length
  return (name, ← `((List.range $length).length = $length), ← `(Eq.refl ($length : Nat)))

run_cmd do
  let limits := (Array.range 25).map (2 ^ ·)
  let some limit ← limits.findM? fun limit => return (← refused limit #[← counting `one 1000]).isEmpty
    | throwError "no limit up to {limits.back!} heartbeats is enough for a list of 1000 numbers"
  -- `one` spends more than half of `limit`, so three like it spend more than all of it.
  let three := #[← counting `one 1000, ← counting `two 1000, ← counting `three 1000]
  unless (← refused limit three).isEmpty do
    throwError "the declarations of a file share one limit"
  -- What the thread has allocated is no part of the count, nor does it raise the limit.
  IO.addHeartbeats (100 * limit)
  if (← refused (limit / 2) #[← counting `one 1000]).isEmpty then
    throwError "a declaration that needs more than its limit is accepted"
  let endless ← counting `endless 100000000
  let stopped ← refused limit #[endless]
  unless stopped.map (ResourceLimit.ofMessage? ·.message) == #[some .heartbeats] do
    throwError "reaching the limit is reported as something else"
  let refusals ← refused limit #[endless, (`wrong, ← `((1 : Nat) = 2), ← `(True.intro))]
  unless refusals.map (·.declaration?) == #[some `wrong] &&
      refusals.all (·.message.hasTag (· == KernelCheck.refusal)) do
    throwError "a limit reached first hides a refusal"

/-- What Lean's replay throws where the kernel gives `error` about a declaration. -/
def thrownFor (error : Kernel.Exception) : CommandElabM IO.Error :=
  return .userError s!"while replaying declaration 'nested':\n{← (error.toMessageData {}).toString}"

run_cmd do
  -- The replay, which has the last word, gives the kernel's reasons as text. It sets the kernel no limit, so only
  -- the end of the memory or of the stack can stop it there. Neither comes within a test's time.
  for error in [Kernel.Exception.deterministicTimeout, .excessiveMemory, .deepRecursion] do
    let limit? := ResourceLimit.ofKernel? error
    unless limit?.isSome && (← KernelCheck.replayLimit? (← thrownFor error)) == limit? do
      throwError "the replay takes a limit for a refusal: {error.toMessageData {}}"
  let #[(command, env)] ← adding #[(`wrong, ← `((1 : Nat) = 2), ← `(True.intro))]
    | throwError "one command adds one theorem"
  let some info := env.find? `wrong | throwError "the theorem is not added"
  let some refusal ← KernelCheck.replay (← getEnv) #[(command, .ofList [(`wrong, info)])]
    | throwError "the replay takes a wrong proof"
  unless (ResourceLimit.ofMessage? refusal.message).isNone && refusal.message.hasTag (· == KernelCheck.refusal) do
    throwError "the replay takes a refusal for a limit"

#guard ResourceLimit.ofKernel? .excessiveMemory == some .memory
