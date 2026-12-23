import ArtaReader.Certify.KernelCheck

/-! The limit under which a verdict asks Lean's kernel again (`Arta.KernelCheck.refusals`): it holds
for each declaration by itself, reaching it is no verdict, and a refusal decides all the same. The
limits here are small enough to reach at once. -/

open Lean Elab Command Arta

/-- What the check says, within `heartbeats`, of theorems added without asking the kernel, each by a
command of its own: their names, statements and proofs. -/
def refused (heartbeats : Nat) (theorems : Array (Name × Term × Term)) :
    CommandElabM (Array KernelCheck.Refusal) := do
  let imports ← getEnv
  let mut env := imports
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
  KernelCheck.refusals imports commands env heartbeats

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
