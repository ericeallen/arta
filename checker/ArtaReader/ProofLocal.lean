import Lean

/-!
# State local to a proof

What one sentence of a proof leaves for the sentences after it: the cases an analysis left
open, the unfolding an `Unfolding … , we consider the cases of …` leaves to them, the cases
`In each case` speaks of. Lean elaborates proofs in parallel, each on its own branch of the
environment, so this state lives in an environment extension local to each branch
(`EnvExtension.AsyncMode.local`). A proof reads and writes only its own, and Lean's
backtracking restores it with the rest of the elaboration state. A process-wide `IO.Ref`
would be shared by proofs elaborated at once, which would overwrite each other's.
-/

namespace Arta

open Lean Meta

/-- A value local to the proof being elaborated (see the module's documentation). -/
structure ProofLocal (σ : Type) where
  ext : EnvExtension σ

instance {σ : Type} [Inhabited σ] : Nonempty (ProofLocal σ) := ⟨⟨default⟩⟩

/-- A new `ProofLocal`, initially `init`; for `initialize`. -/
def ProofLocal.register {σ : Type} (init : σ) : IO (ProofLocal σ) :=
  return ⟨← registerEnvExtension (pure init) (asyncMode := .local)⟩

variable {σ : Type} {m : Type → Type} [Monad m] [MonadEnv m]

/-- The value, as the proof being elaborated has it. -/
def ProofLocal.get [Inhabited σ] (r : ProofLocal σ) : m σ :=
  return r.ext.getState (← getEnv)

/-- Set the value for the proof being elaborated. -/
def ProofLocal.set (r : ProofLocal σ) (value : σ) : m Unit :=
  modifyEnv (r.ext.setState · value)

/-- Change the value for the proof being elaborated. -/
def ProofLocal.modify (r : ProofLocal σ) (f : σ → σ) : m Unit :=
  modifyEnv (r.ext.modifyState · f)

/-- The goal that the proof's first sentence met (`Scopes.trackSentence`). -/
initialize firstGoal : ProofLocal (Option MVarId) ← ProofLocal.register none

/-- The goal with which the proof being elaborated began, if a sentence of it has been met. Another proof's is gone. -/
def firstGoal? : MetaM (Option MetavarDecl) :=
  return (← firstGoal.get).bind (← getMCtx).findDecl?

end Arta
