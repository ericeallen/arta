module
public import ArtaEngine.Core.Term

public section
/-! # Definitional bridges for equation readback

Build checked `Eq.mp` / `Eq.mpr` transport bridges (`Bridge`) when a projected equation's presented
type is definitionally equal to, but not structurally identical to, the original book equation's
type. `bridge` checks `original.sameKernel presented` (structural equality modulo binder hints)
first and returns `none` when they match; otherwise it checks `@Eq.refl original` against
`original = presented` via the caller's kernel callback. -/
namespace ArtaEngine.HelperProjection.EquationReadback
open Core
open Lean (Name)

/-- Apply a global constant at universe levels `ls` to closed arguments `args`. -/
private def applyGlobal {I : Frozen} {u : Nat} (name : Name) (ls : Array (Level u))
    (args : Array (Tm I u [])) : Work (Tm I u []) := do
  let head ← Tm.global name ls
  args.foldlM (init := head) fun f x => Tm.build (.app f x)

/-- A checked equality between the original and presented type in the real signature. -/
structure Bridge (I : Frozen) (u : Nat) where
  private mk ::
  original : Tm I u []
  presented : Tm I u []
  sort : Level u
  proof : Tm I u []

/-- Cast a term of type `b.original` to type `b.presented` via `Eq.mp`. -/
def Bridge.forward {I : Frozen} {u : Nat} (b : Bridge I u) (value : Tm I u []) : Work (Tm I u []) :=
  applyGlobal `Eq.mp #[b.sort] #[b.original, b.presented, b.proof, value]

/-- Cast a term of type `b.presented` back to type `b.original` via `Eq.mpr`. -/
def Bridge.backward {I : Frozen} {u : Nat} (b : Bridge I u) (value : Tm I u []) : Work (Tm I u []) :=
  applyGlobal `Eq.mpr #[b.sort] #[b.original, b.presented, b.proof, value]

/-- A named defining equation and its reflexivity proof prove the same proposition.
The kernel checks whether conversion reduces the transports in the presented header. -/
def bridge {I : Frozen} {u : Nat} (check : Tm I u [] → Tm I u [] → Work Unit)
    (sort : Level u) (original presented : Tm I u []) : Work (Option (Bridge I u)) := do
  if ← original.sameKernel presented then return none
  let carrier ← Tm.build (.sort sort)
  let proof ← applyGlobal `Eq.refl #[sort.succ] #[carrier, original]
  check (← applyGlobal `Eq #[sort.succ] #[carrier, original, presented]) proof
  return some ⟨original, presented, sort, proof⟩

end ArtaEngine.HelperProjection.EquationReadback
