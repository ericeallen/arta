import ArtaCore.Host

/-! Untrusted artifact preparation. Tactics can introduce auxiliary declarations.
Inline only declarations absent from the original interface, then let the
independent checker reject any remaining unknown name or ill-typed output. -/
namespace ArtaCore.Input
open Lean

partial def inlineNewDeclarations (original generated : Environment) (e : Expr)
    (expanding : NameSet := {}) : Except String Expr := do
  let recur := fun term => inlineNewDeclarations original generated term expanding
  match e with
  | .const name levels =>
    if (original.toKernelEnv.find? name).isSome then return e
    if expanding.contains name then throw s!"cyclic generated declaration {name}"
    let some ci := generated.toKernelEnv.find? name | throw s!"unknown generated declaration {name}"
    let some value := ci.value? (allowOpaque := true)
      | throw s!"generated declaration has no value: {name}"
    let body := value.instantiateLevelParams ci.levelParams levels
    inlineNewDeclarations original generated body (expanding.insert name)
  | .app f a => return .app (← recur f) (← recur a)
  | .lam n a b i => return .lam n (← recur a) (← recur b) i
  | .forallE n a b i => return .forallE n (← recur a) (← recur b) i
  | .letE n a v b d => return .letE n (← recur a) (← recur v) (← recur b) d
  | .mdata m b => return .mdata m (← recur b)
  | .proj n k b => return .proj n k (← recur b)
  | _ => return e

end ArtaCore.Input
