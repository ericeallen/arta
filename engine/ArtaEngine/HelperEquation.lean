module
public import ArtaEngine.Core.Term

public section
/-! # Book defining equations for helper projection

Construct a book definition `d`'s whole-value defining equation `∀ H, d H = b` and its reflexivity
proof `fun H => Eq.refl (d H)` in `ArtaEngine.Core` terms (`definingEquation`), preserving source
binder names and visibility so opaque worker symbols (`Arta.Book.*`) can still be rewritten
explicitly. -/
namespace ArtaEngine.HelperProjection
open Core

/-- The statement and reflexivity proof of a book definition's whole-value equation. -/
structure DefiningEquation (I : Frozen) (u : Nat) where
  statement : Tm I u []
  proof : Tm I u []

/-- Intermediate telescope state while opening `holes` from the definition's type and value. -/
private structure OpenEquation (I : Frozen) (u : Nat) where
  scope : Scope
  ctx : Ctx I u scope
  type : Tm I u scope
  lhs : Tm I u scope
  rhs : Tm I u scope

/-- Build `@Eq.refl.{sort} type lhs` in the current open scope. -/
private def reflexivity {I : Frozen} {u : Nat} {s : Scope} (sort : Level u)
    (type lhs : Tm I u s) : Work (Tm I u s) := do
  Tm.build (.app (← Tm.build (.app (← Tm.global `Eq.refl #[sort]) type)) lhs)

/-- For d : Π H, A with value λ H, b, equate d H to b at the whole remaining
type A. The shaper supplies the classes of H and the universe of A. Opening
the type's own binders retains their names and visibility in both terms. -/
def definingEquation {I : Frozen} (owner : Global I)
    (formation : ∀ {s}, (ctx : Ctx I owner.header.arity s) → Formation ctx)
    (type value : Tm I owner.header.arity []) (holes : Array (Class owner.header.arity))
    (sort : Level owner.header.arity) : Work (DefiningEquation I owner.header.arity) := Work.ofEngine do
  unless owner.header.kind == .definition && (owner.header.origin matches .book ..) do
    Work.engineFault s!"expected a book definition at {owner.header.name}"
  Work.spend owner.header.arity
  let head ← Tm.build (.const owner (.ofFn .param))
  let start : OpenEquation I owner.header.arity := ⟨[], ← Ctx.empty, type, head, value⟩
  let eqn ← Work.forArray holes start fun cls eqn => do
    unless (← eqn.type.view) matches .bind .pi .. do
      Work.engineFault s!"module parameters exceed the telescope of {owner.header.name}"
    eqn.ctx.openBinder (formation eqn.ctx) eqn.type cls fun binder ctx body => do
      let arg ← Tm.build (.var (.here (x := binder)))
      let lhs ← Tm.build (.app (← eqn.lhs.weaken binder) arg)
      let rhs ← eqn.rhs.weaken binder
      let rhs ← match ← rhs.view with
        | .bind .lam _ _ _ result => result.instantiate arg
        | _ => Tm.build (.app rhs arg)
      return .yield ⟨binder :: eqn.scope, ctx, body, lhs, rhs⟩
  let eqAtType ← Tm.build (.app (← Tm.global `Eq #[sort]) eqn.type)
  let statement ← Tm.build (.app (← Tm.build (.app eqAtType eqn.lhs)) eqn.rhs)
  return ⟨← eqn.ctx.close .type statement, ← eqn.ctx.close .value (← reflexivity sort eqn.type eqn.lhs)⟩

end ArtaEngine.HelperProjection
