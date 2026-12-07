module
public import ArtaEngine.Structural

public section
/-! Structural equality of kernel terms. Offline admission compares an installation's axiom
with the pinned foundation's record by it. -/
namespace ArtaEngine.Structural
open Lean

def Level.same : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => Level.same a b
  | .max a b, .max c d | .imax a b, .imax c d => Level.same a c && Level.same b d
  | .param p, .param q => p == q
  | .mvar _, _ | _, .mvar _ => false
  | _, _ => false

def Level.sameList : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => Level.same a b && Level.sameList as bs
  | _, _ => false

/-- Structural equality of kernel terms. Binder names never identify binders, so they are
ignored; binder kinds, constants, levels and literals must agree. Metadata, free variables and
metavariables are never equal to anything. -/
def Expr.same : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .sort u, .sort v => Level.same u v
  | .const c us, .const d vs => c == d && Level.sameList us vs
  | .app f a, .app g b => Expr.same f g && Expr.same a b
  | .lam _ t b bi, .lam _ u c bj | .forallE _ t b bi, .forallE _ u c bj =>
    bi == bj && Expr.same t u && Expr.same b c
  | .letE _ t v b _, .letE _ u w c _ => Expr.same t u && Expr.same v w && Expr.same b c
  | .lit (.natVal a), .lit (.natVal b) => a == b
  | .lit (.strVal a), .lit (.strVal b) => a == b
  | .proj s i e, .proj t j f => s == t && i == j && Expr.same e f
  | _, _ => false

end ArtaEngine.Structural
