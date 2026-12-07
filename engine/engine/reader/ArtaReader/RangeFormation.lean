module
public import ArtaReader.World
public import ArtaReader.Canonical

public section
namespace ArtaReader
open Lean

/-- Only this arithmetic is interpreted in ℤ at endpoint positions. -/
inductive Endpoint (Γ : Binders) where
  | coordinate (i : DataRef Γ)
  | numeral (n : Nat)
  | add (left right : Endpoint Γ)
  | sub (left right : Endpoint Γ)
  | mul (left right : Endpoint Γ)
  deriving DecidableEq

/-- Form the scoped endpoint and evaluate its closed arithmetic in the same
pass. The tree still determines which open-range shortcut applies. -/
structure Endpoint.Reading (Γ : Binders) where
  private mk ::
  tree : Endpoint Γ
  closed : Option Int

namespace Endpoint.Reading

def coordinate (i : DataRef Γ) : Reading Γ := ⟨.coordinate i, none⟩
def numeral (n : Nat) : Reading Γ := ⟨.numeral n, some n⟩
def add (x y : Reading Γ) : Reading Γ := ⟨.add x.tree y.tree, (· + ·) <$> x.closed <*> y.closed⟩
def sub (x y : Reading Γ) : Reading Γ := ⟨.sub x.tree y.tree, (· - ·) <$> x.closed <*> y.closed⟩
def mul (x y : Reading Γ) : Reading Γ := ⟨.mul x.tree y.tree, (· * ·) <$> x.closed <*> y.closed⟩

end Endpoint.Reading

def Endpoint.closedOver [Add α] [Sub α] [Mul α] (literal : Nat → α) : Endpoint Γ → Option α
  | .coordinate _ => none
  | .numeral n => some (literal n)
  | .add x y => return (← x.closedOver literal) + (← y.closedOver literal)
  | .sub x y => return (← x.closedOver literal) - (← y.closedOver literal)
  | .mul x y => return (← x.closedOver literal) * (← y.closedOver literal)

def Endpoint.closed (e : Endpoint Γ) : Option Int := e.closedOver Int.ofNat

def Endpoint.reading (e : Endpoint Γ) : Endpoint.Reading Γ := ⟨e, e.closed⟩

structure Range.ClosedBounds where
  origin : Nat
  upper : Int
  deriving BEq, Repr

/-- Only closed endpoints have a verdict before the shared interval builder is available.
A negative literal origin is invalid even when the upper endpoint is open. -/
def Range.closedBounds (lower upper : Endpoint.Reading Γ) : Canonical.Check ClosedBounds := do
  let openRange := Canonical.Error.noVerdict "open interval requires the shared range-formation rule"
  let some origin := lower.closed | throw openRange
  if origin < 0 then throw (.refused s!"negative range origin {origin}")
  let some top := upper.closed | throw openRange
  return ⟨origin.toNat, top⟩

def Range.bounds (lower upper : Endpoint Γ) : Canonical.Check ClosedBounds :=
  closedBounds lower.reading upper.reading

def Context.intLiteral (c : Context Γ) : Int → Read (Term Γ)
  | .ofNat n => do c.call `Int.ofNat [] #[← c.natNumeral n]
  | .negSucc n => do c.call `Int.negSucc [] #[← c.natNumeral n]

def Range.ClosedBounds.domain (c : Context Γ) (bounds : ClosedBounds) : Read (Term Γ) := do
  c.call rangeIndexName [] #[← c.natNumeral bounds.origin, ← c.natNumeral (bounds.upper + 1 - bounds.origin).toNat]

def Range.ClosedBounds.arguments (c : Context Γ) (bounds : ClosedBounds) : Read (Term Γ × (Fin 2 → Term Γ)) := do
  let domain ← bounds.domain c
  let lower ← c.intLiteral bounds.origin
  let upper ← c.intLiteral bounds.upper
  return (domain, fun i => if i.val == 0 then lower else upper)

end ArtaReader
