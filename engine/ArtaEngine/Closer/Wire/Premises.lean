module
public import ArtaEngine.Closer.Frame
public import ArtaEngine.Core.Term

public section
/-! # Wire-ready closer premises

Represent the two closer call forms after projection into the worker signature `V`: either a
non-evident bracketed call carrying closed projected premise terms, or an `evident` call carrying
the target fact ordinal `h` and catalog ordinals `phi`.
-/
namespace ArtaEngine.Closer.Wire
open ArtaEngine.Core

/-- Projected call payload passed to `Wire.request` for encoding into `ARTA-Q2`. -/
inductive Premises (V : Frozen) (u : Nat) where
  | brackets (tag : {t : Tag // t ≠ .evident}) (terms : Array (Tm V u []))
  | evident (h : Nat) (phi : Array Nat)

end ArtaEngine.Closer.Wire
