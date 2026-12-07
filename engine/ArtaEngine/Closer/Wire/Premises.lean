module
public import ArtaEngine.Closer.Frame
public import ArtaEngine.Core.Term

public section
namespace ArtaEngine.Closer.Wire
open ArtaEngine.Core

inductive Premises (V : Frozen) (u : Nat) where
  | brackets (tag : {t : Tag // t ≠ .evident}) (terms : Array (Tm V u []))
  | evident (h : Nat) (phi : Array Nat)

end ArtaEngine.Closer.Wire
