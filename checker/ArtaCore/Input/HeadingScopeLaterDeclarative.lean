import ArtaCore.Input.HeadingScopeDeclarative

/-! Fixture: a later module whose instance wins native resolution wherever it is
imported, as `scalarVectorSpace` does after `Corpus/Axler/Ch1B.lean`. -/
namespace ArtaCore.Input.HeadingScope

instance (priority := high) laterPick : Pick := ⟨1⟩

-- A later module makes a constant the closure declares an instance.
set_option warn.classDefReducibility false in
attribute [instance 1500] altPick

-- This module reads the same token with its own declarative notation.
notation (name := laterNumber) (priority := high) "pk" => (1 : Nat)

-- A later module makes an instance the closure declares a default instance.
attribute [default_instance] natDflt

-- A competing parser for the same token belongs to this later module.
infixl:72 (priority := high) " ⋄₅ " => Nat.mul

end ArtaCore.Input.HeadingScope
