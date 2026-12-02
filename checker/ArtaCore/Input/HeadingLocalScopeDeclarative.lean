import ArtaCore.Input.HeadingScopeDeclarative

/-! The checking module imports only this module. All later changes to the reader
therefore originate in the checking module itself. -/
namespace ArtaCore.Input.HeadingScope

theorem localScopePick : picked = picked := rfl
theorem localScopeNotation : pk = 0 := rfl
theorem localScopeSum : 1 ⋄₅ 2 = 3 := rfl
theorem localScopeDefault : (Dflt.val : Nat) = Dflt.val := rfl

end ArtaCore.Input.HeadingScope
