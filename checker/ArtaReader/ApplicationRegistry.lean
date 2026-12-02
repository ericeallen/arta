import Lean

/-! Book-adopted interpretations of parenthesized application. Registration is inert;
only adoption adds an interpretation to the current section's alternatives. -/

namespace Arta.Application

open Lean

structure Convention where
  operation : Name
  wording : String
  deriving Inhabited

initialize registry : SimplePersistentEnvExtension Convention (Array Convention) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

initialize active : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun names name => if names.contains name then names else names.push name
    initial := #[]
  }

end Arta.Application
