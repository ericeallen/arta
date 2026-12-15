import ArtaReader
import ArtaReader.Almanac.LeanLibrary.Nat

-- The message guards check the linter's warnings verbatim.
set_option warningAsError false

namespace CitationLinterControls

class Extra where
  token : Nat

/--
warning: The instance assumption `[Extra]` does not contain free variables.
Instead of assuming it locally, please add a global instance with
`instance : Extra := ...`

Note: This linter can be disabled with `set_option linter.concreteInstances false`
-/
#guard_msgs in
theorem plain [Extra] : Extra.token = Extra.token := rfl

section

#guard_msgs in
Theorem identity (cited: Basics, Theorem 1)
  Let n ∈ ℕ.
  Then n = n.

variable [Extra]

/--
warning: The instance assumption `[Extra]` does not contain free variables.
Instead of assuming it locally, please add a global instance with
`instance : Extra := ...`

Note: This linter can be disabled with `set_option linter.concreteInstances false`
-/
#guard_msgs in
open Nat in
Theorem mixed
  Extra.token = Extra.token.
Proof
  By identity, Extra.token = Extra.token, as desired
    := identity Extra.token

#guard_msgs in
set_option linter.concreteInstances false in
Theorem silenced
  Extra.token = Extra.token.
Proof
  By identity, Extra.token = Extra.token, as desired
    := identity Extra.token

set_option linter.concreteInstances false

/--
warning: The instance assumption `[Extra]` does not contain free variables.
Instead of assuming it locally, please add a global instance with
`instance : Extra := ...`

Note: This linter can be disabled with `set_option linter.concreteInstances false`
-/
#guard_msgs in
set_option linter.concreteInstances true in
Theorem enabled
  Extra.token = Extra.token.
Proof
  By identity, Extra.token = Extra.token, as desired
    := identity Extra.token

end

end CitationLinterControls
