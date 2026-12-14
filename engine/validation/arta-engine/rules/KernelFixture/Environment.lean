module
public import Lean.Environment
public import ArtaEngine.Core.Adapter
import all ArtaEngine.Core.Adapter
import all ArtaEngine.Core.Types
import FixtureView

public section
namespace KernelFixture
open ArtaEngine.Core

/-- These fixtures use declarations already checked in Lean's environment. -/
structure Environment where
  private mk ::
  native : Lean.Environment
  private base : Arena .declarations
  private foundation : Foundation

/-- An empty export is the base and the foundation: no declaration of the environment is admitted
as a foundation's. -/
def Environment.ofNative (native : Lean.Environment) : IO (Work Environment) := do
  let empty := r#"{"meta":{"format":{"version":"3.1.0"}}}"#
  let foundation ← FixtureKernel.foundation empty
  return do return {native, base := ← Arena.read .declarations 0 empty, foundation := ← foundation}

def signatureOf (headers : List Header) : Frozen :=
  {entries := .ofList (headers.map fun h => (h.name, h))}

/-- Formation and native insertion use the supplied signature with an empty declaration export. -/
def Environment.toKernel (env : Environment) (signature : Frozen) : Kernel :=
  Kernel.ofBase env.native signature env.base env.foundation

end KernelFixture
