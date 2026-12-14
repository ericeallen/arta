import SourceBlocks
import ArtaModules.Probe
import ArtaModules.Provider

/-! # Definition printer for modular worker jobs

Emit the `ArtaModules` source blocks (`checkPlans`, `recheckOwner`, `checkProvider`,
`checkNegative`, `ProbeInventory.read`, and their transitive dependencies) compiled under the
pinned Lean 4.35.0 modular toolchain; `engine/definition/sections.py` combines these blocks with
`PrintModules` into the single `modules` Definition page.
-/
namespace DefinitionPrint.ModuleJobs
open Lean Meta ArtaModules

/-- Collect transitive `ArtaModules` source blocks from the five listed worker roots, tagged for
`"modules"`. -/
def blocks : MetaM (List Block) :=
  declarationBlocks "modules" [`ArtaModules] [
    ``checkPlans, ``recheckOwner, ``checkProvider, ``checkNegative, ``ProbeInventory.read]

end DefinitionPrint.ModuleJobs
