import SourceBlocks
import ArtaModules.Probe
import ArtaModules.Provider

namespace DefinitionPrint.ModuleJobs
open Lean Meta ArtaModules

def blocks : MetaM (List Block) :=
  declarationBlocks "modules" [`ArtaModules] [
    ``checkPlans, ``recheckOwner, ``checkProvider, ``checkNegative, ``ProbeInventory.read]

end DefinitionPrint.ModuleJobs
