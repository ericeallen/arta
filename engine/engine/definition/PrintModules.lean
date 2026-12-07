import SourceBlocks
import ArtaEngine.Modules.Subject
import ArtaEngine.Modules.Replacement
import ArtaEngine.Modules.Levels
import ArtaEngine.Modules.Components
import ArtaEngine.Modules.Chain

namespace DefinitionPrint.Modules
open Lean Meta ArtaEngine.Modules

def blocks : MetaM (List Block) :=
  declarationBlocks "modules" [`ArtaEngine.Modules] [
    ``Arta.CiteKey, ``Arta.Cited, ``Arta.CitedNotion, ``Manifest.read,
    ``Manifest.graph, ``shapeDisplayed, ``BookGraph.freshInterfaces,
    ``ChapterInterface.extract, ``agreementComponents, ``matchProviderLevels,
    ``DependencyReport.trace, ``BookRequirements.precedes, ``checkSubject, ``CheckedInterfaces.replaceOwner,
    ``ScopedLevel.read, ``ScopedLevel.instantiate, ``BookGraph.checkInterfaces,
    ``ShapingRows.read, ``ChapterShape.select, ``readEqualities, ``EqualityChain.claim, ``EqualityChain.previous]

end DefinitionPrint.Modules
