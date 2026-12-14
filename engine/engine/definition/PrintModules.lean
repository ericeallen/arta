import SourceBlocks
import ArtaEngine.Modules.Subject
import ArtaEngine.Modules.Replacement
import ArtaEngine.Modules.Levels
import ArtaEngine.Modules.Components
import ArtaEngine.Modules.Chain

/-! # Definition printer for the book and module layer

Emit the `ArtaEngine.Modules` source blocks covering manifests, book graphs, chapter shaping,
canonical interfaces, level matching, agreement components, dependency ordering, replacement,
subject checks, and equality chains; `engine/definition/sections.py` combines these blocks with
`PrintModuleJobs` into the `modules` Definition page.
-/
namespace DefinitionPrint.Modules
open Lean Meta ArtaEngine.Modules

/-- Collect transitive `ArtaEngine.Modules` source blocks from the 22 listed roots, tagged for
`"modules"`. -/
def blocks : MetaM (List Block) :=
  declarationBlocks "modules" [`ArtaEngine.Modules] [
    ``Arta.CiteKey, ``Arta.Cited, ``Arta.CitedNotion, ``Manifest.read,
    ``Manifest.graph, ``shapeDisplayed, ``BookGraph.freshInterfaces,
    ``ChapterInterface.extract, ``agreementComponents, ``matchProviderLevels,
    ``DependencyReport.trace, ``BookRequirements.precedes, ``checkSubject, ``CheckedInterfaces.replaceOwner,
    ``ScopedLevel.read, ``ScopedLevel.instantiate, ``BookGraph.checkInterfaces,
    ``ShapingRows.read, ``ChapterShape.select, ``readEqualities, ``EqualityChain.claim, ``EqualityChain.previous]

end DefinitionPrint.Modules
