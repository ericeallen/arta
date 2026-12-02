import ArtaCore.Input.CorpusFixtureControls
import ArtaCore.Input.ParserRun
import HeadingScopeFixtures.FullDeclarative
import Corpus.Axler.Ch6B

/-! Read each heading on its own side of an instance change, a notation change and a scoped open. -/
namespace ArtaCore.Input.DeclarationContextControls
open Lean Meta Elab Term Command

run_cmd liftTermElabM do
  for name in [``HeadingScopeFixtures.altTheorem, ``HeadingScopeFixtures.baseTheorem, ``HeadingScopeFixtures.lateTheorem,
      ``HeadingScopeFixtures.oneEarly, ``HeadingScopeFixtures.pkTheorem, ``HeadingScopeFixtures.withoutDriverOpen,
      ``HeadingScopeFixtures.withLibraryOpen, ``HeadingScopeFixtures.fullArtaPick] do
    requireExternalHeadingRefusal name
  let name := ``Corpus.Axler.norm_coe_ne_zero
  let failure ← try discard <| Parser.theoremClosure name; pure none
    catch error => pure (some (← error.toMessageData.toString))
  unless failure.any (·.contains "the theorem's command is elaborated by library code") do
    throwError "{name} should be refused at its native declaration, got {failure}"
  logInfo m!"NATIVE_REFUSED/{name}"

  let env ← getEnv
  for chapter in [`Corpus.Axler.Ch6A, `Corpus.Axler.Ch6B] do
    let some idx := env.getModuleIdx? chapter | throwError "missing {chapter}"
    let entries := Arta.Identification.adoptionEquations.getModuleEntries env idx
    let adoptions := entries.filter (·.instanceTheorem == ``Corpus.Axler.Identifications.realScalar)
    if adoptions.isEmpty then throwError "{chapter} lost the real scalar identification"
    logInfo m!"ADOPTION/{chapter}: {adoptions.size} real scalar equations"

end ArtaCore.Input.DeclarationContextControls
