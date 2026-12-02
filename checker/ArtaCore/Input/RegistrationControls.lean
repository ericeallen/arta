import ArtaCore.Input.CorpusFixtureControls
import HeadingScopeFixtures.Full
import ArtaCore.Input.HeadingScopeBase

/-! Handwritten and imported registrations in these arithmetic fixtures are outside the corpus. -/
open Lean Elab ArtaCore.Input

run_cmd Command.liftTermElabM do
  for name in [``HeadingScopeFixtures.baseTheorem, ``HeadingScopeFixtures.pkTheorem,
      ``ArtaCore.Input.HeadingScope.baseTheorem, ``ArtaCore.Input.HeadingScope.pkTheorem,
      ``HeadingScopeFixtures.fullArtaPick] do
    requireExternalHeadingRefusal name
