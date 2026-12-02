import ArtaCore.Input.CorpusFixtureControls
import ArtaCore.Input.ParserRun
import ArtaCore.Input.HeadingLocalScopeDeclarative

namespace ArtaCore.Input.HeadingScope
open Lean Meta Elab Term Command

run_cmd liftTermElabM do
  for name in [``localScopePick, ``localScopeNotation, ``localScopeSum, ``localScopeDefault] do
    requireExternalHeadingRefusal name

end ArtaCore.Input.HeadingScope
