import ArtaCli.RenderDocument
import ArtaCore.Examples.ExtensionRun

/-! What `Published.lean` runs for one published proof: its check, and then the writing of the render
document that `replay_bundles.py` makes the proof's page from. The writer only presents a proof, so
the driver that checks a reader's own manuscript (`Manuscript.lean`) does not import it. -/
namespace ArtaCore.Examples
open Lean Elab Term
open ArtaCore.Input.Parser

/-- Write the document of an accepted proof, from the tree its check read. `env` is the environment
that tree was parsed in. -/
private def writeDocument (name : String) (env : Environment) (accepted : ParsedProof) : TermElabM Unit := do
  -- A manuscript is not a module of the book, so its document names the module of a source without one.
  let written ← ArtaCli.RenderDocument.ofCommand env accepted.source.toUTF8 "_stdin" "proof.arta.lean"
    accepted.syntaxTree (namespace? := some publishedNamespace.toString)
  match written with
  | .ok document =>
    IO.FS.writeFile s!".cache/prototype/examples/{name}/render-document.json" (toJson document).compress
  | .error error => throwError "{name}: the accepted proof has no render document: {error}"

/-- Check one published proof, then write its document. A refused proof throws in its check, so it
has none. -/
def publishExample (key : String) : TermElabM Unit := do
  let env ← getEnv
  writeDocument key env (← checkPublishedExample key)

end ArtaCore.Examples
