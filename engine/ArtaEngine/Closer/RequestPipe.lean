module
public import ArtaEngine.Core.Codec
public import ArtaEngine.Closer.Transport

public section
/-! # Streaming request pipe for closer rows

Stream a sealed `Core.Codec.Encoded` closer request directly to the launcher's stdin pipe via
`Dispatch.launchWithin`, writing each encoded chunk in sequence without concatenating the full
payload in memory first.
-/
namespace ArtaEngine.Closer.Dispatch

/-- Send the sealed row request directly to the helper's input pipe. -/
def launchRows (argv : Array String) (request : Core.Codec.Encoded) : BaseIO (Transport × String) :=
  launchWithin Launch.rows.limits argv fun stdin => request.casesOn (motive := fun _ => IO Unit) fun chunks => chunks.forM stdin.write

end ArtaEngine.Closer.Dispatch
