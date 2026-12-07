module
public import ArtaEngine.Core.Codec
public import ArtaEngine.Closer.Transport

public section
namespace ArtaEngine.Closer.Dispatch

/-- Send the sealed row request directly to the helper's input pipe. -/
def launchRows (argv : Array String) (request : Core.Codec.Encoded) : BaseIO (Transport × String) :=
  launchWithin Launch.rows.limits argv fun stdin => request.casesOn (motive := fun _ => IO Unit) fun chunks => chunks.forM stdin.write

end ArtaEngine.Closer.Dispatch
