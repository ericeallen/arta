module

public section
namespace ArtaEngine.InputLimits

/-- Maximum payload of one JSON line, in UTF-8 bytes before the newline. -/
def lineBytes : Nat := 65536

/-- Maximum materialized term depth. Core.Codec records the native stack measurements. -/
def termDepth : Nat := 1024

end ArtaEngine.InputLimits
