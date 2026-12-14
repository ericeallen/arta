module

/-!
# Input Size Limits

Shared size ceilings imported by `Core/Arena.lean`, `Core/Codec.lean`, `ArtaReader/Stream.lean`,
`ArtaReader/Scoped.lean` and `ArtaReader/Export.lean` for incoming JSON lines (`lineBytes`) and
decoded term depth (`termDepth`), which also caps the tree size of an export's universe levels. -/

public section
namespace ArtaEngine.InputLimits

/-- Maximum payload of one JSON line, in UTF-8 bytes before the newline. -/
def lineBytes : Nat := 65536

/-- Maximum materialized term depth, and the most nodes an export's universe level may have.
Core.Codec records the native stack measurements. -/
def termDepth : Nat := 1024

end ArtaEngine.InputLimits
