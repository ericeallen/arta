import ArtaCore.Syntax
namespace ArtaCore

/-- surplus tuple components belong to the last field. -/
def tupleFields (fieldCount : Nat) (parts : Array Argument) : Array Argument :=
  if fieldCount > 0 && parts.size > fieldCount then
    parts.extract 0 (fieldCount - 1) ++ #[.justification (.tuple (parts.extract (fieldCount - 1) parts.size))]
  else parts
end ArtaCore
