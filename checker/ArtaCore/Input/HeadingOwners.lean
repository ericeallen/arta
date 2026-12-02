import Lean

namespace ArtaCore.Input.HeadingOwners
open Lean Elab

/-- The module whose registered handlers are allowed to declare this heading. -/
def declaringModule? (command : Syntax) : Option Name :=
  if command.isOfKind `Arta.Theorems.resultHeading then some `ArtaReader.Theorems
  else if command.isOfKind ``Parser.Command.declaration && command[1].isOfKind ``Parser.Command.theorem then
    some `Lean.Elab.Declaration
  else if command.isOfKind `«lemma» then some `Mathlib.Tactic.Lemma
  else none

/-- Even a handler that delegates to the usual one can affect the scope.
Every registration on the declaring kind must have the expected owner. -/
def exclusivelyOwned (reader : NameSet) (owner : Name) (handlers : List Name) : Bool :=
  reader.contains owner && !handlers.isEmpty && handlers.all (· == owner)

def registeredOwner (env : Environment) (name : Name) : Name :=
  ((env.getModuleIdxFor? name).map (fun i => env.header.moduleNames[i.toNat]!)).getD env.mainModule

def check (reader : NameSet) (env : Environment) (command : Syntax) : IO Unit := do
  let some owner := declaringModule? command
    | throw <| IO.userError "section variables: the declaring command is not a theorem heading"
  let kind := command.getKind
  let handlers := (Command.commandElabAttribute.getEntries env kind).map (·.declName) ++
    (macroAttribute.getEntries env kind).map (·.declName)
  unless exclusivelyOwned reader owner (handlers.map (registeredOwner env ·)) do
    throw <| IO.userError "the theorem's command is elaborated by library code that may change how its heading reads"

end ArtaCore.Input.HeadingOwners
