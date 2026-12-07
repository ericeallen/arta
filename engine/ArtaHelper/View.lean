import Lean.Environment

/-! A worker record is either a bodyless symbol or a whole kernel inductive unit.
The worker checks each record in the environment extended by its predecessors. -/
namespace ArtaHelper
open Lean

inductive Entry where
  | symbol (name : Name) (levels : List Name) (type : Expr)
  | family (levels : List Name) (parameters : Nat) (types : List InductiveType)
  deriving Inhabited, BEq

def Entry.inSignature (allowed : NameSet) : Entry → Bool
  | .symbol n .. => allowed.contains n
  | .family _ _ members => members.any (allowed.contains ·.name)

def install (host : Environment) (entries : Array Entry) : Except String Environment :=
  entries.foldlM (init := host) fun env entry => do
    let decl : Declaration := match entry with
      | .symbol name levels type => .axiomDecl {name, levelParams := levels, type, isUnsafe := false}
      | .family levels parameters types => .inductDecl levels parameters types false
    (env.addDeclCore 0 0 decl none).mapError fun _ => "the book interface does not typecheck in the host"

end ArtaHelper
