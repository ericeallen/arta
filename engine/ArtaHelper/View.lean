import Lean.Environment

/-! # Worker-side book interface installation

Install a closer request's projected `Entry` records into the worker's host `Environment` via
`Environment.addDeclCore`: each `.symbol` enters as a bodyless safe axiom and each `.family` as a
safe mutual inductive (`isUnsafe := false`). -/
namespace ArtaHelper
open Lean

/-- One projected book unit received by a closer worker: an opaque symbol or an inductive family. -/
inductive Entry where
  | symbol (name : Name) (levels : List Name) (type : Expr)
  | family (levels : List Name) (parameters : Nat) (types : List InductiveType)
  deriving Inhabited, BEq

/-- True when `entry`'s symbol (or any type in an inductive family) is permitted by `allowed`. -/
def Entry.inSignature (allowed : NameSet) : Entry → Bool
  | .symbol n .. => allowed.contains n
  | .family _ _ members => members.any (allowed.contains ·.name)

/-- Add each `Entry` in order to `host` via `Environment.addDeclCore` (`maxHeartbeats = 0`). -/
def install (host : Environment) (entries : Array Entry) : Except String Environment :=
  entries.foldlM (init := host) fun env entry => do
    let decl : Declaration := match entry with
      | .symbol name levels type => .axiomDecl {name, levelParams := levels, type, isUnsafe := false}
      | .family levels parameters types => .inductDecl levels parameters types false
    (env.addDeclCore 0 0 decl none).mapError fun _ => "the book interface does not typecheck in the host"

end ArtaHelper
