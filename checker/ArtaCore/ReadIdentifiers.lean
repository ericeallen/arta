import ArtaCore.Syntax

/-! Check the identifiers Lean actually selected, including overloaded names.
Source identities distinguish a written result from an instance inserted by
native elaboration. This audit belongs to the record-free reading phase. -/
namespace ArtaCore
open Lean Meta Elab Term

private partial def sourceIdentifiers (source : Syntax) : Array Syntax :=
  if source.isIdent then
    -- Dot notation splits a source identifier into a receiver prefix and field
    -- names. Include each split that native name resolution may have used.
    (List.range source.getId.getNumParts).foldl (init := #[source]) fun names count =>
      names ++ (source.identComponents (some count)).toArray
  else
    source.getArgs.foldl (fun names child => names ++ sourceIdentifiers child) #[]

private def selectedName (ambient : Environment) (eliminators : Array Name) (sig : Signature) (stated : Bool)
    (name : Name) : ReadM Unit := do
  unless sig.contains name do throwError "raw: identifier outside current signature: {name}"
  if eliminators.contains name then
    throwError "raw: declared eliminator {name} cannot occur in a term"
  if stated then
    let some info := ambient.toKernelEnv.find? name
      | throwError "raw: unknown constant {name}"
    if ← withEnv ambient <| Meta.isProp info.type then
      throwError "stated: resolved term names a result: {name}"

private def identifierSyntax (source : Syntax) : Syntax :=
  if source.getKind == Parser.Term.identProjKind && source.getArgs.size == 1 then source[0]
  else source

private partial def auditTree (ambient : Environment) (eliminators : Array Name) (sig : Signature)
    (identifiers : Array Syntax) (stated : Bool) : InfoTree → ReadM Unit
  | .context _ tree => auditTree ambient eliminators sig identifiers stated tree
  | .node info children => do
    if let .ofTermInfo term := info then
      let source := identifierSyntax term.stx
      if !term.isBinder && source.isIdent && identifiers.any (·.eqWithInfo source) then
        if let .const name _ := (← instantiateMVars term.expr).consumeMData then
          selectedName ambient eliminators sig stated name
    for child in children do auditTree ambient eliminators sig identifiers stated child
  | .hole id => do
    if let some tree ← getInfoHoleIdAssignment? id then
      auditTree ambient eliminators sig identifiers stated tree

/-- Inspect only selected identifiers from the original source, using the
native elaborator's completed information trees. Synthesized instance names
have no matching source node and are audited by the instance checks instead. -/
def auditReadIdentifiers (ambient : Environment) (eliminators : Array Name) (sig : Signature) (original : Syntax)
    (stated : Bool) (trees : PersistentArray InfoTree) : ReadM Unit := do
  let identifiers := sourceIdentifiers original
  for tree in trees do auditTree ambient eliminators sig identifiers stated tree

/-- Original term information retains metavariable provenance even when native
binder construction has instantiated it out of the final expression. -/
partial def readInfoMVars (trees : PersistentArray InfoTree) : ReadM (Array MVarId) := do
  let mut ids := #[]
  for tree in trees do
    ids := ids ++ (← visit tree)
  return ids
where
  visit : InfoTree → ReadM (Array MVarId)
    | .context _ tree => visit tree
    | .node info children => do
      let mut ids := match info with
        | .ofTermInfo term => (term.expr.collectMVars {}).result
        | _ => #[]
      for child in children do ids := ids ++ (← visit child)
      return ids
    | .hole id => do
      if let some tree ← getInfoHoleIdAssignment? id then return ← visit tree
      return #[]

end ArtaCore
