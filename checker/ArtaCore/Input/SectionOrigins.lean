import ArtaCore.Input.ModuleReplay

/-! Relate the binders of a compiled theorem to the section variables that Lean
actually used in its declaration. Automatic implicits belong to the theorem's
own header. They have no entry in the section's binder syntax or UID table. -/
namespace ArtaCore.Input.ModuleReplay
open Lean Elab

structure StandingBinder where
  uid : Name
  name : Name
  /-- Index of the top-level command that introduced this UID. -/
  command : Nat
  /-- The domain over the preceding standing binders, in kernel order. -/
  domain : Expr

/-- Directly inside the compiler's body info, the telescope has already
been restricted by Lean's section-variable selection. Its fvar IDs are the
same ones that the native declaration header used. -/
private partial def bodyContexts (target : Name) (tree : InfoTree)
    (parent : Option ContextInfo := none) (inside := false) : Array LocalContext := Id.run do
  match tree with
  | .context c child => return bodyContexts target child (c.mergeIntoOuter? parent) inside
  | .hole _ => return #[]
  | .node info children =>
    if inside then
      if let .ofTermInfo t := info then return #[t.lctx]
      if let .ofTacticInfo t := info then
        if let some goal := t.goalsBefore.head?.bind t.mctxBefore.findDecl? then return #[goal.lctx]
    let entered := inside || (parent.bind (·.parentDecl?) == some target && (Term.getBodyInfo? info).isSome)
    return children.toArray.flatMap (bodyContexts target · parent entered)

private def scopeBinderRefs (scope : Command.Scope) : IO (Array (Name × Syntax)) := do
  let mut refs := #[]
  for decl in scope.varDecls do
    let binder := decl.raw
    if binder.isOfKind ``Parser.Term.instBinder then
      refs := refs.push (if binder[1].isNone then binder[1] else binder[1][0])
    else if #[``Parser.Term.explicitBinder, ``Parser.Term.implicitBinder, ``Parser.Term.strictImplicitBinder].contains binder.getKind then
      refs := refs ++ binder[1].getArgs
    else throw <| IO.userError s!"section variables: unknown binder {binder}"
  unless refs.size == scope.varUIds.size do
    throw <| IO.userError "section variables: the compiler's binder and UID tables differ"
  return scope.varUIds.zip refs

private def refersToBinder (stx ref : Syntax) : Bool :=
  stx == ref && stx.getHeadInfo == ref.getHeadInfo && stx.getTailPos? == ref.getTailPos?

private def introducedBy (replay : Replay) (before : Nat) (uid : Name) : IO Nat := do
  let commands := (replay.commands.extract 0 before).zipIdx.filterMap fun (c, index) =>
    if !c.before.scopes.head!.varUIds.contains uid && c.after.scopes.head!.varUIds.contains uid then some index else none
  let #[index] := commands | throw <| IO.userError s!"section variables: the origin of {uid} is ambiguous or missing"
  return index

/-- Match native fvars by their identities, associate them with the original
section binder syntax, and close the original header with those very fvars.
The resulting type must equal the complete compiled type, including every
universe level and binder annotation. -/
def Replay.standingBinders (replay : Replay) (target : Name) : IO (Array StandingBinder) := do
  let {index, ident := id, ..} ← replay.theoremCommand target
  let some frame := replay.commands[index]? | throw <| IO.userError s!"missing command for {target}"
  let some tree := frame.info | throw <| IO.userError s!"missing elaboration of {target}"
  let headers := tree.foldInfo (init := #[]) fun ci info found => Id.run do
    let .ofTermInfo t := info | return found
    if t.isBinder && t.expr.isFVar && t.stx.isOfKind ``Parser.Command.declId && refersToBinder t.stx[0] id then
      return found.push (ci, t.lctx, t.expr.fvarId!)
    return found
  let #[(ci, lctx, self)] := headers | throw <| IO.userError s!"section variables: no unique native header of {target}"
  let usedIn (body : LocalContext) := lctx.foldl (init := #[]) fun vars decl =>
    if decl.fvarId != self && body.contains decl.fvarId then vars.push decl.toExpr else vars
  let bodies := (bodyContexts target tree).map usedIn
  let some used := bodies[0]? | throw <| IO.userError s!"section variables: no native body telescope for {target}"
  unless bodies.all (· == used) do throw <| IO.userError s!"section variables: body telescopes disagree for {target}"
  let declared ← ci.runMetaM lctx <| instantiateMVars (lctx.mkForall used (lctx.get! self).type false)
  let some compiled := frame.after.env.find? target | throw <| IO.userError s!"missing compiled theorem {target}"
  unless declared.equal compiled.type do
    throw <| IO.userError s!"section variables: the native section telescope and header do not reproduce the type of {target}"
  let refs ← scopeBinderRefs frame.before.scopes.head!
  let mut result := #[]
  for (var, n) in used.zipIdx do
    let d := lctx.get! var.fvarId!
    let origins := tree.foldInfo (init := ({} : NameSet)) fun _ info found => Id.run do
      let .ofTermInfo t := info | return found
      unless t.isBinder && t.expr == var do return found
      return refs.foldl (init := found) fun candidates (uid, ref) =>
        if refersToBinder t.stx ref then candidates.insert uid else candidates
    let [uid] := origins.toList
      | throw <| IO.userError s!"section variable {d.userName} has no uniquely identified Throughout sentence"
    let origin ← introducedBy replay index uid
    let some introducing := replay.commands[origin]? | throw <| IO.userError s!"missing section command for {uid}"
    unless introducing.command.isOfKind `Arta.Standing.throughout do
      throw <| IO.userError s!"section variable {d.userName} has no read Throughout sentence"
    let domain ← ci.runMetaM lctx <| instantiateMVars (d.type.abstract (used.extract 0 n))
    result := result.push {uid, name := d.userName, command := origin, domain}
  return result

end ArtaCore.Input.ModuleReplay
