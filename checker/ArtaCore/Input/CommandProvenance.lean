import ArtaCore.Input.ModuleReplay
import ArtaCore.Input.HeadingProtocol
import ArtaCore.Input.HeadingOwners

/-! Match native command and macro dispatches against the verified reader and
the origins of declarative notations. An importing scope supplies its own
registration table, even for notation defined in a different chapter. -/
namespace ArtaCore.Input.ModuleReplay
open Lean Elab

/-- The owner must agree for both the parser and its sole macro. A second
registration matters even when it would decline this particular expansion. -/
def NotationOrigin.isActive (origin : NotationOrigin) (kindOwner : Name)
    (entries : List (Name × Name)) : Bool :=
  kindOwner == origin.moduleName && entries == [(origin.expander, origin.moduleName)]

private def handlers (env : Environment) (kind : Name) : List (Name × Name) :=
  (macroAttribute.getEntries env kind).map fun handler =>
    (handler.declName, HeadingOwners.registeredOwner env handler.declName)

/-- Verify the reader actually used by a command, including nested commands,
attribute callbacks and native macro expansions. Local notation first has to
reproduce in the current module. Imported notation carries that proof from
its own defining module. -/
def Replay.checkCommandReaders (replay : Replay) (readers : NameSet)
    (imported : Array NotationOrigin) (localOrigins : Array NotationOrigin := #[]) :
    HeadingReaderM (Array NotationOrigin) := do
  let mut generated := localOrigins
  for frame in replay.commands do
    let some tree := frame.info | continue
    let line := (replay.input.fileMap.toPosition (frame.command.getPos?.getD 0)).line
    let observed := tree.foldInfo (init := (#[] : Array (Option Name × Name × List (Name × Name)))) fun ctx info found =>
      match info with
      | .ofCommandInfo c =>
        let entries := (Command.commandElabAttribute.getEntries ctx.env c.stx.getKind).map fun handler =>
          (handler.declName, HeadingOwners.registeredOwner ctx.env handler.declName)
        found.push (none, c.stx.getKind, (c.elaborator, HeadingOwners.registeredOwner ctx.env c.elaborator) :: entries)
      | .ofMacroExpansionInfo m =>
        found.push (some (HeadingOwners.registeredOwner ctx.env m.stx.getKind),
          m.stx.getKind, handlers ctx.env m.stx.getKind)
      | _ => found
    for (kindOwner, kind, entries) in observed do
      if entries.all (fun (_, owner) => readers.contains owner) then continue
      let refuse := fun (name owner : Name) => IO.userError
        s!"{replay.input.fileName}:{line}: command {kind} runs {name} from {owner} outside the trusted reader"
      let some (name, owner) := entries.find? (fun (_, mod) => !readers.contains mod) | continue
      let some kindOwner := kindOwner | throwThe IO.Error (refuse name owner)
      let origin : NotationOrigin := ⟨owner, kind, name⟩
      unless origin.isActive kindOwner entries do throwThe IO.Error (refuse name owner)
      if owner == frame.before.env.mainModule then
        unless generated.contains origin do
          discard <| replay.verifyNotationOrigin kind name
          generated := generated.push origin
      else unless imported.contains origin do throwThe IO.Error (refuse name owner)
  return generated

/-- Check every executable entry discovered in the compiled module, including
an unused or scope-local notation. Return the pairs an importer can dispatch. -/
def Replay.verifiedExports (replay : Replay) (moduleName : Name) (entries : Array BookRegistration) :
    HeadingReaderM (Array NotationOrigin) := do
  let refuse (e : BookRegistration) := IO.userError
    s!"registration {e.handler} from {moduleName} has no verified declarative origin"
  let parsers := entries.filter (·.kind == .parser)
  let macros := entries.filter (·.kind == .macroHandler)
  let unexpanders := entries.filter (·.kind == .unexpander)
  let mut verified := #[]
  let mut used : NameSet := {}
  for p in parsers do
    let #[m] := macros.filter (·.key == p.handler) | throwThe IO.Error (refuse p)
    let related := unexpanders.filter (fun u => replay.isNotationAuxiliary p.handler m.handler u.handler)
    discard <| replay.verifyNotationOrigin p.handler m.handler (related.map (·.handler))
    used := related.foldl (fun s u => s.insert u.handler) (used.insert m.handler)
    verified := verified.push ⟨moduleName, p.handler, m.handler⟩
  for e in macros ++ unexpanders do
    unless used.contains e.handler do throwThe IO.Error (refuse e)
  return verified

end ArtaCore.Input.ModuleReplay
