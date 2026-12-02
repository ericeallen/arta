import ArtaCore.Input.CommandProvenance

/-! Ownership is tested as registration data. No handler from the simulated
book is installed or executed. -/
namespace ArtaCore.Input.HeadingOwners
open Lean

run_cmd do
  let readers := NameSet.ofList [`Lean.Elab.Declaration, `Mathlib.Tactic.Lemma, `ArtaReader.Theorems]
  for owner in readers.toList do
    unless exclusivelyOwned readers owner [owner] do throwError "the declaring module was refused: {owner}"
    for entries in [[], [`Book], [owner, `Book], [`Book, owner]] do
      if exclusivelyOwned readers owner entries then throwError "an unowned registration was accepted: {entries}"
  if exclusivelyOwned readers `Book [`Book] then throwError "a book was treated as a reader module"
  logInfo "Three declaring modules accepted their own handlers. All thirteen incomplete or unowned tables were refused."

run_cmd do
  let origin : ModuleReplay.NotationOrigin := ⟨`Book.Geometry, `Book.termInner, `Book.expandInner⟩
  let entry := (origin.expander, origin.moduleName)
  unless origin.isActive origin.moduleName [entry] do throwError "missing sole generated expander"
  for handlers in [[], [entry, entry], [entry, (`Book.other, origin.moduleName)],
      [(origin.expander, `Other)], [(`Other.macro, `Other), entry]] do
    if origin.isActive origin.moduleName handlers then throwError "unexpected expander: {handlers}"
  if origin.isActive `Other [entry] then throwError "unexpected parser owner"

end ArtaCore.Input.HeadingOwners
