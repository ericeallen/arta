import ArtaCore.Syntax

namespace ArtaCore.Input.Parser
open Lean

/-- Report which surface rule would read a form beyond the indexed grammar. -/
def outsidePrototype (row form : String) : MessageData :=
  .tagged `arta.unsupported m!"outside the indexed grammar: {form} ({row})"

/-- Enter one writable sentence binder in its lexical scope. Formula binders are
handled by the host reader and generated labels have no writable spelling. -/
def enterSentenceBinder (scope : NameSet) (ref : Syntax) (name : Name)
    (inductionHypothesis := false) : Elab.Term.TermElabM NameSet := do
  if name.hasMacroScopes || name.isInaccessibleUserName || !(name matches .str ..) then return scope
  if scope.contains name then
    if inductionHypothesis then
      throwErrorAt ref "this arm would name its induction hypothesis `{name}`, but the earlier binder `{name}` is still in scope"
    throwErrorAt ref "the earlier binder `{name}` is still in scope; choose a new name"
  return scope.insert name

def telescopeNames (ctx : Telescope) : NameSet :=
  ctx.foldl (init := {}) fun names d => names.insert d.userName

end ArtaCore.Input.Parser
