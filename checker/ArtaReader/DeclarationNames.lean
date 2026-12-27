import Lean

/-! Declaration identity shared by elaborators and proof readers. -/

namespace Arta.DeclarationNames

open Lean Elab

/-- Identifications depend on the proof validator, which itself reads headings.
Resolve that module's indexer when it is present in the declaring environment. -/
initialize identificationIndex : KeyedDeclsAttribute Command.CommandElab ←
  unsafe KeyedDeclsAttribute.init {
    name := `identification_index
    descr := "index a declared theorem that proves an identification"
    valueTypeName := ``Command.CommandElab
    evalKey := fun _ stx => do
      Attribute.Builtin.ensureNoArgs stx
      return `index
    onAdded := fun _ decl _ => do
      unless (← getEnv).mainModule == `ArtaReader.Identifications && decl == `Arta.Identification.indexInstances do
        throwError "the identification index belongs to ArtaReader.Identifications"
  }

/-- Index the original command after its declarations are available. -/
def indexIdentification (cmd : Syntax) : Command.CommandElabM Unit := do
  for index in identificationIndex.getValues (← getEnv) `index do index cmd

/-- Qualify the written name of a declaration that has not been elaborated yet, as Lean's
`mkDeclName` does before applying visibility. Notation and labelled statements need this name
while their declaration is being constructed, when no elaborator binding exists to inspect. -/
def qualify (currNamespace name : Name) : Name :=
  let view := extractMacroScopes name
  if (`_root_).isPrefixOf view.name then
    { view with name := view.name.replacePrefix `_root_ Name.anonymous }.review
  else currNamespace ++ name

/-- The constant `name` as a citation that reads as `name`, at the place of `ref`, fixed to that constant
whatever the book has under a like name. A formula that the reader writes takes `mkCIdent`, which no
variable can shadow. -/
def fixedTo (name : Name) (ref : Syntax := .missing) : Ident :=
  ⟨.ident (.fromRef ref) name.toString.toRawSubstring name [.decl name []]⟩

/-- The constant the elaborator attached to this declaration's name, including root
qualification, private names and macro scopes. With info trees disabled, use the constants'
recorded declaration ranges; quoted declarations are only syntax data. -/
def declarationName? (id : Syntax) : Command.CommandElabM (Option Name) := do
  let env ← getEnv
  let recorded := (← getInfoTrees).foldl (init := none) fun found tree =>
    tree.foldInfo (init := found) fun _ info found =>
      match info with
      | .ofTermInfo ti =>
        if ti.isBinder && (ti.stx == id ||
            (ti.stx.isOfKind ``Lean.Parser.Command.declId && ti.stx[0] == id)) then
          ti.expr.constName? <|> found else found
      | _ => found
  if let some name := recorded then
    if env.contains name then return some name
  let some range ← getDeclarationRange? id | return none
  let names := env.constants.map₂.toList.filterMap fun (name, _) =>
    if (declRangeExt.find? env name).any (·.selectionRange == range) then some name else none
  if let [name] := names then return some name
  -- A heading can generate several constants at one source range. Lean's own resolver
  -- distinguishes their identifiers, including private aliases and root qualification.
  for (name, fields) in ← resolveGlobalName id.getId do
    if fields.isEmpty && names.contains name then return some name
  return none

end Arta.DeclarationNames
