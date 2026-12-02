import ArtaCore.Input.HeadingProtocol

/-! Inspect the serialized entries of a book module without installing its
extensions, running its initializers, or evaluating a registered constant. -/
namespace ArtaCore.Input
open Lean Elab

/-- Exact identities of the pinned importers for theorem indexes, class and
notation metadata, and compiler data. A shared extension type does not identify
its decoder or tell whether its entries name reader code. -/
private def dataExtensions : NameSet := NameSet.ofList [
  `Arta.Application.registry, `Arta.ApplicationDomains.domainAttribute,
  `Arta.ApplicationDomains.registrations, `Arta.Cited.extension, `Arta.Definitions.nounExtension,
  `Arta.Identification.adoptionEquations, `Arta.Identification.instances,
  `Arta.Identification.propertyDefinitions, `Arta.InheritedStructures.registry,
  `Arta.Numbering.extension, `Arta.Numbering.generatedEquationsExtension,
  `Arta.Numbering.labelledExtension, `Arta.Phrases.firstWordExtension, `Arta.Phrases.phraseExtension,
  `Arta.Prerequisites.extension, `Arta.Prerequisites.libraries, `Arta.Prerequisites.setupDeclarations,
  `Arta.Spelling.infixSpellings, `Arta.Standing.structureInstanceExtension,
  `Arta.Structures.structureExtension, `Arta.defineByExtension, `Arta.junkConditionAttr,
  `Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt, `Lean.Compiler.LCNF.baseExt,
  `Lean.Compiler.LCNF.impureSigExt, `Lean.Compiler.LCNF.monoExt, `Lean.Compiler.LCNF.monoTypeExt,
  `Lean.Compiler.LCNF.specExtension, `Lean.Compiler.inlineAttrs, `Lean.Elab.Term.elabAsElim,
  `Lean.IR.declMapExt, `Lean.Linter.deprecatedAttr, `Lean.Linter.lintLogExt, `Lean.Meta.Grind.grindExt,
  `Lean.Meta.Match.Extension.extension, `Lean.Meta.coeExt, `Lean.Meta.completionBlackListExt,
  `Lean.Meta.congrKindsExt, `Lean.Meta.defaultInstanceExtension, `Lean.Meta.funIndInfoExt, `Lean.Meta.instanceExtension,
  `Lean.Meta.simpExtension, `Lean.auxRecExt, `Lean.backwardDefeqAttr, `Lean.classExtension,
  `Lean.declRangeExt, `Lean.defeqAttr, `Lean.deprecatedModuleExt, `Lean.docStringExt, `Lean.indirectModUseExt,
  `Lean.noConfusionExt, `Lean.noncomputableExt, `Lean.projectionFnInfoExt, `Lean.protectedExt,
  `eqnsAttribute, `reducibilityCore, `sineQueNon, `symbolFrequency,
  mkPrivateNameCore `Lean.AuxRecursor `Lean.sparseCasesOnExt,
  mkPrivateNameCore `Lean.Compiler.LCNF.MonoTypes `Lean.Compiler.LCNF.trivialStructureInfoExt,
  mkPrivateNameCore `Lean.Compiler.LCNF.Specialize `Lean.Compiler.LCNF.Specialize.specCacheExt,
  mkPrivateNameCore `Lean.Compiler.LCNF.ToImpureType `Lean.Compiler.LCNF.ctorLayoutExt,
  mkPrivateNameCore `Lean.Compiler.LCNF.ToImpureType `Lean.Compiler.LCNF.impureTrivialStructureInfoExt,
  mkPrivateNameCore `Lean.Compiler.LCNF.ToImpureType `Lean.Compiler.LCNF.impureTypeExt,
  mkPrivateNameCore `Lean.Compiler.MetaAttr `Lean.metaExt,
  mkPrivateNameCore `Lean.Compiler.ModPkgExt `Lean.modPkgExt,
  mkPrivateNameCore `Lean.DocString.Extension `Lean.moduleDocExt,
  mkPrivateNameCore `Lean.ExtraModUses `Lean.extraModUses,
  mkPrivateNameCore `Lean.Namespace `Lean.namespacesExt,
  mkPrivateNameCore `Lean.Structure `Lean.structureExt,
  mkPrivateNameCore `Lean.Util.CollectAxioms `Lean.exportedAxiomsExt]

/-- The pinned extension identity determines the representation written by
Lean. Keep global and scoped registrations alike. The parser also stores
non-executable token, kind and category declarations. -/
private unsafe def serializedRegistrations (mod ext : Name)
    (entries : Array EnvExtensionEntry) : IO (Array BookRegistration) := do
  if entries.isEmpty || dataExtensions.contains ext then return #[]
  if ext == Parser.parserExtension.ext.name then
    let values : Array (ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry) := unsafeCast entries
    return values.filterMap fun value =>
      let entry := match value with | .global e | .scoped _ e => e
      match entry with
      | .parser category decl _ => some ⟨.parser, category, decl⟩
      | _ => none
  let macroExt := macroAttribute.ext.ext.name
  let unexpanderExt := PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext.name
  let elaborators := #[Command.commandElabAttribute.ext.ext.name, Term.termElabAttribute.ext.ext.name,
    Tactic.tacticElabAttribute.ext.ext.name]
  if ext == macroExt || ext == unexpanderExt || elaborators.contains ext then
    let values : Array (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry) := unsafeCast entries
    return ← values.mapM fun value => do
      let entry := match value with | .global e | .scoped _ e => e
      if ext == macroExt then return ⟨.macroHandler, entry.key, entry.declName⟩
      if ext == unexpanderExt then return ⟨.unexpander, entry.key, entry.declName⟩
      throw <| IO.userError s!"registration {entry.declName} for {ext} from {mod} has no verified declarative origin"
  throw <| IO.userError s!"heading closure: cannot authenticate entries of extension {ext} from {mod}"

/-- Only inspect the arrays in their pinned olean or IR roles. No imported
state is initialized while deciding which defining modules must be replayed. -/
unsafe def compiledRegistrations (mod : Name)
    (groups : Array (Array System.FilePath)) : IO (Array BookRegistration) := do
  let mut checked := #[]
  for group in groups do
    for (data, _) in ← readModuleDataParts group do
      for (ext, entries) in data.entries do
        let registrations ← serializedRegistrations mod ext entries
        for entry in registrations do
          unless checked.contains entry do checked := checked.push entry
  return checked

end ArtaCore.Input
