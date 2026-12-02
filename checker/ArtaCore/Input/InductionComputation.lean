import ArtaCore.Input.InductionAnnotations

/-! Computational permissions for size induction. Selection is independent of
an arm proof. Original imported instance metadata, including priorities and
scoped namespaces, comes from immutable module extension entries; current
registrations cannot authorize a new instance or change its interpretation. -/
namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

/-- The frozen module collection is immutable. Indexing it once avoids a
linear module-name scan for every entry in an imported registry. -/
private def frozenInstanceModules : NameSet := NameSet.ofList importedInductionModules.toList

private def registration (entry : ScopedEnvExtension.Entry InstanceEntry) :
    Option Name × InstanceEntry :=
  match entry with
  | .global value => (none, value)
  | .scoped scope value => (some scope, value)

/-- Imported module entries retain the complete registration before author
input, even if a later attribute changes the extension's current state. -/
def importedInstanceRegistrations (environment : Environment) (name : Name) :
    Array (Option Name × InstanceEntry) := Id.run do
  let mut entries := #[]
  for (moduleName, index) in environment.header.moduleNames.zipIdx do
    if frozenInstanceModules.contains moduleName then
      for entry in instanceExtension.ext.getModuleEntries environment (show ModuleIdx from index) do
        let entry := registration entry
        if entry.2.globalName? == some name then entries := entries.push entry
  return entries

private def sameInstanceMetadata (first second : InstanceEntry) : Bool :=
  first.val == second.val && first.keys == second.keys && first.priority == second.priority &&
    first.globalName? == second.globalName? && first.synthOrder == second.synthOrder &&
    first.attrKind == second.attrKind

private def rejectLateInstanceRegistration (environment : Environment) (name : Name) : TermElabM Unit := do
  for entry in (instanceExtension.ext.getState environment).newEntries do
    if (registration entry).2.globalName? == some name then
      throwError "pilot size induction: selected instance has a late registration: {name}"
  for (moduleName, index) in environment.header.moduleNames.zipIdx do
    unless frozenInstanceModules.contains moduleName do
      for entry in instanceExtension.ext.getModuleEntries environment (show ModuleIdx from index) do
        if (registration entry).2.globalName? == some name then
          throwError "pilot size induction: selected instance registration is outside the frozen imports: {name}"
  let original := importedInstanceRegistrations environment name
  let state := instanceExtension.ext.getState environment
  for (scope, entries) in state.scopedEntries.map.toList do
    for entry in entries.toArray do
      if entry.globalName? == some name &&
          !original.any (fun previous => previous.1 == some scope && sameInstanceMetadata previous.2 entry) then
        throwError "pilot size induction: selected instance has a different scoped registration: {name}"

/-- A requested root is the fixed method or an instance registered by the
frozen imports with unchanged active priority, kind, keys and synthesis order. -/
def authenticateSizeRoots (environment : Environment) (roots : Signature) : TermElabM Unit := do
  for name in roots do
    unless name == ``sizeOf do
      unless importedInductionDeclaration environment name do
        throwError "pilot size induction: selected instance is outside the frozen imports: {name}"
      let original := importedInstanceRegistrations environment name
      unless !original.isEmpty do
        throwError "pilot size induction: selected constant has no frozen instance registration: {name}"
      rejectLateInstanceRegistration environment name
      let some active := (instanceExtension.getState environment).instanceNames.find? name
        | throwError "pilot size induction: selected instance is not active: {name}"
      unless original.any (fun entry => sameInstanceMetadata entry.2 active) do
        throwError "pilot size induction: selected instance metadata differs from the frozen imports: {name}"

private def frozenInstanceTable (environment : Environment) : Instances := Id.run do
  let state := instanceExtension.ext.getState environment
  let active := state.stateStack.head?.map (·.activeScopes) |>.getD {}
  let mut table : Instances := {}
  let mut scopes : ScopedEnvExtension.ScopedEntries InstanceEntry := {}
  for (moduleName, index) in environment.header.moduleNames.zipIdx do
    if frozenInstanceModules.contains moduleName then
      for entry in instanceExtension.ext.getModuleEntries environment (show ModuleIdx from index) do
        match entry with
        | .global value => table := addInstanceEntry table value
        | .scoped scope value => scopes := scopes.insert scope value
  -- Lean imports globals before activating a namespace's full scoped array.
  -- The active set does not preserve historical order between namespaces;
  -- if an equal-priority tie changes the selected dictionary, comparison with
  -- the live selection below refuses instead of granting a different reading.
  for scope in active do
    if let some entries := scopes.map.find? scope then
      for entry in entries do table := addInstanceEntry table entry
  return table

private def sizeApplication (environment : Environment) (telescope : Telescope) (value : Expr) :
    TermElabM Expr := withEnv environment <| (withTelescope telescope do
  let size ← mkAppM ``sizeOf #[value]
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars size).run' {}

/-- Size induction uses only methods and registered dictionaries already in this signature. -/
def checkSizeRoots (i : Interface) (signature roots : Signature) : TermElabM Unit := do
  for name in roots do
    unless signature.contains name && i.signature.contains name do
      throwError "pilot size induction: computation outside the frozen interface: {name}"
  authenticateSizeRoots i.ambient roots

structure SizeComputation where
  value : Expr
  roots : Signature

/-- Read the written input, then verify the selected method and instance against the same interface. -/
def readSizeComputation (context : Context) (source : String) (expression : Syntax)
    (inputSignature : Option Signature := none) :
    TermElabM SizeComputation := do
  authenticateFrozenReadings expression
  let input := { context with signature := inputSignature.getD context.signature }
  let value ← input.readWritten (.text (← inductionSourceText source expression)) (formulaRoot := some false) |>.run' {}
  let size ← sizeApplication context.interface.ambient context.telescope value
  let frozenEnvironment := instanceExtension.modifyState context.interface.ambient
    (fun _ => frozenInstanceTable context.interface.ambient)
  let frozen ← sizeApplication frozenEnvironment context.telescope value
  unless sameTerm size frozen do
    throwError "pilot size induction: instance selection differs from the frozen imported registrations"
  unless size.isAppOfArity ``sizeOf 3 do
    throwError "pilot size induction: computation is not the imported sizeOf method"
  let dictionary := size.getAppArgs[1]!
  let mut roots := ({} : Signature).insert ``sizeOf
  if dictionary.getAppFn.isConst then
    let name := dictionary.getAppFn.constName!
    unless !(importedInstanceRegistrations context.interface.ambient name).isEmpty do
      throwError "pilot size induction: selected dictionary has no frozen instance declaration: {name}"
  else unless dictionary.getAppFn.isFVar && context.telescope.contains dictionary.getAppFn.fvarId! do
    throwError "pilot size induction: dictionary is neither an original local instance nor a frozen global instance"
  for name in constants dictionary do
    if !(importedInstanceRegistrations context.interface.ambient name).isEmpty then
      roots := roots.insert name
    else unless context.signature.contains name do
      throwError "pilot size induction: dictionary constant is outside the computational interface: {name}"
  checkSizeRoots context.interface context.signature roots
  typed context.interface.ambient context.signature context.telescope size (mkConst ``Nat) |>.run' {}
  return { value := size, roots }

end ArtaCore.Input.Parser
