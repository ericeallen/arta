import ArtaCore.Syntax
import ArtaCore.Input.HeadingSyntax

/-! Requests a theorem reader can answer without exposing its environment or
running a callback supplied by the caller. -/
namespace ArtaCore.Input
open Lean

open scoped HeadingWire

private structure ReaderEliminator where
  name : Name
  cases : Array (Name × Nat)
  positions : Array Nat
  hasMajor : Bool
  scopesHypotheses : Bool
  deriving Inhabited, ToJson, FromJson

/-- The fixed interface contains names and rule declarations. The child
supplies its own environment and the implementation of its stated-text check. -/
structure HeadingInterface where
  private mk ::
  private signature : Array Name
  private base : Array Name
  private results : Array Name
  private rawKinds : Array Name
  private closers : Array (Name × Array Name)
  private eliminators : Array ReaderEliminator
  private equations : Array (Name × Array Name)
  deriving Inhabited, ToJson, FromJson

def HeadingInterface.ofInterface (i : Interface) : HeadingInterface :=
  ⟨i.signature.toList.toArray, i.base.toList.toArray, i.results.toList.toArray,
   i.rawKinds.toList.toArray, i.closers.map (fun c => (c.name, c.theory)),
   i.eliminators.map (fun e => ⟨e.name, e.cases, e.positions, e.hasMajor, e.scopesHypotheses⟩), i.equations⟩

def HeadingInterface.inEnvironment (i : HeadingInterface) (env : Environment) : Interface := {
  ambient := env
  signature := NameSet.ofList i.signature.toList
  base := NameSet.ofList i.base.toList
  results := NameSet.ofList i.results.toList
  rawKinds := NameSet.ofList i.rawKinds.toList
  closers := i.closers.map (fun (name, theory) => {name, theory})
  eliminators := i.eliminators.map fun e => {
    name := e.name, cases := e.cases, positions := e.positions
    hasMajor := e.hasMajor, scopesHypotheses := e.scopesHypotheses }
  equations := i.equations }

structure StandingName where
  uid : Name
  name : Name
  index : Nat
  phrase : Option (List String)
  deriving Inhabited, ToJson, FromJson

inductive NameReading where
  | declaration (name : Name)
  | nameOfType (spelling expected : Name)
  | nameApplication (spelling : Name)
  | sectionVariableCount
  | termKinds (source : String)
  | boolOption (name : Name)
  deriving Inhabited, ToJson, FromJson

/-- The fields of a frozen introduction rule used to identify a proof part. -/
structure PartRule where
  rule : Name
  words : List String
  premise : Nat
  deriving Inhabited, ToJson, FromJson

inductive HeadingQuery where
  | declaration
  | standing
  | name (reading : NameReading)
  | parsePrefix (source : String)
  | verify (source : String) (completeCommand : Bool) (binderCount : Nat) (interface : HeadingInterface)
  | parts (source : String) (descriptors : Array String) (binderCount : Nat) (interface : HeadingInterface)
  deriving Inhabited, ToJson, FromJson

/-- An executable parser, expander or pretty-printer named by compiled data. -/
inductive RegistrationKind where
  | parser | macroHandler | unexpander
  deriving Inhabited, BEq, ToJson, FromJson

structure BookRegistration where
  kind : RegistrationKind
  key : Name
  handler : Name
  deriving Inhabited, BEq, ToJson, FromJson

structure ModuleReplay.NotationOrigin where
  moduleName : Name
  kind : Name
  expander : Name
  deriving Inhabited, BEq, ToJson, FromJson

structure ModuleReadingInput where
  setup : ModuleSetup
  fileName : String
  source : String
  olean : System.FilePath
  readers : Array Name
  importedNotations : Array ModuleReplay.NotationOrigin
  registrations : Array BookRegistration
  layouts : Json
  partRules : Array PartRule
  deriving FromJson, ToJson

structure HeadingRequest where
  target : Name
  query : HeadingQuery
  deriving Inhabited, ToJson, FromJson

/-- The theorem body uses each name written in its heading, even when the
compiled theorem chose a different name for that parameter. -/
def nameHeadingBinders (ctx : Telescope) (binders : Array Expr) (names : Array Name) : Telescope := Id.run do
  let mut result := ctx
  for x in binders, name in names do
    let frozen := (ctx.get! x.fvarId!).userName.eraseMacroScopes
    let name := if !name.hasMacroScopes then name else if frozen.isInaccessibleUserName then frozen else frozen.appendAfter "✝"
    result := result.setUserName x.fvarId! name
  return result

namespace Parser

structure PartPlan where
  names : Array String
  aliases : Array (Array String)
  formulas : Array String
  groups : Array (Array Nat)
  groupFormulas : Array String
  aggregate : String
  aggregateBinders : Option (Array Name) := none
  restatedWitness : Bool := false
  bridge : String
  deriving Inhabited, ToJson, FromJson

end Parser
end ArtaCore.Input
