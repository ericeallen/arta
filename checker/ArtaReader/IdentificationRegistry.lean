import Lean
import ArtaReader.Libraries

/-!
# Identification declarations and their adoption evidence

Definitions determine identification relations. Adoption specializes their clauses with a
ArtaReader theorem proving the relation. Active equations are section-local; persistent records
let the reader and certificate recover the instance theorem actually used by a proof.
-/

namespace Arta.Identification

open Lean

/-- A property definition written under a ArtaReader heading. -/
initialize propertyDefinitions : TagDeclarationExtension ← mkTagDeclarationExtension

/-- The clauses of an identification relation, including its checked injectivity implication. -/
structure Relation where
  name : Name
  mapPosition : Nat
  clauses : Array Name
  injective : Name
  deriving Inhabited

initialize relations : SimplePersistentEnvExtension Relation (NameMap Relation) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun found relation => found.insert relation.name relation
    addImportedFn := fun modules => modules.foldl (init := {}) fun found entries =>
      entries.foldl (fun found relation => found.insert relation.name relation) found }

/-- Generic consequences of operation preservation; never an identification-specific list. -/
initialize derivations : TagAttribute ←
  registerTagAttribute `identification_derivation
    "derive an identification equation from the map and its proved clauses"

initialize instances : SimplePersistentEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun found (relation, theoremName) =>
      found.insert relation ((found.find? relation).getD #[] |>.push theoremName)
    addImportedFn := fun modules => modules.foldl (init := {}) fun found entries =>
      entries.foldl (fun found (relation, theoremName) =>
        found.insert relation ((found.find? relation).getD #[] |>.push theoremName)) found }

/-- The book's own adoption statement for one preservation equation. -/
structure Adoption where
  convention : Name
  declaration : Name
  instanceTheorem : Name
  /-- Unique section-variable ids fixed by this adoption, in the map's parameter order. -/
  parameters : Array Name := #[]
  /-- The sentence's own words, after `Throughout, we think of`. The theorem may be polymorphic, and
  each adoption of it says at which instance. -/
  wording : String
  module : Name
  deriving Inhabited

initialize adoptionEquations : SimplePersistentEnvExtension Adoption (NameMap Adoption) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun found adoption => found.insert adoption.declaration adoption
    addImportedFn := fun modules => modules.foldl (init := {}) fun found entries =>
      entries.foldl (fun found adoption => found.insert adoption.declaration adoption) found
  }

/-- The identification equations adopted in the current section or book scope. -/
initialize active : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun found name => if found.contains name then found else found.push name
    initial := #[]
  }

/-- One adoption in force in the current scope, whether or not its relation gives any equation. -/
structure ScopedAdoption where
  convention : Name
  /-- As in `Adoption.parameters`. -/
  parameters : Array Name
  /-- What was adopted, closed over those variables: the theorem may be polymorphic, and the name
  alone does not say at which instance. -/
  statement : Expr
  deriving Inhabited

/-- The adoptions in force in the current section or book scope. -/
initialize adoptedInScope : SimpleScopedEnvExtension ScopedAdoption (Array ScopedAdoption) ←
  registerSimpleScopedEnvExtension {
    addEntry := Array.push
    initial := #[]
  }

def adoptionFor? (env : Environment) (declaration : Name) : Option Adoption :=
  (adoptionEquations.getState env).find? declaration

/-- The sentence that generated `declaration`, if it is an adoption's equation, without its
period: `Throughout, we think of ℚ as an ordered subfield of ℝ`. An adoption's equations are internal
declarations with hygienic names, so a report names them by the sentence the reader wrote. -/
def adoptionSentence? (env : Environment) (declaration : Name) : Option String := do
  let adoption ← adoptionFor? env declaration
  return s!"Throughout, we think of {adoption.wording}"

/-- How a report names `declaration`: an adoption's equation by its sentence
(`adoptionSentence?`), any other declaration by its name. -/
def reportedName (env : Environment) (declaration : Name) : String :=
  (adoptionSentence? env declaration).getD (privateToUserName declaration).toString

/-- What a report says of the adoption equations `declarations`: each instance theorem and the
wording it was adopted at, once each. One theorem can be adopted at several instances across
sections, so the theorem's name does not say which of them a proof used. -/
def adoptionDescriptions (env : Environment) (declarations : NameSet) : List String :=
  let described := declarations.toArray.filterMap fun declaration =>
    (adoptionFor? env declaration).map fun adoption =>
      s!"{adoption.convention} ({adoption.wording})"
  (described.qsort (· < ·)).toList.eraseDups

/-- The adoption equations the actual proof uses, including through book helpers and imported book
or chunk results. Stop at an adoption statement: its library proof is backing for the convention,
not another use by the book. Unrelated library proof bodies are never searched. -/
partial def usedAdoptionEquations (env : Environment) (proof : Expr) : Array Name := Id.run do
  let adoptions := adoptionEquations.getState env
  if adoptions.isEmpty then return #[]
  let libraries := Prerequisites.libraries.getState env
  let follows (name : Name) : Bool :=
    match env.getModuleIdxFor? name with
    | none => true
    | some index => name.isInternalDetail ||
        libraries.contains env.header.moduleNames[index.toNat]!
  let rec visit (pending : List Name) (seen found : NameSet) : NameSet :=
    match pending with
    | [] => found
    | name :: rest =>
      if seen.contains name then visit rest seen found
      else
        let seen := seen.insert name
        match adoptions.find? name with
        | some adoption => visit rest seen (found.insert adoption.declaration)
        | none =>
          let inner := if follows name then
            ((env.find? name).bind (·.value? (allowOpaque := true))).map
              (·.getUsedConstants.toList) |>.getD []
            else []
          visit (inner ++ rest) seen found
  return (visit proof.getUsedConstants.toList {} {}).toArray

/-- The instance theorems whose adoptions the actual proof uses (`usedAdoptionEquations`). -/
def usedConventions (env : Environment) (proof : Expr) : Array Name :=
  let conventions := (usedAdoptionEquations env proof).foldl (init := ({} : NameSet))
    fun found declaration =>
      match adoptionFor? env declaration with
      | some adoption => found.insert adoption.convention
      | none => found
  conventions.toArray.qsort Name.lt

end Arta.Identification
