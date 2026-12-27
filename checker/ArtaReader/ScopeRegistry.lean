import ArtaReader.Libraries

/-!
# What a book's imports provide: the core, theories and plumbing

A book may use what its imports provide and nothing else. Besides the results of the books and chunks it imports, that is three things, each a fixed
list or a chunk's registration, so that adding to them is a reviewed change:

- **ArtaReader's core** (§4.3): Lean's logic, `grind`'s logic normalizations, ArtaReader's rules, and the
  decision of `=` and `≤` on literals of ℕ, ℤ, `Fin` and `Bool` and of the connectives (decision 3).
  It is a fixed list (`coreLogicModules`, `artaCoreModules`, `coreConstants`), which
  `arta-lean dev scope --core` prints. Lean's own mathematics is not in it (decision 1): the theories of ℕ, ℤ,
  lists and arrays, and the solvers of `omega` and `grind`, come from the Almanac's
  theory chunks.
- **Theories** (§4.1). A theory chunk declares the theory it provides, the procedures that decide
  it, and the lemmas their proofs use, as modules and named constants:

      arta_theory "commutative-ring identities"
        procedures ring, ring_nf, linear_combination
        modules Mathlib.Tactic.Ring, Mathlib.Tactic.NormNum.Result
        lemmas Nat.cast_zero, Nat.cast_one

  A book may use a procedure only if it imports the chunk that declares it: the procedure's lemmas
  are out of scope otherwise, whatever tactic built the term. Theories nest by import
  (`Almanac.OrderedArithmetic` imports `Almanac.RingIdentities`, decision 4). Foundation chunks declare no
  procedures (decision 2).
- **Plumbing** (§4.2), the structure a chunk vouches for, which a proof stands on without citing:

      arta_plumbing "ℕ's numerals are at least two" Nat.instAtLeastTwoHAddOfNat
      arta_plumbing "the algebraic hierarchy" classes in Mathlib.Algebra.Ring.Defs on Real

  By name: Prop-valued instances, `Decidable` instances, and every constant that may stand where a
  proof is taken out of data (an extraction site, `ArtaReader.Prerequisites`). By pattern (decision 5):
  the instances and the parent projections and eliminators of the classes declared in given
  modules, optionally only on given types; a pattern may name only classes that carry their own
  axioms, never a proof-free class such as `Inhabited`, nor `Decidable`.

Only chunks register theories and plumbing (§4.4), and a book's check reads only the chunks it
imports.
-/

namespace Arta.Prerequisites

open Lean Meta Elab Command

/-! ## The core -/

/-- Lean's logic: the modules of `Init` whose declarations every proof may use, each with the
modules below it. The rest of `Init` (the theories of ℕ, ℤ, lists, arrays, strings, `omega`'s and
`grind`'s solvers), and `Std`, `Lean` and `Aesop`, are not core (decision 1). -/
def coreLogicModules : List Name := [
  `Init.Prelude, `Init.Core, `Init.Classical, `Init.PropLemmas, `Init.SimpLemmas, `Init.ByCases,
  `Init.Ext, `Init.Util, `Init.Coe, `Init.Tactics, `Init.TacticsExtra, `Init.NotationExtra,
  `Init.Conv, `Init.Dynamic, `Init.MetaTypes, `Init.Meta, `Init.Notation, `Init.Hints,
  `Init.Control, `Init.WFTactics, `Init.WF, `Init.Guard, `Init.Simproc, `Init.BinderPredicates,
  `Init.BinderNameHint, `Init.RCases, `Init.SizeOf, `Init.Internal, `Init.MacroTrace,
  `Init.Data.Prod, `Init.Data.Sum, `Init.Data.Subtype, `Init.Data.Sigma, `Init.Data.Option,
  `Init.Data.Bool, `Init.Data.Function, `Init.Data.Quot, `Init.Data.Unit, `Init.Data.Empty,
  `Init.Data.PLift, `Init.Data.ULift, `Init.Data.Cast, `Init.Data.Ord, `Init.Data.Prop,
  `Init.Funext, `Init.Propext, `Init.System, `Init.Data.Zero,
  -- `grind`'s logic normalizations, not its solvers.
  `Init.Grind.Lemmas, `Init.Grind.Norm, `Init.Grind.Tactics, `Init.Grind.PP, `Init.Grind.Util,
  `Init.Grind.Propagator, `Init.Grind.Config, `Init.Grind.Injective, `Init.Grind.Attr,
  `Init.Grind.Interactive, `Init.Grind.Annotated, `Init.Grind.Theorems, `Init.Grind.Ext,
  `Init.Grind.Cases]

/-- ArtaReader's own modules whose declarations proofs use: its rules, the operations its sentences
apply, and the standing table's structure instances. A module of ArtaReader not listed here holds
only notions, or nothing a proof uses. `arta-lean dev scope --core` prints each with the proofs that
it declares. -/
def artaCoreModules : List Name := [
  `ArtaReader.Rules, `ArtaReader.Library.Operations, `ArtaReader.Library.Premises,
  `ArtaReader.StandingTable, `ArtaReader.Structures]

/-- Constants of the core declared outside its modules (decision 3): the decision of `=` and `≤`
on literals of ℕ, ℤ, `Fin` and `Bool`, so that `decide` evaluates a claim's own arithmetic, and the
roots `Init` and `Init.Data` alone, which declare nothing. Primality, `∣` and bounded quantifiers
come from chunks. -/
def coreConstants : List Name := [
  ``Nat.decEq, ``Nat.decLe, ``Nat.decLt, ``instDecidableEqNat,
  ``Int.decEq, ``Int.decLe, ``Int.decLt, ``Int.instDecidableEq,
  ``instDecidableEqFin, ``Fin.decLe, ``Fin.decLt,
  ``instDecidableEqBool, ``Bool.decEq]

/-- Whether the module `module` is one of Lean's logic modules (`coreLogicModules`), or below one,
or the root `Init`. The rest of Lean's library is not core: its theories come from theory chunks
(`Arta.Almanac.LeanLibrary`, `ArtaReader.Almanac.IntegerArithmetic`). -/
def isCoreLogicModule (module : Name) : Bool :=
  module == `Init || coreLogicModules.any (·.isPrefixOf module)

/-- Whether the module `module` is in the core: Lean's logic, or one of ArtaReader's core modules.
`arta` is ArtaReader's own modules in the environment (`artaModules`): a module named as a core
one but not ArtaReader's own is not core. -/
def isCoreModule (arta : NameSet) (module : Name) : Bool :=
  isCoreLogicModule module || (artaCoreModules.contains module && arta.contains module)

/-! ## Theories -/

/-- A theory a chunk declares (§4.1): what it is, the procedures that decide it, and the lemmas
their proofs use, as modules (each with the modules below it) and named constants. -/
structure Theory where
  /-- What the theory is, as the report and the messages name it: "commutative-ring identities". -/
  description : String
  /-- The chunk that declares it. -/
  chunk : Name
  /-- The procedures that decide it, by the names a justification writes: `ring`, `omega`. -/
  procedures : Array Name := #[]
  /-- Modules whose declarations its procedures' proofs use. -/
  modules : Array Name := #[]
  /-- Constants its procedures' proofs use, outside those modules. -/
  constants : Array Name := #[]
  deriving Inhabited, Repr

/-- The theories the chunks declare, imported and this module's. -/
initialize theoryExtension : SimplePersistentEnvExtension Theory (Array Theory) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

/-- Whether `module` is one of the theory's lemma modules, or below one. -/
def Theory.coversModule (theory : Theory) (module : Name) : Bool :=
  theory.modules.any (·.isPrefixOf module)

/-! ## Plumbing -/

/-- A chunk's registration of plumbing (§4.2): constants by name; constants by name from whose
values a proof may also be taken (sources, §3.4); or a pattern, the classes declared in given
modules, with their instances (on given types, if any are given) and their eliminators. -/
inductive PlumbingRule where
  | names (constants : Array Name)
  | sources (constants : Array Name)
  | classes (modules : Array Name) (types : Array Name)
  deriving Inhabited, Repr

/-- One registration of plumbing, with what it attests and the chunk that registered it. -/
structure Plumbing where
  description : String
  chunk : Name
  rule : PlumbingRule
  deriving Inhabited, Repr

/-- The plumbing the chunks register, imported and this module's. -/
initialize plumbingExtension : SimplePersistentEnvExtension Plumbing (Array Plumbing) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

/-- Per-module provenance verification for `theoryExtension` and `plumbingExtension`:
each imported module's entries must name that exact module as `chunk`, theories may come only
from verified shipped Almanac chunks, and plumbing may come only from verified chunks. -/
def verifyScopeRegistryProvenance (env : Environment)
    (verifiedLibraries : NameMap LibraryKind) : Array ProvenanceError := Id.run do
  let mut errors : Array ProvenanceError := #[]
  for (m, idx) in env.header.moduleNames.zipIdx do
    let modIdx : ModuleIdx := idx
    let modKind? := verifiedLibraries.get? m
    for theory in theoryExtension.getModuleEntries env modIdx do
      if theory.chunk != m then
        errors := errors.push {
          module := m
          origin := .forgedModuleIdentity theory.chunk none
          message := s!"module `{moduleText m}` registers theory \"{theory.description}\" claiming \
            owning chunk `{moduleText theory.chunk}` (renamed or symlinked `.olean`)"
        }
      else if modKind? != some .chunk || !mayBeShippedChunk m then
        errors := errors.push {
          module := m
          origin := .forgedAlmanac none
          message := s!"module `{moduleText m}` registers theory \"{theory.description}\" without \
            being a verified shipped Almanac chunk"
        }
    for entry in plumbingExtension.getModuleEntries env modIdx do
      if entry.chunk != m then
        errors := errors.push {
          module := m
          origin := .forgedModuleIdentity entry.chunk none
          message := s!"module `{moduleText m}` registers plumbing \"{entry.description}\" \
            claiming owning chunk `{moduleText entry.chunk}` (renamed or symlinked `.olean`)"
        }
      else if !(modKind?.any (·.isChunk)) then
        errors := errors.push {
          module := m
          origin := .forgedAlmanac none
          message := s!"module `{moduleText m}` registers plumbing \"{entry.description}\" without \
            being a verified chunk"
        }
  return errors

initialize registerProvenanceCheck `ArtaReader.ScopeRegistry verifyScopeRegistryProvenance

/-! ## Registering -/

/-- Refuse a registration of `what` unless this module is a shipped Almanac chunk (`arta_chunk`). -/
def requireShippedChunk (what : String) : CommandElabM Unit := do
  unless libraryKindOf (← getEnv) == some .chunk do
    throwError "only a shipped chunk of the Almanac declares {what}, not a book and not a chunk of \
      your own, so that neither widens its own scope. Leave this out"

/-- Refuse a registration of `what` unless this module is a chunk (`arta_chunk` or
`arta_chunk external`). -/
def requireAnyChunk (what : String) : CommandElabM Unit := do
  unless (libraryKindOf (← getEnv)).any (·.isChunk) do
    throwError "only a chunk declares {what}, so that a book cannot widen its own scope. Put it in \
      a file of its own that begins with `arta_chunk external`, and import that file"

/-- The module named `name`, or below it, among the imported modules, if there is one. -/
def requireModule (stx : Syntax) : CommandElabM Name := do
  let name := stx.getId
  unless (← getEnv).header.moduleNames.any (name.isPrefixOf ·) do
    throwErrorAt stx "no imported module is named `{name}` or below it"
  return name

/-- The constant `stx` names, which must exist. -/
def requireConstant (stx : Syntax) : CommandElabM Name := do
  let name := stx.getId
  unless (← getEnv).contains name do
    throwErrorAt stx "unknown constant `{name}`: name it in full"
  return name

/-- `arta_theory "description" procedures p, … modules M, … lemmas c, …`: this chunk provides
the theory described, decided by the procedures named, whose proofs use the lemmas of the modules
and the constants named (see the module's description). Each clause is optional. -/
syntax (name := artaTheory) "arta_theory " str
  (ppLine &"procedures " ident,+)? (ppLine &"modules " ident,+)? (ppLine &"lemmas " ident,+)? :
  command

@[command_elab artaTheory] def elabArtaTheory : CommandElab
  | `(arta_theory $description:str $[procedures $procedures,*]? $[modules $modules,*]?
      $[lemmas $lemmas,*]?) => do
    requireShippedChunk "a theory"
    let modules ← (modules.map (·.getElems) |>.getD #[]).mapM requireModule
    let constants ← (lemmas.map (·.getElems) |>.getD #[]).mapM requireConstant
    let procedures := (procedures.map (·.getElems) |>.getD #[]).map (·.getId)
    let theory : Theory := {
      description := description.getString, chunk := (← getEnv).mainModule, procedures, modules,
      constants }
    modifyEnv (theoryExtension.addEntry · theory)
  | _ => throwUnsupportedSyntax

/-- Whether `cls`, a structure, carries proofs: a constructor has a field that is a proof, or
whose type is a structure or inductive that carries proofs (a parent, as `Field`'s
`toCommRing`). `Decidable`, `Subtype`, `Fin`, `Finset` and every class with an axiom do;
`Prod`, `Add`, `Inhabited` and ℕ do not. -/
partial def carriesProofsCore (fuel : Nat) (seen : NameSet) (ind : Name) : MetaM Bool := do
  if fuel == 0 || seen.contains ind then return false
  let some (.inductInfo info) := (← getEnv).find? ind | return false
  for ctor in info.ctors do
    let some ctorInfo := (← getEnv).find? ctor | continue
    let found ← forallTelescopeReducing ctorInfo.type fun args _ => do
      for arg in args[info.numParams:] do
        let type ← inferType arg
        if ← isProp type then return true
        let type ← whnfR type
        if let some head := type.getAppFn.constName? then
          if ← carriesProofsCore (fuel - 1) (seen.insert ind) head then return true
      return false
    if found then return true
  return false

/-- Whether the inductive type `ind` carries proofs (`carriesProofsCore`). -/
def carriesProofs (ind : Name) : MetaM Bool :=
  carriesProofsCore 8 {} ind

/-- Why the class `cls` cannot stand in a plumbing pattern, if it cannot: it carries no proofs, so
that a pattern would admit data whose proofs a definition hides (`Inhabited Nat.Primes`, G4), or
it is `Decidable`, whose instances decide propositions. -/
def patternRefusal (cls : Name) : MetaM (Option String) := do
  if cls == ``Decidable then
    return some s!"`Decidable` cannot be registered by pattern: an instance decides a \
      proposition, so each is registered by name"
  unless ← carriesProofs cls do
    return some s!"`{cls}` carries no proofs of its own, so a pattern over it would admit data \
      whose proofs a definition hides; register its instances by name"
  return none

/-- The classes declared in those of the modules `loaded` of `env`, by index, that lie under the
modules `modules` (each with the modules below it), which a pattern names, with those it may not
name and why; `isClass` says which declarations are classes. A built book's check reads its own
load's modules and classes (`Prerequisites.scopeIn`).

The outer loop counts positions, since a loop over the array `loaded` itself takes twice the
heartbeats where Lean interprets this function. It runs over every loaded module, for every pattern,
at every justification, and there the author's limit pays for it. -/
def patternClassesIn (env : Environment) (loaded : Array Nat) (isClass : Name → Bool)
    (modules : Array Name) : MetaM (Array Name × Array (Name × String)) := do
  let mut admitted := #[]
  let mut refused := #[]
  for position in [0:loaded.size] do
    let index := loaded[position]!
    let module := env.header.moduleNames[index]!
    unless modules.any (·.isPrefixOf module) do continue
    for name in env.header.moduleData[index]!.constNames do
      unless isClass name do continue
      match ← patternRefusal name with
      | some why => refused := refused.push (name, why)
      | none => admitted := admitted.push name
  return (admitted, refused)

/-- The classes declared in the modules `modules` (each with the modules below it), which a
pattern names, with those it may not name and why. -/
def patternClasses (modules : Array Name) : MetaM (Array Name × Array (Name × String)) := do
  let env ← getEnv
  patternClassesIn env (Array.range env.header.moduleNames.size) (isClass env) modules

/-- `arta_plumbing "description" c₁, c₂, …`: this chunk registers the constants named as
plumbing, each by name. -/
syntax (name := artaPlumbingNames) "arta_plumbing " str ppSpace ident,+ : command

/-- `arta_plumbing "description" sources c₁, c₂, …`: this chunk registers the constants by name,
and vouches for the proofs inside their values too: a proof may be taken out of one (an extraction
site, §3.4). A constant registered only by name is admitted in a term, but a proof taken out of its
value is refused, since that proof is the library's, which the book did not cite. -/
syntax (name := artaPlumbingSources) "arta_plumbing " str ppSpace &"sources" ppSpace
  ident,+ : command

/-- `arta_plumbing "description" classes in M₁, M₂, … (on T₁, T₂, …)?`: this chunk registers
the classes the modules declare, with their eliminators and with those of their instances (on the
types given, if any) that are data. An instance of a class in `Prop` is itself a proof, and this
form does not admit it: register it by name, `arta_plumbing "description" c`. Each class must carry
its own proofs (`patternRefusal`); modules that declare none are an error. -/
syntax (name := artaPlumbingClasses) "arta_plumbing " str ppSpace &"classes" " in "
  ident,+ (ppSpace &"on" ppSpace ident,+)? : command

@[command_elab artaPlumbingNames] def elabArtaPlumbingNames : CommandElab
  | `(arta_plumbing $description:str $constants,*) => do
    requireAnyChunk "plumbing"
    let constants ← constants.getElems.mapM requireConstant
    let entry : Plumbing := {
      description := description.getString, chunk := (← getEnv).mainModule,
      rule := .names constants }
    modifyEnv (plumbingExtension.addEntry · entry)
  | _ => throwUnsupportedSyntax

@[command_elab artaPlumbingSources] def elabArtaPlumbingSources : CommandElab
  | `(arta_plumbing $description:str sources $constants,*) => do
    requireAnyChunk "plumbing"
    let constants ← constants.getElems.mapM requireConstant
    let entry : Plumbing := {
      description := description.getString, chunk := (← getEnv).mainModule,
      rule := .sources constants }
    modifyEnv (plumbingExtension.addEntry · entry)
  | _ => throwUnsupportedSyntax

@[command_elab artaPlumbingClasses] def elabArtaPlumbingClasses : CommandElab
  | `(arta_plumbing $description:str classes in $modules,* $[on $types,*]?) => do
    requireAnyChunk "plumbing"
    let modules ← modules.getElems.mapM requireModule
    let types ← (types.map (·.getElems) |>.getD #[]).mapM requireConstant
    let (admitted, refused) ← liftTermElabM (patternClasses modules)
    if admitted.isEmpty then
      let why := refused.toList.map fun (cls, why) => s!"\n  {cls}: {why}"
      throwError "the modules {modules.toList} declare no class that a pattern may name\
        {String.join why}"
    let entry : Plumbing := {
      description := description.getString, chunk := (← getEnv).mainModule,
      rule := .classes modules types }
    modifyEnv (plumbingExtension.addEntry · entry)
  | _ => throwUnsupportedSyntax

end Arta.Prerequisites
