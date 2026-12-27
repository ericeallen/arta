import ArtaReader.Prerequisites

/-!
# Plumbing: what a book's Lean setup may assume

Every premise of a theorem comes from text the reader sees: its statement's preamble, or a
`Throughout`. A book's Lean setup holds
plumbing only, which is never in the text (the specification, §7): `variable [DecidableEq ι]`, which
Lean includes where `ι` appears. The statement check (`ArtaReader.StatementCheck`) accepts a section
variable among a theorem's parameters only if a `Throughout` introduced it, a citation did, or it
is plumbing:

- a type variable, `variable {ι : Type*}`, which the statement names and which assumes nothing;
- a variable whose type states no fact, as `n : ℕ` or `T : Tournament k` (a structure's axioms
  are in its definition), or whose type the statement's own words determine; a subtype
  `{k : ℕ // k = 0}`, which carries a fact, is neither;
- an instance of a class registered here as plumbing, `attribute [plumbing_class] Decidable`: the
  instance supplies what the statement's notation needs, `if a = b then …` or `∑ i, f i`, and
  where the statement does not use it, instance synthesis must find one without it, so that it
  assumes nothing.

A class is plumbing when an instance of it carries no fact of its own beyond what the notation
that needs it shows: `Decidable`, which every proposition has classically, and `Fintype`, which a
sum over a type shows. These two are plumbing by default (`defaults`); the Almanac may
register more. A structure (`AddCommMonoid A`) or a property (`Fact (0 < n)`) is not: it
is a premise, stated by a phrase.

Inside a book only the registrations of ArtaReader's own modules and the Almanac's chunks
count (`Prerequisites.isTrustedSource`), and a book's own registration is refused, so that a book
cannot declare its own premises plumbing.
-/

namespace Arta.Plumbing

open Lean

/-- The classes registered as plumbing, each with the module that registered it. -/
initialize registry : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

/-- `attribute [plumbing_class] C`: an instance of the class `C` is plumbing, which a book's Lean
setup may assume (see the module's description). ArtaReader and the Almanac's chunks
register it, never a book. -/
syntax (name := plumbing_class) "plumbing_class" : attr

initialize registerBuiltinAttribute {
  name := `plumbing_class
  descr := "a class whose instances a book's Lean setup may assume: they add no premise"
  add := fun decl _ kind => do
    unless kind == .global do
      throwError "a plumbing class is recorded wherever it is imported: declare it without \
        `scoped` or `local`"
    let env ← getEnv
    unless isClass env decl do throwError "`{decl}` is not a class"
    if Prerequisites.libraryKindOf env == some .book then
      throwError "a book may not declare a class plumbing: its instances would be premises the \
        reader never sees. State the assumption with a phrase, `Throughout, let …` or \
        `Suppose …`; only ArtaReader and the Almanac's chunks register plumbing"
    modifyEnv (registry.addEntry · (decl, env.mainModule))
}

/-- The classes that are plumbing wherever they exist: `Decidable`, which every proposition has
classically (so `DecidableEq`, `DecidablePred` and `DecidableRel` too), and Mathlib's `Fintype`,
which a sum or product over a type shows. Names of Mathlib's classes are data: ArtaReader does not
import Mathlib. -/
def defaults : List Name := [``Decidable, `Fintype]

/-- Whether instances of `cls` are plumbing in `env`: a default (`defaults`), or registered so, by
ArtaReader or a chunk where a book is in scope, by any module elsewhere. -/
def isPlumbingClass (env : Environment) (cls : Name) : Bool :=
  let inBook := Prerequisites.inBookIn env
  defaults.contains cls || (registry.getState env).any fun (c, module) =>
    c == cls && (!inBook || Prerequisites.isTrustedSource env module)

initialize Prerequisites.registerProvenanceCheck `ArtaReader.Plumbing fun env _ => Id.run do
  let mut errors : Array Prerequisites.ProvenanceError := #[]
  for (m, idx) in env.header.moduleNames.zipIdx do
    for (cls, owner) in registry.getModuleEntries env (show ModuleIdx from idx) do
      if owner != m then
        errors := errors.push {
          module := m
          origin := .forgedModuleIdentity owner none
          message := s!"module `{Prerequisites.moduleText m}` registers plumbing class `{cls}` \
            claiming owning module `{Prerequisites.moduleText owner}` \
            (renamed or symlinked `.olean`)"
        }
  return errors

end Arta.Plumbing
