import Mathlib.Tactic.NormNum.Core
import Mathlib.Tactic.Positivity.Core
import ArtaReader.Prerequisites

/-!
# Confining Mathlib's `norm_num` and `positivity`

`norm_num` and `positivity` are decision procedures,
so inside a book what they build is not judged (`ArtaReader.Prerequisites`). But each runs extensions
that libraries register beside their functions, and an extension can apply any lemma: the one for
`Real.exp` applies Mathlib's `Real.exp_pos`. So around a justification their extension sets are
confined, as `simp`'s is, and only then is what they build exempt:

- `norm_num` keeps its core, the extensions of `Mathlib.Tactic.NormNum.{Basic, Eq, Ineq, Inv, Pow,
  OfScientific, DivMod}`, which evaluate arithmetic, and those of the modules a proof may use;
- `positivity` keeps its core, the extensions of `Mathlib.Tactic.Positivity.Basic` for sums,
  products, powers and quotients, and those of the modules a proof may use, as the
  Almanac chunk that adapts a function.

`ArtaReader` does not import Mathlib, so these confiners live here, and register themselves when this
module is imported. Where it is not, `norm_num` and `positivity` are not exempt: what they prove is
judged like any other proof.
-/

namespace Arta.Theories.MathlibTactics

open Lean Meta Mathlib.Meta

/-- The modules whose `norm_num` extensions are its core: arithmetic in a field, equalities,
inequalities, inverses, powers, decimals and division. -/
def normNumCore : List Name :=
  [`Mathlib.Tactic.NormNum.Basic, `Mathlib.Tactic.NormNum.Eq, `Mathlib.Tactic.NormNum.Ineq,
    `Mathlib.Tactic.NormNum.Inv, `Mathlib.Tactic.NormNum.Pow, `Mathlib.Tactic.NormNum.OfScientific,
    `Mathlib.Tactic.NormNum.DivMod]

/-- The modules whose `positivity` extensions are its core: sums, products, powers and quotients. -/
def positivityCore : List Name :=
  [`Mathlib.Tactic.Positivity.Core, `Mathlib.Tactic.Positivity.Basic]

/-- Whether an extension declared as `name` is kept: it is the file's own, of a module a proof may
use, or of the tactic's core. -/
def keeps (core : List Name) (permitted : Name → Bool) (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => true
  | some index =>
    let module := env.header.moduleNames[index.toNat]!
    permitted module || core.contains module

/-- `norm_num` with every extension outside its core and the permitted modules erased. -/
def confineNormNum : Prerequisites.Confiner := fun permitted env _ => do
  let state := NormNum.normNumExt.getState env
  let confined := state.tree.values.foldl (init := state) fun s ext =>
    if keeps normNumCore permitted env ext.name then s else s.eraseCore ext.name
  return {
    confine := fun env => Prerequisites.setScopedLocally NormNum.normNumExt env confined
    restore := fun original env =>
      Prerequisites.setScopedLocally NormNum.normNumExt env (NormNum.normNumExt.getState original) }

/-- `positivity`'s tree rebuilt from the entries kept: the tree's values carry no names, but the
imported entries do, so each kept extension is read again from its declaration. -/
unsafe def positivityTreeUnsafe (permitted : Name → Bool) (env : Environment) (opts : Options) :
    Except String (DiscrTree Positivity.PositivityExt) := do
  have : BEq Positivity.PositivityExt := ⟨fun _ _ => false⟩
  let imported := (List.range env.header.moduleNames.size).flatMap fun i =>
    (Positivity.positivityExt.getModuleEntries env i).toList
  let mut tree := {}
  for (kss, name) in imported ++ (Positivity.positivityExt.getState env).1 do
    unless keeps positivityCore permitted env name do continue
    let ext ← env.evalConstCheck Positivity.PositivityExt opts ``Positivity.PositivityExt name
    tree := kss.foldl (fun t ks => t.insertKeyValue ks ext) tree
  return tree

@[implemented_by positivityTreeUnsafe]
opaque positivityTree (permitted : Name → Bool) (env : Environment) (opts : Options) :
    Except String (DiscrTree Positivity.PositivityExt)

/-- `positivity` with only the extensions of its core and the permitted modules. -/
def confinePositivity : Prerequisites.Confiner := fun permitted env opts => do
  let tree ← positivityTree permitted env opts
  return {
    confine := fun env => Positivity.positivityExt.modifyState (asyncMode := .local) env
      fun (entries, _) => (entries, tree)
    restore := fun original env => Positivity.positivityExt.modifyState (asyncMode := .local) env
      fun _ => Positivity.positivityExt.getState original }

initialize Prerequisites.registerConfiner `normNum confineNormNum
initialize Prerequisites.registerConfiner `positivity confinePositivity

end Arta.Theories.MathlibTactics
