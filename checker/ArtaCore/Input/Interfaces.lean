import ArtaCore.Syntax
import ArtaCore.Rules

/-! The pilot library declares its logical helpers as core. Mathematical
interface seeds are in Frozen.lean; general closer theories are in Closers.lean. -/
namespace ArtaCore.Input
open Lean

def coreResults : Array Name := #[
  ``Rule.note, ``Rule.suffices, ``Rule.choose, ``Rule.take,
  `of_not_not, ``Eq.symm, ``Eq.trans, ``Eq.mp, ``Eq.mpr, ``congrArg,
  `Arta.Rule.eachChoice, ``Classical.em, ``absurd, `le_trans, `le_of_eq]

end ArtaCore.Input
