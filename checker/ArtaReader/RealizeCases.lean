import ArtaReader.DeclarationNames
import ArtaReader.SkippedKernel

/-!
# A definition's cases principle, realized where it is defined

`We consider how f x was computed` applies Lean's `f.fun_cases_unfolding`, which Lean realizes in
the first module that asks for it. Realizing it declares an auxiliary definition,
`f.match_1.congr_eq_1._sparseCasesOn_2`, that Lean's import does not merge, as it merges the
realized theorems: two modules that each realize the principle cannot both be imported. So the principle is realized once, where `f` is defined:

* in a module that imports ArtaReader, each definition that takes a value apart by `match` has its
  principle realized as it is declared (`realizeCasesAfter`), so that every module inverting it
  imports the principle rather than realizing it again;
* a module inverting a definition of its own realizes the principle itself;
* a module inverting a definition of another module that did not realize it is refused, naming
  both (`casesPrincipleFor`), unless a module it imports realized the principle by
  `realize_cases f`, which a book writes once, in a module every module inverting `f` imports, for a
  definition of a module that does not import ArtaReader, as Mathlib's or arta-semantics'.

These elaborators are a module of their own, imported before ArtaReader's other elaborators of
declarations, which Lean tries first: so `arta.phase`'s and the collection of open goals' see
each declaration before this one elaborates it.
-/

namespace Arta

open Lean Meta Elab Command

/-- The name of `f`'s functional cases principle, Lean's `f.fun_cases_unfolding`. -/
def casesPrincipleName (f : Name) : Name := f ++ `fun_cases_unfolding

/-- Whether `f`, a definition, takes a value apart by `match`, in its value or in an auxiliary
definition of its own its value uses, as structural recursion's `f._f` or well-founded
recursion's `f._unary`: whether it has a cases principle a text could invert. -/
partial def takesApart (env : Environment) (f : Name) : Bool :=
  go [f] {}
where
  go : List Name → NameSet → Bool
    | [], _ => false
    | n :: rest, seen =>
      if seen.contains n then go rest seen else
      match env.find? n with
      | some (.defnInfo info) =>
        let used := info.value.getUsedConstants
        if used.any (Meta.isMatcherCore env) then true
        else go (used.toList.filter (f.isPrefixOf ·) ++ rest) (seen.insert n)
      | _ => go rest (seen.insert n)

/-- Realize the cases principle of the definition `f` of this module, if it takes a value apart:
Lean's own realization, its failure, as for a definition whose principle Lean cannot derive,
silent. -/
def realizeCasesOf (f : Name) : CommandElabM Unit := do
  let env ← getEnv
  unless (env.getModuleIdxFor? f).isNone && takesApart env f do return
  if env.contains (casesPrincipleName f) then return
  try discard <| liftTermElabM <| realizeGlobalConstNoOverload (mkIdent (`_root_ ++ casesPrincipleName f))
  catch _ => pure ()

/-- The definitions a declaration `decl` declares, by their full names in the environment. -/
def declaredDefinitions (decl : Syntax) : CommandElabM (Array Name) := do
  let inner := decl[1]
  unless inner.isOfKind ``Lean.Parser.Command.definition ||
      inner.isOfKind ``Lean.Parser.Command.abbrev do return #[]
  let id := if inner[1].isIdent then inner[1] else inner[1][0]
  return (← DeclarationNames.declarationName? id).toArray

/-- After the declarations `decls`, elaborated, realize each definition's cases principle. -/
def realizeCasesAfter (decls : Array Syntax) : CommandElabM Unit := do
  for decl in decls do
    for f in ← declaredDefinitions decl do realizeCasesOf f

/-- A declaration, elaborated by Lean, then each definition it declares with its cases principle
realized (the module's docstring). -/
@[command_elab Lean.Parser.Command.declaration, incremental]
def elabDeclarationRealizingCases : CommandElab := fun stx => do
  elabUnlessSkipped elabDeclaration stx
  realizeCasesAfter #[stx]
  if stx[1].isOfKind ``Lean.Parser.Command.theorem &&
      !(← read).macroStack.any (fun expansion => expansion.before.isOfKind `Arta.Theorems.resultHeading) then
    DeclarationNames.indexIdentification stx

/-- A `mutual` block, elaborated by Lean, then each definition of it with its cases principle
realized. -/
@[command_elab Lean.Parser.Command.mutual, incremental]
def elabMutualRealizingCases : CommandElab := fun stx => do
  elabUnlessSkipped elabMutual stx
  realizeCasesAfter stx[1].getArgs

/-- The cases principle of `f`, to invert it in this module: one already in the environment,
realized where `f` is defined or by `realize_cases f` in a module this one imports; or, for a
definition of this module, realized here. A definition of another module whose principle no module
this one imports realized is refused, naming both: realized here, it could collide with its
realization by another module that inverts it, where both are imported. -/
def casesPrincipleFor (f : Name) : CoreM Name := do
  let name := casesPrincipleName f
  let env ← getEnv
  if env.contains name then return name
  match env.getModuleIdxFor? f with
  | none =>
    try realizeGlobalConstNoOverload (mkIdent (`_root_ ++ name))
    catch _ => throwError "{f} is not defined by equations whose cases Lean can take apart: it \
      has no functional cases principle"
  | some index =>
    let defining := env.header.moduleNames[index.toNat]!
    throwError "{f}'s cases principle is not realized where {f} is defined, in {defining}, and \
      realizing it here, in {env.mainModule}, could collide with another module that inverts \
      {f}, where both are imported: write \
      `realize_cases {f}` once, in a module \
      every module inverting {f} imports, or import ArtaReader in {defining}, which then realizes it"

/-- `realize_cases f g …`: realize the cases principles of the definitions named, Lean's
`f.fun_cases_unfolding`, so that the modules importing this one invert them by the one
realization. For a definition of a module that does not import ArtaReader, as
Mathlib's: written once, in a module every module inverting it imports. Lean setup, not a word of
the language: a directive, so a keyword. -/
syntax (name := realizeCases) "realize_cases" (ppSpace ident)+ : command

@[command_elab realizeCases] def elabRealizeCases : CommandElab := fun stx => do
  for id in stx[1].getArgs do
    let f ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let name := casesPrincipleName f
    if (← getEnv).contains name then
      logWarningAt id m!"{f}'s cases principle is realized already, in a module this one imports"
      continue
    try discard <| liftTermElabM <| realizeGlobalConstNoOverload (mkIdent (`_root_ ++ name))
    catch _ => throwErrorAt id m!"{f} is not defined by equations whose cases Lean can take \
      apart: it has no functional cases principle"

end Arta
