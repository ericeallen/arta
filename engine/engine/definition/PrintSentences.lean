import ClauseEquations
import ArtaEngine.Rules.EvidentChoices

/-! # Definition printer for the proof and reading rules

Generate the `sentences` Definition page: inference-rule figures for all 3 reading rules and 21
proof rules (with clickable cross-references to each interpreter operation arm), the quoted source
of every `ArtaEngine.Rules` program and wrapper, and the metatheory predicates (`Arta.Language.met`,
`CloserInstance`, `ApplicationInstance`, tuple/split/cases assembly).

**Mechanical agreement checks.** Two definitional `example ... := rfl` lemmas pin `evalRule` and
`evalRead` to `RuleInterpreter.fixed` and `ReadInterpreter.fixed`; `checkedClauses` and
`checkEquationCoverage` verify exact rule and match-arm correspondence before emitting any LaTeX.
-/
namespace DefinitionPrint.Sentences
open Lean Meta ArtaEngine.Rules

example (r : RuleId k) (input : RuleOperands profile ctx goal r) :
    evalRule r input = RuleInterpreter.fixed.casesOn (fun run => run (ruleClause r) input) := rfl

example (r : ReadId) (input : ReadOperands reader ctx m r) :
    evalRead r input = ReadInterpreter.fixed.casesOn (fun run => run (readClause r) input) := rfl

private def display (e : Expr) : MetaM String := do
  -- The four ambient parameters are fixed throughout a derivation.
  let target := if e.isAppOfArity ``Arta.Derivation 5 then e.getAppArgs.back! else e
  withOptions (fun o => o.setBool `pp.deepTerms true |>.setBool `pp.proofs true
      |>.set `pp.maxSteps (10000000 : Nat)) do
    return (← ppExpr target).pretty 76

private def figure (row : CheckedClause) (eqs : Array ClauseEquation) : MetaM (Block × List Block) := do
  let c ← getConstInfoCtor row.released
  let label := (if c.induct == ``Arta.Reading then "Rd-" else "") ++ c.name.getString!.replace "_" "-"
  let ops ← operationBlocks eqs label row
  let ref := fun name =>
    let id := operationId label name
    "\\ArtaRef{block--" ++ id ++ "}{" ++ label ++ " / " ++ name.toString ++ "}"
  forallTelescope c.type fun xs conclusion => do
    let mut premises := #[]
    let mut predicates := #[]
    for x in xs.extract c.numParams xs.size do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isExplicit || (← isProp d.type) then
        for n in d.type.getUsedConstants do
          if n == ``Arta.Language.met || n == ``Arta.ApplicationInstance || n == ``Arta.CloserInstance then
            predicates := predicates.push n
        premises := premises.push (codeLines (← display d.type) (ref d.userName ++ "\\quad "))
    let steps := row.operations ++ [`assemble]
    let body := "\n".intercalate premises.toList ++ "\n\\par\\noindent\\rule{.8\\linewidth}{.4pt}\\par\n" ++
      codeLines (← display conclusion) ++ "\n\nExecutable clause. " ++
      " $\\to$ ".intercalate (steps.map ref) ++ "."
    return (⟨"sentences/rule/" ++ label, label, [row.wrapper, row.released, row.result] ++ predicates.toList.eraseDups, body⟩, ops)

/-- Verify rule correspondence and interpreter coverage, then emit all figure, operation, rule
program, and metatheory predicate blocks for the `sentences` Definition page. -/
def blocks : MetaM (List Block) := do
  let rows ← checkedClauses
  let reads ← clauseEquations true
  let rules ← clauseEquations false
  let (readRows, ruleRows) := rows.partition (·.released.getPrefix == ``Arta.Reading)
  checkEquationCoverage reads readRows
  checkEquationCoverage rules ruleRows
  let figures ← rows.mapM fun row => figure row (if row.released.getPrefix == ``Arta.Reading then reads else rules)
  let programs ← declarationBlocks "sentences" [`ArtaEngine.Rules] ([
    ``evalRead, ``evalRule, ``ReadOperands, ``RuleOperands, ``Sealed, ``Derivation,
    ``Derivation.value] ++ rows.map (·.wrapper) ++ [
    ``Supplied.fact, ``Evident.Layout.freeze, ``Evident.Layout.readSubmitted,
    ``Evident.Selections.records, ``Evident.Selections.judgeAt,
    ``Evident.LayoutError.outcome, ``Evident.SubmissionError.outcome])
  let predicates ← declarationBlocks "sentences" [`Arta.Rules, `Arta.Syntax] [
    ``Arta.Language.met, ``Arta.CloserInstance, ``Arta.ApplicationInstance,
    ``Arta.TupleInstance.assembled, ``Arta.SplitInstance.assembled, ``Arta.CasesInstance.assembled]
  return figures.map Prod.fst ++ figures.flatMap Prod.snd ++ programs ++ predicates

end DefinitionPrint.Sentences
