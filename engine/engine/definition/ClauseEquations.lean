import RuleCorrespondence
import SourceBlocks

/-! # Extracting interpreter clause equations from source

Parse the match alternatives of the fixed `ReadInterpreter` and `RuleInterpreter` implementations
directly from their Lean source files so Definition Section 4 can quote each executable operation
and verify one-to-one coverage against `RuleCorrespondence.checkedClauses`.

**Exact match-arm coverage.** `clauseEquations` locates the interpreter constant wrapped inside
`ReadInterpreter.fixed` or `RuleInterpreter.fixed`, re-parses its source command from
`selectionRange.pos.line`, and extracts each `(operation, optional row, source body)`.
`checkEquationCoverage` rejects any dead/unreachable arm, and `operationBlocks` requires every
`(row, op)` step (including `assemble`) to match a unique arm.
-/
namespace DefinitionPrint
open Lean Meta ArtaEngine.Rules

/-- One outer match alternative of the interpreter from the compiled source. An
unconstrained input applies to every row that executes that instruction. -/
structure ClauseEquation where
  operation : Name
  row : Option Name
  body : String
  interpreter : Name

private def patternHead (p : Syntax) : Syntax :=
  if p.isOfKind ``Parser.Term.app then p[0] else p

private def constructor? (p : Syntax) : Option Name := do
  let head := patternHead p
  if head.isOfKind ``Parser.Term.dotIdent then return head[1].getId
  if head.isIdent && !head.getId.isAtomic then return head.getId
  none

/-- Use the compiler's source range and Lean's equation parser. A changed or
unsupported pattern must fail generation instead of silently omitting a guard. -/
def clauseEquations (reading : Bool) : MetaM (Array ClauseEquation) := do
  let (fixed, index) := if reading then (``ReadInterpreter.fixed, 2) else (``RuleInterpreter.fixed, 3)
  let some value := (← getConstInfo fixed).value? | throwError "{fixed}: missing definition"
  let some run := value.getAppArgs.back? | throwError "{fixed}: missing interpreter"
  let n ← lambdaTelescope run fun xs body => do
    let args := body.getAppArgs
    let some name := body.getAppFn.constName? | throwError "{fixed}: expected a fixed interpreter"
    unless xs.size ≥ 2 && args.size ≥ 3 && args[args.size-3]! == xs[xs.size-2]! &&
        args[args.size-2]! == xs.back! && args.back!.isConstOf ``Unit.unit do
      throwError "{fixed}: the interpreter must receive its clause, its operands and the initial evidence"
    return name
  let some mod ← findModuleOf? n | throwError "no defining module for {n}"
  let some ranges ← findDeclarationRangesCore? n | throwError "no interpreter declaration {n}"
  let file := FileMap.ofString (← IO.FS.readFile (mod.toString.replace "." "/" ++ ".lean"))
  let source := String.Pos.Raw.extract file.source (file.lineStart ranges.selectionRange.pos.line)
    (file.ofPosition ranges.range.endPos)
  let .ok syntaxTree := Parser.runParserCategory (← getEnv) `command source | throwError "cannot parse {n}"
  let some alts := syntaxTree.find? (·.isOfKind ``Parser.Term.matchAlts) | throwError "no equations for {n}"
  alts[0].getArgs.mapM fun alt => do
    unless alt.isOfKind ``Parser.Term.matchAlt && alt[1].getNumArgs == 1 do
      throwError "{n}: expected a single pattern vector"
    let patterns := alt[1][0].getSepArgs
    let some op ← pure (patterns[index]? >>= constructor?) | throwError "{n}: expected a program constructor"
    let some input := patterns[index+1]? | throwError "{n}: missing operand"
    let row := constructor? input
    unless row.isSome || input.isIdent || input.isOfKind ``Parser.Term.hole do throwError "{n}: unsupported operand pattern"
    let some body := alt.getSubstring? false false | throwError "{n}: no source for {op}"
    return ⟨Name.mkSimple op.getString!, row.map (fun r => Name.mkSimple r.getString!), body.toString, n⟩

/-- Anchor ID (`sentences/op/<label>/<op>`) for one printed interpreter operation block. -/
def operationId (label : String) (op : Name) := "sentences/op/" ++ label ++ "/" ++ op.toString

private def applies (eq : ClauseEquation) (row : CheckedClause) (op : Name) : Bool :=
  eq.operation == op && eq.row.all (· == Name.mkSimple row.row.getString!)

/-- Fail if an extracted interpreter equation is never executed by any `CheckedClause` in `rows`. -/
def checkEquationCoverage (eqs : Array ClauseEquation) (rows : List CheckedClause) : MetaM Unit := do
  for eq in eqs do
    unless rows.any (fun row => (row.operations ++ [`assemble]).any (applies eq row)) do
      throwError "{eq.interpreter}: unreachable printed equation for {eq.operation}"

/-- Emit one `Block` per step in `row.operations ++ [assemble]`, requiring a unique matching arm. -/
def operationBlocks (eqs : Array ClauseEquation) (label : String) (row : CheckedClause) : MetaM (List Block) :=
  (row.operations ++ [`assemble]).mapM fun op => do
    let candidates := eqs.filter (applies · row op)
    let #[eq] := candidates | throwError "{row.row}.{op}: expected one interpreter equation, found {candidates.size}"
    return ⟨operationId label op, label ++ " / " ++ op.toString, [eq.interpreter], codeLines eq.body⟩

end DefinitionPrint
