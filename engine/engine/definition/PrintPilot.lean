import DefinitionPrint
import Pilot

/-! # Definition printer for the standalone `O-Just` pilot fixture

Render the three blocks of the standalone `DefinitionPilot` documentation fixture (`checkText`
lowering equation, `O-Just` inference-rule figure checked against `Arta.Derivation.O_Just`, and
`Arta.Language.met`), verifying that `evalClause` uses only `O_Just` and its premise list matches
the metatheory constructor in order.
-/
namespace DefinitionPrint.Pilot
open Lean Meta DefinitionPilot

private def premises : {s : Stage} → Clause s → List Name
  | _, .justifies next => `justifies :: premises next
  | _, .meetsReason next => `meetsReason :: premises next
  | _, .assemble => []

private def operand (e : Expr) : MetaM String := do
  unless e.isFVar do throwError "O-Just: expected a bound operand at {e}"
  let n := (← e.fvarId!.getDecl).userName
  match n with
  | `Γ => return "\\Gamma"
  | `ψ => return "\\psi"
  | `Sg => return "\\Sigma"
  | _ =>
    unless n.isAtomic && n.toString.toList.all Char.isAlpha do
      throwError "O-Just: unrendered operand {n}"
    return n.toString

/-- Open the constructor telescope; a changed subject, arity or unbound
operand is a printer error at this constructor. -/
private def judgment (e : Expr) : MetaM String := do
  if e.isAppOfArity ``Arta.Language.met 7 then
    let #[_, _, sg, u, ctx, reason, body] := e.getAppArgs | unreachable!
    return (← operand reason) ++ "\\text{ is met by }" ++ (← operand body) ++
      "\\text{ in }" ++ ", ".intercalate (← [sg, u, ctx].mapM operand)
  unless e.isAppOfArity ``Arta.Derivation 5 do throwError "O-Just: unknown premise {e}"
  let j := e.getAppArgs.back!
  unless j.isAppOfArity ``Arta.Judgment.mk 4 do throwError "O-Just: expected a judgment at {j}"
  let #[ctx, subj, goal, body] := j.getAppArgs | unreachable!
  let g ← operand ctx
  let p ← operand goal
  let v ← operand body
  if subj.isAppOfArity ``Arta.Subject.just 1 then
    return g ++ "\\vdash_{\\mathrm{j}}" ++ (← operand subj.getAppArgs.back!) ++
      "\\Rightarrow " ++ v ++ " : " ++ p
  if subj.isAppOfArity ``Arta.Subject.obligation 2 then
    let #[reason, form] := subj.getAppArgs | unreachable!
    unless form.isAppOfArity ``Arta.JustificationForm.just 1 do
      throwError "O-Just: unrecognized obligation form {form}"
    return g ++ "\\vdash_{\\mathrm{o}}" ++ (← operand reason) ++ "\\mathbin{;} " ++
      (← operand form.getAppArgs.back!) ++ "\\Leftarrow " ++ p ++ "\\rightsquigarrow " ++ v
  throwError "O-Just: unrecognized subject {subj}"

example (c : Checks f) : checkOJust c = evalClause c (ruleClause .oJust) .start := rfl

private def figure : MetaM Block := do
  let ctor ← getConstInfoCtor ``Arta.Derivation.O_Just
  let eqs ← equations ``evalClause
  let constructors := (eqs.toList.flatMap fun e => e.getUsedConstants.toList).filter
    (fun n => n.getPrefix == ``Arta.Derivation)
  unless constructors.eraseDups == [ctor.name] do
    throwError "evalClause: expected {ctor.name}, found {constructors.eraseDups}"
  let label := ctor.name.getString!.replace "_" "-"
  forallTelescope ctor.type fun xs result => do
    let mut fields := #[]
    let mut lines := #[]
    for x in xs.extract ctor.numParams xs.size do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isExplicit || (← isProp d.type) then
        fields := fields.push d.userName
        lines := lines.push ("\\textsf{" ++ escape d.userName.toString ++ "}\\quad " ++
          (← judgment d.type))
    let ops := premises (ruleClause .oJust)
    unless fields.toList == ops do
      throwError "{ctor.name}: constructor premises {fields} differ from executable clause {ops}"
    let body := "\\[\n\\frac{\\begin{gathered}\n" ++ " \\\\\n".intercalate lines.toList ++
      "\n\\end{gathered}}{" ++ (← judgment result) ++ "}\\quad\\text{" ++ label ++ "}\n\\]"
    return ⟨"sentences/rule/" ++ label, label,
      [``DefinitionPilot.checkOJust, ctor.name, ``Arta.Language.met], body⟩

/-- Verify `checkText` lowers through `checkOJust` and return the lowering, `O-Just` rule figure,
and `met` blocks in order. -/
def blocks : MetaM (List Block) := do
  let calls ← equations ``checkText
  unless calls.any (·.getUsedConstants.contains ``checkOJust) do
    throwError "DefinitionPilot.checkText: no call to checkOJust in the lowering equation"
  return [
    ⟨"sentences/lowering/final-claim", "Final claim in the documentation fixture",
      [``DefinitionPilot.checkText], ← equationText ``checkText⟩,
    ← figure,
    ⟨"sentences/predicate/met", "When a term meets its reason",
      [``Arta.Language.met], ← equationText ``Arta.Language.met⟩]

end DefinitionPrint.Pilot
