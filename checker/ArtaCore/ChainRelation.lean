import ArtaReader.Claims

/-! The two operands of a chain are the operands of its written notation. For
example, the right operand of membership is the collection, although Lean's
membership predicate takes it first. -/
namespace ArtaCore.ChainRelation
open Lean Elab Term Meta

structure Link where
  left : Expr
  right : Expr
  relation : Expr

private def applyNotation (symbol : String) (left right : Expr) : TermElabM Expr := do
  let tree ← Arta.relationSyntax symbol (← exprToSyntax left) (← exprToSyntax right)
  elabTerm tree (some (mkSort .zero))

/-- Ask the notation which relation it denotes at these operand types. -/
def atOperands (symbol : String) (formula left right : Expr) : TermElabM Link := do
  let leftType ← inferType left
  let rightType ← inferType right
  let relation ← withLocalDeclD `left leftType fun x => withLocalDeclD `right rightType fun y => do
    let result ← applyNotation symbol x y
    synthesizeSyntheticMVarsNoPostponing
    mkLambdaFVars #[x, y] (← instantiateMVars result) (etaReduce := true)
  unless !relation.hasMVar && (← isDefEq (relation.beta #[left, right]) formula) do
    throwError "surface: the written operands do not reproduce their relation"
  return {left, right, relation}

/-- C2 uses the result relation selected by the host's Trans instance. The
optional pair of proofs builds the corresponding application of that instance. -/
def compose (first second : Link) (proofs : Option (Expr × Expr) := none) :
    MetaM (Link × Option Expr) := do
  unless ← isDefEq first.right second.left do throwError "surface: chain links have different middle operands"
  let α ← inferType first.left
  let β ← inferType first.right
  let γ ← inferType second.right
  let levels := [Level.zero, .zero, .zero, ← getLevel α, ← getLevel β, ← getLevel γ]
  let result ← mkFreshExprMVar (← mkArrow α (← mkArrow γ (mkSort .zero)))
  let args := #[α, β, γ, first.relation, second.relation, result]
  let query := mkAppN (mkConst ``Trans levels) args
  let .some inst ← trySynthInstance query | throwError "surface: these chain relations do not compose{indentExpr query}"
  let result ← instantiateMVars result
  unless !result.hasMVar do throwError "surface: unresolved result relation"
  let link := {left := first.left, right := second.right, relation := result : Link}
  let proof := proofs.map fun (h, k) => mkAppN (mkConst ``Trans.trans levels)
    (args ++ #[inst, first.left, first.right, second.right, h, k])
  return (link, ← proof.mapM instantiateMVars)

end ArtaCore.ChainRelation
