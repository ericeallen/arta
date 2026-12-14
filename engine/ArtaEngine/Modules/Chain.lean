module
public import ArtaEngine.Modules.Manifest
public import ArtaReader.Elaborate

public section
/-! # Written equality chains

Elaborate a written equality chain (`e₀ = e₁ = … = eₙ`) into a `Vector` of `links + 1` operands at
one shared `carrier` type so adjacent links reuse the same middle term. `readEqualities` elaborates
every operand freely first, elects one carrier from all non-numeral operands (falling back to the
first operand when all are numerals), and re-elaborates any operand whose type differs.
`EqualityChain.previous` checks a replay report's type (modulo `scalarRepresentative` spelling) and,
when a value is supplied, checks that value exactly. -/
namespace ArtaEngine.Modules
open Lean ArtaReader

/-- A non-empty equality chain of `links` steps (`links + 1` operands) at one `carrier` type. -/
structure EqualityChain {Γ : Binders} (context : Context Γ) (source : SourceSnapshot) where
  private mk ::
  links : Nat
  nonempty : 0 < links
  operands : Vector (Term Γ) (links + 1)
  carrier : Term Γ

/-- Return the `(left, right)` operands of link `i` (`operands[i]` and `operands[i+1]`). -/
def EqualityChain.endpoints {Γ : Binders} {c : Context Γ} {s : SourceSnapshot}
    (chain : EqualityChain c s) (i : Fin chain.links) : Term Γ × Term Γ :=
  (chain.operands[i.castSucc], chain.operands[i.succ])

/-- Construct the equality proposition `@Eq.{u} carrier left right` for link `i`. -/
def EqualityChain.claim {Γ : Binders} {c : Context Γ} {s : SourceSnapshot}
    (chain : EqualityChain c s) (i : Fin chain.links) : Search (Term Γ) := do
  let (left, right) := chain.endpoints i
  c.call `Eq [← c.sortOf chain.carrier] #[chain.carrier, left, right]

/-- The replay takes its left operand from the preceding link in the original
context. Compare a reported annotation and any supplied value at that position. -/
def EqualityChain.previous {Γ : Binders} {c : Context Γ} {s : SourceSnapshot}
    (chain : EqualityChain c s) (i : Fin chain.links) (reportedType : Term Γ)
    (reportedValue : Option (Term Γ)) : Except AdmissionError (Term Γ) := formulaReading do
  let prior := (chain.endpoints i).1
  let actual ← c.typeOf prior
  -- The two spellings of a closed scalar name one carrier. The value below stays exact.
  unless ← actual.scalarRepresentative.sameErasure reportedType.scalarRepresentative do
    throw (.refused "preceding chain operand has a different type")
  if let some v := reportedValue then
    unless ← prior.sameErasure v do throw (.refused "preceding chain operand has a different value")
  return prior

/-- The parser supplies the spans of the initial equality and each following
right operand. This elaborates their actual source bytes before any link proof. -/
def readEqualities {Γ : Binders} (c : Context Γ) (source : SourceSnapshot) (head : Span)
    (continuations : Array Span) (table : BookTable := .empty) : Except AdmissionError (EqualityChain c source) := formulaReading do
  let readAt : Span → FormulaRead (ParsedFormula (Library.atScope c.scope) table Γ) := fun span => do
    let text ← span.text source
    let parsed ← ArtaReader.parseFormula c.scope Γ text table
    return {parsed with operands := parsed.operands.map (OperandTree.shift span.startByte)}
  let initial ← readAt head
  let .binary .eq first second := initial.formula | throw (.refused "expected an initial written equality")
  let mut previousStop := head.endByte
  let mut inputs := #[initial.child 0 first, initial.child 1 second]
  for span in continuations do
    unless span.startByte >= previousStop do throw (.refused "overlapping or unordered chain operands")
    inputs := inputs.push (← readAt span)
    previousStop := span.endByte
  let inferred ← inputs.mapM fun tree => do
    let term ← elaborateFormula c tree none
    return (tree, term, ← c.typeOf term)
  -- Every determined operand offers its type, and the carrier is elected from all of them at once.
  -- A numeral offers none and takes the carrier the others elect.
  let determined := inferred.filterMap fun (tree, _, ty) =>
    if tree.formula matches .numeral _ then none else some (ty, tree.operands.map OperandTree.span)
  let some (_,_,firstType) := inferred[0]? | throw (.noVerdict "missing initial operand")
  let carrier ← if determined.isEmpty then pure firstType else
    match ← c.electCarrier (← offerCarriers #[] (determined.map Prod.fst)) with
    | some carrier => pure carrier
    | none => throw (.refused (← c.incompatibleCarriers determined))
  -- A coercion's refusal points at the first operand written at the elected carrier.
  let witness := (← determined.findM? fun (ty, _) => do
    if ← c.convertsTo ty carrier then c.convertsTo carrier ty else pure false).bind Prod.snd
  let values ← inferred.mapM fun (tree, term, ty) => do
    if ← ty.sameErasure carrier then return term
    elaborateFormula c tree (some carrier) witness
  if h : 2 ≤ values.size then
    return ⟨values.size - 1, by omega, ⟨values, by omega⟩, carrier⟩
  else throw (.noVerdict "missing initial equality operands")

end ArtaEngine.Modules
