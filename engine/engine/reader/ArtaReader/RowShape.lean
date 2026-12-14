module
public import ArtaReader.Resolve

/-!
# Typeclass Signatures and Ordinary-Row Shaping

Extracts class calling conventions (`ClassSignature`: parameter modes `input`/`semiOutput`/`output`
from `outParam`/`semiOutParam` annotations, plus output-only universe parameter positions) and
converts Lean declaration signatures into `Ordinary` resolution rows (`shapeOrdinary`,
`shapeAdapted`) with every `[inst]` binder turned into an explicit directed `Guard`.
-/
public section
namespace ArtaReader.Canonical
open Lean RowAdmission

/-- Parameter mode of a typeclass argument (`outParam` → `.output`, `semiOutParam` →
`.semiOutput`, otherwise `.input`). -/
inductive Mode where
  | input | semiOutput | output
  deriving BEq, Repr

structure ClassSignature where
  modes : List Mode
  outputUniversePositions : List Nat := []

/-- Read the annotations on a checked class telescope. A universe that occurs
only in output parameter types is determined with those outputs. -/
def ClassSignature.fromSignature (s : Signature) : ClassSignature := Id.run do
  let (modes, inputs, outputs) := scan s.type
  let positions := s.levels.zipIdx.filterMap fun (n,i) =>
    if outputs.contains n && !inputs.contains n then some i else none
  return ⟨modes, positions⟩
where
  scan {Γ : Binders} : Term Γ → List Mode × List Name × List Name
    | .forallE _ domain body _ =>
      let (modes,ins,outs) := scan body
      let levels := termLevels false domain
      if domain.isAppOf `outParam then (.output :: modes, ins, levels ++ outs)
      else ((if domain.isAppOf `semiOutParam then .semiOutput else .input) :: modes, levels ++ ins, outs)
    | _ => ([],[],[])

abbrev Classes := Std.HashMap Name ClassSignature

def Classes.head (cs : Classes) (e : Term Γ) : Read (Head Γ) := do
  let .const n us := e.getAppFn | throw s!"expected a declared class at {e.locator}"
  let some c := cs[n]? | throw s!"no class convention for {n}"
  let args := e.getAppArgs.toList
  unless c.modes.length == args.length do throw s!"wrong class arity at {e.locator}"
  return {head := n, universes := us, outputUniversePositions := c.outputUniversePositions,
          slots := (c.modes.zip args).map fun (m,t) => match m with
            | .input => .input t | .semiOutput => .semiOutput t | .output => .output t}

/-- Reassemble the result to be checked by the kernel. An output parameter
can precede an input, as it does for Membership. -/
def Classes.resultType (cs : Classes) (k : Key Γ) (c : Candidate k) : Read (Term Γ) := do
  let some shape := cs[k.className]? | throw s!"no class convention for {k.className}"
  let merge {α : Type} (output : List Bool) (ins outs : List α) : Read (List α) := do
    let mut inputs := ins
    let mut outputs := outs
    let mut args := []
    for flag in output do
      if flag then
        let x :: rest := outputs | throw s!"missing output of {k.className}"
        outputs := rest
        args := x :: args
      else
        let x :: rest := inputs | throw s!"missing input to {k.className}"
        inputs := rest
        args := x :: args
    unless inputs.isEmpty && outputs.isEmpty do throw s!"excess arguments to {k.className}"
    return args.reverse
  let slots := List.range (k.independentLevels.length + c.outputLevels.length)
  let levels ← merge (slots.map shape.outputUniversePositions.contains) k.independentLevels c.outputLevels
  let args ← merge (shape.modes.map (· == .output)) k.inputs c.outputs
  return (Term.const k.className levels).apps args.toArray

def Classes.guard (cs : Classes) : Term Γ → Read (Guard Γ)
  | .forallE b d t bi => do return .all b d (← cs.guard t) bi
  | e => Guard.atom <$> cs.head e

private def marked (target : Name) : Term Γ → Bool
  | .const n _ => n == target
  | .var _ | .sort _ | .lit _ => false
  | .app f x _ => marked target f || marked target x
  | .forallE _ d body _ | .lam _ d body _ => marked target d || marked target body
  | .letE _ t v body _ => marked target t || marked target v || marked target body
  | .proj _ _ t => marked target t

/-- Read binders in their declared order. A source with a different premise
order (such as the scalar-tag adaptor) supplies its directed guards separately. -/
private def shapeConvention (sigs : Signatures) (cs : Classes) (origin : Owner) (n : Name)
    (signature : Signature) : Read Ordinary := do
  if marked `autoParam signature.type then throw s!"autoParam in {n}"
  let params := signature.levels
  let rec openRow {Δ : Binders} (ctx : Context Δ) (t value : Term Δ)
      (witnesses : List (Var Δ)) : Read Ordinary := do
    match t with
    | .forallE b d body bi =>
      let inner ← if bi == .instImplicit then ctx.underGuard b d else pure (ctx.underBinder b d bi)
      let seen := witnesses.map Fin.succ
      let guards := if bi == .instImplicit then (0 : Var (b :: Δ)) :: seen else seen
      openRow inner body (.app (value.weaken b) (.var 0)) guards
    | t =>
      let guards ← witnesses.reverse.mapM fun i => do
        return (⟨← cs.guard (ctx.lookup i).type, i⟩ : DirectedGuard Δ)
      return {binders := Δ, formals := ctx, params, head := ← cs.head t, guards, origin, template := value}
  openRow (.empty sigs) signature.type (.const n (params.map .param)) []

/-- Builds an `Ordinary` row directly from declaration `n`'s signature in `sigs`, turning each
`.instImplicit` binder into a guard and rejecting any `autoParam`. -/
def shapeOrdinary (sigs : Signatures) (cs : Classes) (origin : Owner) (n : Name) : Read Ordinary := do
  let some signature := sigs[n]? | throw s!"unknown ordinary registration {n}"
  shapeConvention sigs cs origin n signature

/-- A published adaptor may make a premise explicit or spell a class alias
at its target. Check both complete types before shaping the original name. -/
def shapeAdapted (sigs : Signatures) (cs : Classes) (origin : Owner) (n : Name) (s : Signature)
    (verify : Agreement → Check Unit) : Check Ordinary := do
  let some original := sigs[n]? | throw (.refused s!"unknown ordinary registration {n}")
  if marked `autoParam original.type then throw (.refused s!"autoParam in {n}")
  unless original.levels.length == s.levels.length do throw (.refused s!"changed universe arity at {n}")
  let ctx := Context.empty sigs
  let before := original.type.atLevels (original.levels.zip (s.levels.map .param))
  let pair ← (do
    Agreement.between ctx s.levels ⟨← ctx.typeOf before,before⟩ ⟨← ctx.typeOf s.type,s.type⟩).mapError Error.refused
  verify pair
  (shapeConvention sigs cs origin n s).mapError Error.refused

end ArtaReader.Canonical
