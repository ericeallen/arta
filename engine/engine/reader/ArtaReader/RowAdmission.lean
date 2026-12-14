module
public import ArtaReader.Canonical

/-!
# Typeclass Row Mode and Termination Checking

Checks static admission conditions on typeclass instance rows before they enter the canonical
resolution table:
- **Mode correctness (`ModeCheck`).** Every input to every guard premise, every conclusion output,
  and the emitted template must be determined by the head's inputs, earlier guard outputs, or
  guard witnesses, and no input pattern may be higher-order except a coordinate family applied to
  its rigid `Π` index (`inputShape`).
- **Well-founded descent (`ModeCheck.premise`).** Cross-class premises must strictly decrease in
  the declared class rank vector (`classes`); same-class recursive premises must strictly decrease
  in input node size without increasing any variable's multiplicity, or strictly decrease a closed
  natural offset (`literalDescent`, `belowOffset`) when `needsLiteralMeasure` is enabled.
- **Captured-structure agreement (`Capture`) and typing probes (`templateTyping`).** Ensures a
  structure captured in an input pattern is checked against its elected guard via `Agreement` and
  emits a reflexivity typing probe certifying that the template has the declared result type.
-/
public section
namespace ArtaReader.RowAdmission
open Lean

/-- Mode classification of one argument slot in a typeclass application. -/
inductive Slot (Γ : Binders) where
  | input (value : Term Γ)
  | semiOutput (value : Term Γ)
  | output (value : Term Γ)

structure Application (Γ : Binders) where
  head : Name
  slots : List (Slot Γ)

structure Premise (Γ : Binders) where
  application : Application Γ
  witness : Option (Var Γ) := none

structure Schema (Γ : Binders) where
  source : Name
  head : Application Γ
  guards : List (Premise Γ)
  template : Term Γ

/-- A structure captured in a carrier pattern and the guard that supplies
the same structure. The guard is in scope when checking later premises. -/
structure Capture (Γ : Binders) where
  private mk ::
  captured : Var Γ
  guard : Var Γ

def Capture.atGuard (ctx : Context Γ) (captured guard : Var Γ) : Read (Capture Γ) := do
  let c := ctx.lookup captured
  let g := ctx.lookup guard
  unless guard.val < captured.val && c.info == .instImplicit && g.info == .instImplicit &&
      c.type == g.type do throw "captured structure and later guard must have the same class application"
  return ⟨captured, guard⟩

/-- At admission, use the guard's variable everywhere the matched structure
appears. The lookup obligation below is what licenses this substitution. -/
def Capture.atAdmission (pair : Capture Γ) (t : Term Γ) : Term Γ :=
  t.subst fun i => .var (if i == pair.captured then pair.guard else i)

/-- At lookup, compare the actual captured argument with the elected guard.
The substitution maps the schema's variables into this use's telescope. -/
def Capture.agreement (_pair : Capture Γ) (ctx : Context Δ) (params : List Name)
    (s₀ s : Term Δ) : Read Canonical.Agreement := do
  Canonical.Agreement.between ctx params ⟨← ctx.typeOf s₀, s₀⟩ ⟨← ctx.typeOf s, s⟩

def Capture.obligation (pair : Capture Γ) (ctx : Context Δ) (params : List Name)
    (args : Var Γ → Term Δ) : Read Canonical.Agreement :=
  pair.agreement ctx params (args pair.captured) (args pair.guard)

/-- The verified checker must type the template at the *declared* result.
Its reflexivity theorem is well formed only when the template has that type. -/
def templateTyping (ctx : Context Γ) (params : List Name) (result template : Term Γ) :
    Read Canonical.ReflDecl := do
  let u ← ctx.sortOf result
  let proof := (Term.const `Eq.refl [u]).apps #[result, template]
  let type := (Term.const `Eq [u]).apps #[result, template, template]
  return ⟨params, ctx.closeType type, ctx.close proof⟩

private structure Size where
  nodes : Nat := 0
  vars : List Nat := []
  deriving Inhabited

private def Size.join (a b : Size) : Size :=
  ⟨a.nodes + b.nodes, a.vars ++ b.vars⟩

/-- Count closed natural sums at their literal size. The index of an outer
variable is independent of the number of binders traversed. -/
private def size (depth : Nat) : Term Γ → Size
  | .var i => ⟨1, if i.val < depth then [] else [i.val - depth]⟩
  | .const .. | .sort _ | .lit _ => ⟨1, []⟩
  | t@(.app f a _) =>
    if (Canonical.closedNaturalIndex? t).isSome then ⟨1, []⟩
    else (⟨1, []⟩ : Size).join ((size depth f).join (size depth a))
  | .forallE _ t b _ | .lam _ t b _ =>
    (⟨1, []⟩ : Size).join ((size depth t).join (size (depth+1) b))
  | .letE _ t v b _ =>
    (⟨1, []⟩ : Size).join ((size depth t).join ((size depth v).join (size (depth+1) b)))
  | .proj _ _ e => (⟨1, []⟩ : Size).join (size depth e)

def Application.inputs (a : Application Γ) : List (Term Γ) := a.slots.filterMap fun
  | .input t | .semiOutput t => some t
  | .output _ => none

private def Application.inputSize (a : Application Γ) (depth := 0) : Size :=
  a.inputs.foldl (fun sum t => sum.join (size depth t)) {}

private def output (known : List Nat) (depth : Nat) (t : Term Γ) : Read (List Nat) := do
  if let .var v := t then
    if v.val ≥ depth then return (v.val - depth) :: known
  unless (size depth t).vars.all known.contains do throw s!"output would invert {t.locator}"
  return known

/-- The sole variable function pattern is a coordinate family at the rigid
index of its Π. All other pattern heads are rigid after substitution. -/
private def inputShape (depth : Nat) (coordinate : Bool) : Term Γ → Bool
  | .var _ | .sort _ | .const .. | .lit _ => true
  | .app f a _ => Id.run do
    if let .var head := f.getAppFn then
      if head.val ≥ depth then
        return coordinate && (f matches .var _) && (match a with | .var x => x.val == 0 | _ => false)
    return inputShape depth coordinate f && inputShape depth coordinate a
  | .forallE _ d body _ => inputShape depth coordinate d && inputShape (depth + 1) true body
  | .lam _ d body _ => inputShape depth coordinate d && inputShape (depth + 1) false body
  | .letE _ d v body _ =>
    inputShape depth coordinate d && inputShape depth coordinate v && inputShape (depth + 1) false body
  | .proj _ _ a => inputShape depth coordinate a

private def rank (classes : List Name) (n : Name) : Read Nat :=
  (classes.idxOf? n).elim (throw s!"unranked class {n}") pure

/-- Running mode-and-descent state threaded left to right across a row's guard premises. -/
structure ModeCheck (Γ : Binders) where
  private mk ::
  source : Name
  head : Application Γ
  private classes : List Name
  determined : List Nat
  private literalBounds : List (Var Γ × Nat)
  needsLiteralMeasure : Bool := false

def ModeCheck.begin (classes : List Name) (source : Name) (head : Application Γ)
    (withLiteralMeasure := false) : Read (ModeCheck Γ) := do
  let _ ← rank classes head.head
  unless head.inputs.all (inputShape 0 false) do throw s!"{source}: higher-order input pattern"
  let bounds := if withLiteralMeasure then head.inputs.filterMap Canonical.naturalOffset? else []
  return ⟨source, head, classes, head.inputSize.vars, bounds, false⟩

def ModeCheck.known (s : ModeCheck Γ) (depth : Nat) (t : Term Θ) : Bool :=
  (size depth t).vars.all s.determined.contains

/-- A premise must be below `n + c` for every natural value of the row formal
`n`. Each closed summand spends part of `c`. What remains can be a literal
or a single occurrence of that same formal. -/
private def belowOffset (formal offset : Nat) (t : Term Θ) : Bool := Id.run do
  if let some k := Canonical.closedNaturalIndex? t then return k < offset
  match t with
  | .var i => return i.val == formal && 0 < offset
  | .app (.app f a _) b _ =>
    unless Canonical.isNaturalAddition f do return false
    if let some k := Canonical.closedNaturalIndex? b then return belowOffset formal (offset - k) a
    if let some k := Canonical.closedNaturalIndex? a then return belowOffset formal (offset - k) b
    return false
  | _ => return false

private def ModeCheck.literalDescent (s : ModeCheck Γ) (ctx : Option (Context Θ)) (depth : Nat)
    (p : Application Θ) : Read Bool := do
  if s.literalBounds.isEmpty then return false
  let some ctx := ctx | throw s!"{s.source}: literal descent requires the premise telescope"
  let indices ← p.inputs.filterM fun t => return (← ctx.typeOf t).isConstOf `Nat
  for t in indices do
    for (i,c) in s.literalBounds do
      unless belowOffset (i.val + depth) c t do
        throw s!"{s.source}: premise {p.head} index {ctx.operand t} fails strict literal descent below local {i.rev.val} + {c}"
  return !indices.isEmpty

/-- The depth counts rigid coordinates opened since the row telescope. Only an
outer variable can be determined by a guard's output. -/
def ModeCheck.premise (s : ModeCheck Γ) (depth : Nat) (p : Application Θ)
    (witness : Option (Var Γ)) (ctx : Option (Context Θ) := none) : Read (ModeCheck Γ) := do
  let ps := p.inputSize depth
  let numeric ← s.literalDescent ctx depth p
  let mut literalMeasure := s.needsLiteralMeasure
  if s.head.head != p.head then
    unless (← rank s.classes p.head) < (← rank s.classes s.head.head) do
      throw s!"{s.source}: class dependency {s.head.head} → {p.head} does not decrease"
  else
    let hs := s.head.inputSize
    unless ps.nodes < hs.nodes && ps.vars.all (fun v => ps.vars.count v <= hs.vars.count v) do
      unless numeric do
        throw s!"{s.source}: same-class premise {p.head} fails strict input descent (literal descent requires a top-level natural index)"
      literalMeasure := true
  unless ps.vars.all s.determined.contains do throw s!"{s.source}: undetermined input to {p.head}"
  let mut known := s.determined
  for slot in p.slots do
    if let .output t := slot then known ← output known depth t
  return {s with determined := witness.elim known (fun i => i.val :: known), needsLiteralMeasure := literalMeasure}

def ModeCheck.finish (s : ModeCheck Γ) (template : Term Γ) : Read Unit := do
  for slot in s.head.slots do
    if let .output t := slot then
      unless s.known 0 t do throw s!"{s.source}: undetermined conclusion output {t.locator}"
  unless s.known 0 template do throw s!"{s.source}: undetermined template"

/-- A checked rank vector supplies a strict class order. The same-class rule
also bounds every variable's multiplicity, so substituting larger inputs cannot
reverse the decrease. Output slots never contribute to the termination measure. -/
def checkTermModesAndDescent (classes : List Name) (r : Schema Γ) : Read Unit := do
  let mut s ← ModeCheck.begin classes r.source r.head
  for premise in r.guards do
    s ← s.premise 0 premise.application premise.witness
  s.finish r.template
end ArtaReader.RowAdmission
