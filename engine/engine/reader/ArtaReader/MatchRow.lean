module
public import ArtaReader.RowAdmission

/-!
# Typeclass Row Pattern Matching and Level Instantiation

Matches an admitted row's head patterns and independent universe levels against a concrete
typeclass query (`matchCheckedRowInputs`), yielding a partial `Substitution Δ Γ` ready to drive
guard resolution in `Resolve.lean`.

**Design choices:**
- **First-order matching plus rigid coordinate families.** `matchTerm` handles structural matching
  over scoped `Term`s, capturing a coordinate family `F i` under a `Π` as a lambda over the rigid
  coordinate (`PatternScope.under`), treating proof-valued slots with proof irrelevance (marking
  `checkProofSlots := true` for post-guard rechecking), and inverting top-level `n + c` offsets
  against closed natural literals `k` (recording `naturalLimit := min k` for literal descent).
- **Type-directed universe recovery (`matchTypeLevels`, `applyDeclaration`).** After matching input
  terms, `matchCheckedRowInputs` inspects each captured argument's actual type against its formal
  type to recover universe parameters hidden inside `max`/`imax` expressions without ever solving
  data variables from annotations.
-/
public section
namespace ArtaReader.RowAdmission
open Lean

/-- Partial instantiation from a row's formal binders `Δ` and universe `parameters` into a query
context `Γ`, plus literal-descent bounds and proof-slot recheck flags. -/
structure Substitution (Δ Γ : Binders) where
  arguments : Var Δ → Option (Term Γ) := fun _ => none
  parameters : List Name := []
  levels : List (Name × Level) := []
  /-- Any natural premise following an inverse binding must be below every
  literal at which the row obtained such a binding. -/
  naturalLimit : Option Nat := none
  /-- A proof occurrence was captured without inspecting its path. Check the
  complete specialized key, including its proposition, after solving guards. -/
  checkProofSlots : Bool := false

def Substitution.level (s : Substitution Δ Γ) (u : Level) : Read Level := do
  for n in s.parameters do
    if (Level.param n).occurs u && (s.levels.lookup n).isNone then
      throw s!"undetermined row universe {n}"
  return u.substParams (fun n => s.levels.lookup n)

/-- Guards may use exactly the arguments determined so far. -/
def Substitution.apply (s : Substitution Δ Γ) (t : Term Δ) : Read (Term Γ) :=
  let ops : Term.SubstOps Read := {
    level := s.level
    apply := fun f a written => match f with
      | .lam _ _ body _ => body.instantiate a
      | _ => .app f a written }
  t.substM ops fun v =>
    (s.arguments v).elim (throw s!"undetermined row parameter {v.val}") pure

-- A failed match can try another row. Exhausting the level walk must stop the lookup.
private abbrev Match (Δ Γ : Binders) := StateT (Substitution Δ Γ) (OptionT FormulaRead)

/-- Repeated occurrences must have the same scoped spelling. -/
def Substitution.capture (s : Substitution Δ Γ) (i : Var Δ) (value : Term Γ) :
    Option (Substitution Δ Γ) := do
  if let some previous := s.arguments i then
    guard (previous == value)
    return s
  return {s with arguments := fun j => if j == i then some value else s.arguments j}

private def matchLevel (params : List Name) : Level → Level → Match Δ Γ Unit
  | .param n, v => do
    if params.contains n then
      let s ← get
      if let some u := s.levels.lookup n then guard (u.isEquiv v)
      else set {s with levels := (n,v) :: s.levels}
    else guard ((Level.param n).isEquiv v)
  | .succ u, actual => do
    let some v ← Term.typeUniverse? actual | failure
    matchLevel params u v
  | .max u₁ u₂, .max v₁ v₂ | .imax u₁ u₂, .imax v₁ v₂ => do
    matchLevel params u₁ v₁
    matchLevel params u₂ v₂
  | u, v => guard (u.isEquiv v)

/-- The type of a captured parameter determines universes even when the key
contains only their maximum, e.g. the domain and codomain of a Π. Traversing
annotations binds levels only; an annotation cannot determine a data slot. -/
private def matchTypeLevels (params : List Name) : Term Θ → Term Ξ → Match Δ Γ Unit
  | .sort u, .sort v => matchLevel params u v
  | .const n us, .const m vs => do
    if n == m then
      guard (us.length == vs.length)
      (us.zip vs).forM fun (u,v) => matchLevel params u v
  | .app f a _, .app g b _ => matchTypeLevels params f g *> matchTypeLevels params a b
  | .forallE _ d t _, .forallE _ e v _ | .lam _ d t _, .lam _ e v _ =>
    matchTypeLevels params d e *> matchTypeLevels params t v
  | .letE _ a v t _, .letE _ b w u _ =>
    matchTypeLevels params a b *> matchTypeLevels params v w *> matchTypeLevels params t u
  | .proj n i v, .proj m j w => if n == m && i == j then matchTypeLevels params v w else pure ()
  | _, _ => pure ()

/-- Determine a constant's level arguments from its dependent telescope and
the supplied terms. Data variables are never solved from a domain annotation. -/
def applyDeclaration (ctx : Context Γ) (n : Name) (args : List (Term Γ)) : Read (Term Γ) :=
  (FormulaRead.result inferLevels).mapError fun | .refused why | .noVerdict why => why
where
  inferLevels : FormulaRead (Term Γ) := do
    let some sig := ctx.sigs[n]? | throw (.refused s!"absent declaration {n}")
    -- The declaration's levels and the caller's levels have separate scopes.
    let params := sig.levels.zipIdx.map fun (_,i) => Name.num `Arta.RowUniverse i
    let mut s : Substitution [] Γ := {parameters := params}
    let mut ty : Term Γ := sig.type.atLevels (sig.levels.zip (params.map .param))
    for a in args do
      let .forallE _ dom body _ := unwrapType ty | throw (.refused s!"excess argument to {n}")
      let some (_,next) ← ((matchTypeLevels params (unwrapType dom) (unwrapType (← ctx.typeOf a))).run s).run
        | throw (.refused s!"incompatible universe for {n} at {ctx.operand a}")
      s := next
      ty := body.instantiate a
    let levels ← params.mapM fun p => s.level (.param p)
    return (Term.const n levels).apps args.toArray

private abbrev VariableMatcher (m : Type → Type) (Θ Γ : Binders) := Var Θ → Term Γ → m Unit

private def beneath [Monad m] [Alternative m] (capture : VariableMatcher m Θ Γ)
    (p q : Binder) : VariableMatcher m (p :: Θ) (q :: Γ) :=
  Var.split (fun t => guard (t == .var 0)) fun i t => do
    let some outer := t.dropNewest | failure
    capture i outer

/-- Under a Π, `B i` captures the lambda over the actual rigid coordinate.
This also works inside rigid constructors in its codomain. -/
private structure PatternScope (m : Type → Type) (Θ Γ : Binders) where
  variableAt : VariableMatcher m Θ Γ
  proofVariableAt : VariableMatcher m Θ Γ
  proofMatched : m Unit
  query : Option (Context Γ)
  familyAt : Var Θ → Option (Term Γ → m Unit) := fun _ => none
  rowVar : Var Θ → Bool

private def PatternScope.under [Monad m] [Alternative m] (s : PatternScope m Θ Γ)
    (p q : Binder) (domain : Term Γ) (coordinate : Bool) (bi : BinderInfo)
    (value : Option (Term Γ × Bool) := none) : PatternScope m (p :: Θ) (q :: Γ) where
  variableAt := beneath s.variableAt p q
  proofVariableAt := Var.split (fun _ => pure ()) fun i t => do
    let some outer := t.dropNewest | failure
    s.proofVariableAt i outer
  query := s.query.map (·.underBinder q domain bi value)
  proofMatched := s.proofMatched
  rowVar := Var.split false s.rowVar
  familyAt := Var.split none fun i =>
    if coordinate && s.rowVar i then some fun body => s.variableAt i (.lam q domain body .default)
    else none

private def PatternScope.proof [Monad m] (s : PatternScope m Θ Γ) (p : Term Θ) (actual : Term Γ) : m Unit := do
  s.proofMatched
  if let .var i := p then
    if s.rowVar i then s.proofVariableAt i actual

private def matchTerm {m : Type → Type} [Monad m] [Alternative m]
    (levels : Level → Level → m Unit) (scope : PatternScope m Θ Γ) :
    Term Θ → Term Γ → m Unit
  | .var i, t => scope.variableAt i t
  | .const n us, .const k vs => do
    guard (n == k && us.length == vs.length)
    (us.zip vs).forM fun (u,v) => levels u v
  | .sort u, .sort v => levels u v
  | .lit a, .lit b => guard (a == b)
  | .app f a _, actual => do
    if let .var v := f then
      if scope.rowVar v then
        let some family := scope.familyAt v | failure
        let .var coordinate := a | failure
        guard (coordinate.val == 0)
        return ← family actual
    if let .lit (.natVal k) := actual then
      return ← guard (Canonical.closedNaturalIndex? (.app f a) == some k)
    let .app g b _ := actual | failure
    matchTerm levels scope f g
    if scope.query.any fun c => ((c.typeOf g).toOption.map unwrapType).any fun
        | .forallE _ d _ _ => Canonical.proofDomain c d
        | _ => false then
      return ← scope.proof a b
    matchTerm levels scope a b
  | .proj n i a, .proj k j b => do
    guard (n == k && i == j)
    matchTerm levels scope a b
  | .forallE p dom body bi, .forallE q actual result bj => do
    guard (bi == bj)
    matchTerm levels scope dom actual
    matchTerm levels (scope.under p q actual true bj) body result
  | .lam p dom body bi, .lam q actual result bj => do
    guard (bi == bj)
    matchTerm levels scope dom actual
    matchTerm levels (scope.under p q actual false bj) body result
  | .letE p dom val body d, .letE q actual v result d' => do
    guard (d == d')
    matchTerm levels scope dom actual
    matchTerm levels scope val v
    matchTerm levels (scope.under p q actual false .default (some (v,d'))) body result
  | _, _ => failure
termination_by structural pattern _ => pattern

/-- Only the pattern telescope is instantiated. The caller gives the complete
ordered vectors of inputs and independent levels; outputs are handled after lookup. -/
def matchCheckedRowInputs (params : List Name) (patterns : List (Term Δ)) (inputs : List (Term Γ))
    (patternLevels actualLevels : List Level := [])
    (types : Option (Context Δ × Context Γ) := none) (wholeInputs : List (Term Γ) := inputs)
    (rigidSuffix : Nat := 0) (sameInput : Term Γ → Term Γ → Canonical.Check Bool := fun a b => pure (a == b)) :
    Canonical.Check (Option (Substitution Δ Γ)) := FormulaRead.result do
  unless patterns.length == inputs.length && patternLevels.length == actualLevels.length do
    throw (.refused "row and class key have different arities")
  let closed := wholeInputs.all fun t => (t.renameM (m := Option) (Δ := []) (fun _ => none)).isSome
  let solve : Match Δ Γ Unit := do
    for (p,t) in patterns.zip inputs do
      let scope : PatternScope (Match Δ Γ) Δ Γ := {
        rowVar := fun i => i.rev.val ≥ rigidSuffix
        query := types.map Prod.snd
        proofMatched := modify fun s => {s with checkProofSlots := true}
        proofVariableAt := fun i x => do
          let s ← get
          if (s.arguments i).isNone then
            let some next := s.capture i x | failure
            set next
        variableAt := fun i x => do
          if i.rev.val < rigidSuffix then
            let .var j := x | failure
            return ← guard (i.rev.val == j.rev.val)
          let s ← get
          if let some previous := s.arguments i then
            if previous == x then return
            return ← guard (← liftM (sameInput previous x))
          let some next := s.capture i x | failure
          set next }
      -- Only a whole input can supply the literal bound for the row's premises.
      if let .lit (.natVal k) := t then
        if let some (n,offset) := Canonical.naturalOffset? p then
          guard (closed && scope.rowVar n && offset ≤ k)
          let value := Literal.natVal (k - offset)
          let specialized := p.subst fun i => if i == n then .lit value else .var i
          guard (Canonical.closedNaturalIndex? specialized == some k)
          scope.variableAt n (.lit value)
          modify fun s => {s with naturalLimit := some (s.naturalLimit.elim k (min k))}
          continue
      if scope.query.any (fun c => (c.typeOf t).toOption.any (Canonical.proofDomain c)) then
        scope.proof p t
      else matchTerm (matchLevel params) scope p t
  let some (_,matched) ← (solve.run {parameters := params}).run | return none
  let mut known := matched
  if let some (formals, ctx) := types then
    for i in List.finRange Δ.length do
      if let some value := known.arguments i then
        let t ← liftM (ctx.typeOf value)
        let some (_,next) ← ((matchTypeLevels params (formals.lookup i).type t).run known).run | return none
        known := next
  let fixLevels : Match Δ Γ Unit := (patternLevels.zip actualLevels).forM fun (u,v) => do
    let s ← get
    match s.level u with
    | .ok determined => guard (determined.isEquiv v)
    | .error _ => matchLevel params u v
  return (← (fixLevels.run known).run).map Prod.snd

/-- Match scoped spellings without consulting a world. -/
def matchRowInputs (params : List Name) (patterns : List (Term Δ)) (inputs : List (Term Γ))
    (patternLevels actualLevels : List Level := [])
    (types : Option (Context Δ × Context Γ) := none) (wholeInputs : List (Term Γ) := inputs)
    (rigidSuffix : Nat := 0) : Read (Option (Substitution Δ Γ)) :=
  (matchCheckedRowInputs params patterns inputs patternLevels actualLevels types wholeInputs rigidSuffix).mapError fun
    | .refused why | .noVerdict why => why

/-- An output level is either already fixed or binds one whole parameter. -/
def Substitution.returnLevel (s : Substitution Δ Γ) (formal actual : Level) : Read (Substitution Δ Γ) := do
  if let .param n := formal then
    if s.parameters.contains n && (s.levels.lookup n).isNone then
      return {s with levels := (n,actual) :: s.levels}
  unless (← s.level formal).isEquiv actual do throw "incompatible guard output universe"
  return s

end ArtaReader.RowAdmission
