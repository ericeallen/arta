module
public import ArtaReader.World
public import ArtaReader.Canonical

public section
namespace ArtaReader
open Lean

/-- A parameter either comes from a particular written operand, from the
other type constraints, or from the instances in the current world. -/
inductive ParamSource (arity : Nat) where
  | field (ordinal : Fin arity) | infer | instanceArg
  deriving BEq, Repr

structure TemplateParam (arity : Nat) where
  source : ParamSource arity
  domain : Expr

/-- The closed template of a named operation. Its telescope comes from the
kernel declaration; the field map belongs to the notation declaration. -/
structure Template (arity : Nat) where
  private mk ::
  head : Name
  levels : List Name
  params : List (TemplateParam arity)
  result : Expr
  /-- A checked template keeps the closed abstraction verified at declaration time. -/
  body : Option ClosedExpr

namespace Template

def ofHead (sigs : Signatures) (head : Name) (type : ClosedExpr) (sources : List (ParamSource n)) :
    Read (Template n) := do
  let some sig := sigs[head]? | throw s!"template head absent from the kernel interface: {head}"
  unless sameInterface sig.type.raw type.raw do throw s!"template type differs from the kernel declaration of {head}"
  if sig.forbiddenBinder then throw s!"forbidden autoParam or optParam in the type of {head}"
  unless ← sigs.dataHead head do throw s!"unavailable template head: {head}"
  let fields := sources.filterMap (fun | .field i => some i.val | _ => none)
  unless fields.mergeSort == List.range n do throw "each written field must occur once in the parameter map"
  let mut t := sig.type.raw
  let mut params := []
  for s in sources do
    let .forallE _ dom body _ := t | throw "template has fewer parameters than its notation"
    params := ⟨s, dom⟩ :: params
    t := body
  return ⟨head, sig.levels, params.reverse, t, none⟩

/-- A shaped private definition has its complete value in the kernel challenge.
Compare the declaration-site abstraction, including binder annotations, before
it can be invoked by a later row. References under its lambdas are positional. -/
def ofBody (sig : Signature) (sigs : Signatures) (owner : Name) (type body : ClosedExpr) (sources : List (ParamSource n)) :
    Read (Template n) := do
  let name := owner.str "_template"
  let some value := sig.templateBody | throw s!"no transparent template definition at {name}"
  let some current := sigs[name]? | throw s!"template head absent from the kernel interface: {name}"
  unless current.levels == sig.levels && current.type.raw.equal sig.type.raw &&
      current.templateBody.any (fun b => b.raw.equal value.raw) do
    throw s!"checked template differs from the current signature: {name}"
  unless sig.type.raw.equal type.raw && value.raw.equal body.raw do
    throw s!"frozen template type or value differs at {name}"
  if sig.valueUsesForbiddenParam || current.valueUsesForbiddenParam then
    throw s!"forbidden autoParam or optParam in the value of {name}"
  if sig.forbiddenBinder then throw s!"forbidden autoParam or optParam in the type of {name}"
  let t ← ofHead sigs name type sources
  let mut expr := body.raw
  let mut telescope := type.raw
  for _ in sources do
    let .lam _ d b bi := expr | throw "the template does not abstract every parameter"
    let .forallE _ expected rest info := telescope | throw "missing template parameter type"
    unless info == bi && sameInterface d expected do throw "template abstraction differs from its parameter type"
    expr := b
    telescope := rest
  for (param, i) in sources.zipIdx do
    if let .field f := param then
      unless expr.hasLooseBVar (sources.length - (i + 1)) do throw s!"unused written field {f.val + 1} in {name}"
  return {t with body := some body}

private structure Solution (Γ : Binders) where
  args : Std.HashMap Nat (Term Γ) := {}
  levels : Std.HashMap Name Level := {}

private abbrev Solve (Γ : Binders) := StateT (Solution Γ) Search

private def bindArg (i : Nat) (v : Term Γ) : Solve Γ Unit := do
  if let some old := (← get).args[i]? then
    unless old.sameType v do throw s!"conflicting types or values for template parameter {i+1}"
  else modify fun s => {s with args := s.args.insert i v}

private def matchLevel (parameters : List Name) : Level → Level → Solve Γ Unit
  | .param p, v => do
    if !parameters.contains p then throw "undeclared template universe"
    if let some u := (← get).levels[p]? then
      unless u.isEquiv v do throw "inconsistent template universes"
    else modify fun s => {s with levels := s.levels.insert p v}
  | .succ p, .succ v => matchLevel parameters p v
  | .max a b, .max x y | .imax a b, .imax x y => matchLevel parameters a x *> matchLevel parameters b y
  | .zero, .zero => pure ()
  | _, _ => throw "different universe expressions"

private def matchType (levels : List Name) (prefixSize : Nat) (depth : Nat) :
    Expr → Expr → Solve Γ Unit
  | .bvar i, x => do
    if i < depth then
      unless x == .bvar i do throw "different bound variables in template type"
    else
      unless i - depth < prefixSize do throw "loose index in template type"
      bindArg (prefixSize - 1 - (i - depth)) (← liftM (Term.fromWire Γ x))
  | .sort p, .sort v => matchLevel levels p v
  | .const p us, .const q vs => do
    unless p == q && us.length == vs.length do throw s!"template expects {p}, found {q}"
    (us.zip vs).forM fun (u,v) => matchLevel levels u v
  | .app p a, .app q b => matchType levels prefixSize depth p q *> matchType levels prefixSize depth a b
  | .forallE _ p a i, .forallE _ q b j | .lam _ p a i, .lam _ q b j => do
    unless i == j do throw "different binder visibility in template type"
    matchType levels prefixSize depth p q *> matchType levels prefixSize (depth+1) a b
  | .letE _ p a b d, .letE _ q x y e => do
    unless d == e do throw "different local definitions in template type"
    matchType levels prefixSize depth p q
    matchType levels prefixSize depth a x
    matchType levels prefixSize (depth+1) b y
  | .proj n i p, .proj m j q => do
    unless n == m && i == j do throw "different projections in template type"
    matchType levels prefixSize depth p q
  | .lit a, .lit b => unless a == b do throw "different literals in template type"
  | _, _ => throw "operand type does not match template telescope"

private def levelAt (s : Solution Γ) : Level → Option Level
  | .param n => s.levels[n]?
  | .zero => some .zero
  | .succ u => .succ <$> levelAt s u
  | .max u v => return .max (← levelAt s u) (← levelAt s v)
  | .imax u v => return .imax (← levelAt s u) (← levelAt s v)
  | .mvar _ => none

/-- Fill earlier telescope parameters. Under a binder its own indices stay bound.
Assigned terms are scoped in Γ and cannot depend on that internal binder. -/
private def fill (s : Solution Γ) (prefixSize depth : Nat) : Expr → Option Expr
  | .bvar i =>
    if i < depth then some (.bvar i)
    else if i-depth < prefixSize then (s.args[prefixSize - 1 - (i-depth)]?).map Term.toWireExpr
    else none
  | .sort u => .sort <$> levelAt s u
  | .const n us => .const n <$> us.mapM (levelAt s)
  | .app f a => return .app (← fill s prefixSize depth f) (← fill s prefixSize depth a)
  | .forallE n t b bi => return .forallE n (← fill s prefixSize depth t) (← fill s prefixSize (depth+1) b) bi
  | .lam n t b bi => return .lam n (← fill s prefixSize depth t) (← fill s prefixSize (depth+1) b) bi
  | .letE n t v b d =>
    return .letE n (← fill s prefixSize depth t) (← fill s prefixSize depth v) (← fill s prefixSize (depth+1) b) d
  | .proj n i e => return .proj n i (← fill s prefixSize depth e)
  | .lit v => some (.lit v)
  | .mdata _ e => fill s prefixSize depth e
  | .mvar _ | .fvar _ => none

private def stripOutput (e : Expr) : Expr :=
  if e.isAppOfArity `outParam 1 || e.isAppOfArity `semiOutParam 1 then e.appArg! else e

private def fixedInstanceAt (c : Context Γ) (t : Template n) (index : Nat) (domain : Expr)
    (s : Solution Γ) : Search (Option (Term Γ × Solution Γ)) := do
  let .const cls _ := domain.getAppFn | throw "instance parameter does not have a class head"
  let args := domain.getAppArgs
  let localCandidate ← match args.mapM (fill s index 0) with
    | some inputs => c.localInstance cls (← inputs.mapM (Term.fromWire Γ))
    | none => pure none
  let inst ← match localCandidate with
    | some localArg => pure (some localArg)
    | none => do
      let some input := args[0]?.bind (fill s index 0) | pure none
      let carrier ← Term.fromWire Γ input
      if cls == innerClass then some <$> c.innerSpace carrier
      else if cls == vectorClass then some <$> c.vectorSpace carrier
      else if cls == `Arta.Standing.Scalars then some <$> c.scalars (← c.vectorSpace carrier)
      else if cls == `AddCommMonoid then some <$> c.operation cls carrier
      else pure none
  let some d := inst | return none
  let (_, state) ← (matchType t.levels index 0 domain (← c.typeOf d).toWireExpr).run s
  return some (d, state)

/-- At a template binder, the current world may infer outputs after the inputs
are determined. An absent input defers this binder to the next field pass. -/
abbrev TemplateInstance (Γ : Binders) (m : Type → Type := Canonical.Check) :=
  Name → List (Option Level) → List (Option (Term Γ)) → m (Option (Term Γ))

variable {m : Type → Type} [Monad m] [MonadExceptOf String m]
  [MonadLiftT Read m] [MonadLiftT Search m] [MonadLiftT SearchWork m]

private def instanceAt (c : Context Γ) (t : Template n) (index : Nat) (domain : Expr)
    (s : Solution Γ) (resolve : Option (Context Γ → TemplateInstance Γ m)) : m (Option (Term Γ × Solution Γ)) := do
  let some elect := resolve | return ← fixedInstanceAt c t index domain s
  let .const cls us := domain.getAppFn | throw "instance parameter does not have a class head"
  let args ← domain.getAppArgs.toList.mapM fun a => (fill s index 0 a).mapM (fun e => liftM (Term.fromWire Γ e))
  let some value ← elect c cls (us.map (levelAt s)) args | return none
  let (_, state) ← (matchType t.levels index 0 domain (← c.typeOf value).toWireExpr).run s
  return some (value, state)

/-- Resolve a checked telescope from its result and all written fields. A later
operand may supply the type of an earlier numeral. Every completed application
is checked again at its instantiated parameter types in declaration order.

The result gives the emitted call and whether its written notation contains a truth value. -/
def apply (context : m (Context Γ)) (t : Template n) (want : Option (Term Γ))
    (read : Fin n → Option (Term Γ) → m (Term Γ)) (needsType : Fin n → Bool)
    (resolve : Option (Context Γ → TemplateInstance Γ m) := none) : m (Term Γ × Bool) := do
  let mut state : Solution Γ := {}
  if let some dest := want then
    let trial ← liftM (m := SearchWork) ((matchType t.levels t.params.length 0 t.result dest.toWireExpr).run state).run
    if let .ok (_, s) := trial then
      state := s
  let mut checkedFields := []
  let mut defaultNumerals := false
  for _ in [:2*t.params.length+3] do
    let before := (state.args.size, state.levels.size, checkedFields.length)
    for (p, index) in t.params.zipIdx do
      let dom := stripOutput p.domain
      match p.source with
      | .infer => pure ()
      | .field i =>
        if !checkedFields.contains i then
          let expected ← liftM (m := Search) <| (fill state index 0 dom).mapM (Term.fromWire Γ)
          if expected.isSome || !needsType i || defaultNumerals then
            let x ← read i expected
            state := (← (bindArg index x).run state).2
            checkedFields := i :: checkedFields
      | .instanceArg =>
        if state.args[index]?.isNone then
          if let some (arg, s) ← instanceAt (← context) t index dom state resolve then
            state := (← (bindArg index arg).run s).2
      if let some x := state.args[index]? then
        let actual := unwrapType (← (← context).typeOf x)
        state := (← (matchType t.levels index 0 dom actual.toWireExpr).run state).2
    if checkedFields.length == n && state.args.size == t.params.length && state.levels.size == t.levels.length then break
    if before == (state.args.size, state.levels.size, checkedFields.length) then
      if defaultNumerals then break
      defaultNumerals := true
  let c ← context
  let args ← t.params.zipIdx.mapM fun (p, i) => do
    let some a := state.args[i]? | throw s!"no active or inferable argument {i+1} for {t.head}"
    let some dom := fill state i 0 (stripOutput p.domain) | throw "undetermined template domain"
    let expected ← Term.fromWire Γ dom
    unless (unwrapType (← c.typeOf a)).sameType (unwrapType expected) do throw s!"wrong operand type at {t.head}"
    return a
  let us ← t.levels.mapM fun p => (state.levels[p]?).elim (throw "undetermined template universe") pure
  let value ← c.call t.head us args.toArray
  -- A head that is data at its declared universes can still name a proof at these levels.
  if ← c.isProposition (← c.typeOf value) then throw s!"unavailable template head: {t.head}"
  let some body := t.body | return (value, ← liftM (value.denotesTruth c.sigs))
  let expansion := (body.atLevels (t.levels.zip us)).betaArgs args
  return (value, ← liftM (expansion.writesTruth c.sigs))

end Template
end ArtaReader
