module
public import ArtaReader.World
public import ArtaReader.Canonical

/-!
# Notation Templates and Constraint-Driven Argument Solving

Validates book-notation heads (`Template.ofHead`) and checked `_template` definitions
(`Template.ofBody`), then solves their implicit, instance, and written-field arguments at each
call site (`Template.apply`).

**Design choices:**
- **Iterative fixpoint solving without metavariables.** `Template.apply` never allocates Lean
  metavariables; instead it loops up to `2 * params.length + 3` passes, matching expected result
  and parameter types (`matchType`), deferring numerals (`needsType`) until an expected carrier
  appears (or falling back to `defaultNumerals` once progress stalls), and synthesizing typeclass
  arguments via `resolve` or `fixedInstanceAt`.
- **Two-stage safety and V8 truth check.** `ofHead`/`ofBody` reject `autoParam`/`optParam`,
  non-data heads, and unused written fields; `apply` rechecks every instantiated parameter type
  and checks at the instantiated levels that the result is not a proof (`isProposition`) and does
  not hide a truth value (`denotesTruth` / `writesTruth`).
-/

public section
namespace ArtaReader
open Lean

/-- A parameter either comes from a particular written operand, from the
other type constraints, or from the instances in the current world. -/
inductive ParamSource (arity : Nat) where
  | field (ordinal : Fin arity) | infer | instanceArg
  deriving BEq, Repr

/-- One formal parameter of a `Template`: where its value comes from (`source`) and its raw
declaration-site domain expression (`domain`, with de Bruijn indices for earlier parameters). -/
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

/-- Builds a `Template` for a direct declaration head `head`, checking signature agreement, absence
of `autoParam`/`optParam`, `dataHead` status, and that every written field appears once. -/
def ofHead (sigs : Signatures) (head : Name) (type : ClosedExpr) (sources : List (ParamSource n)) :
    Search (Template n) := do
  let some sig := sigs[head]? | throw s!"template head absent from the kernel interface: {head}"
  unless ← sig.type.sameInterface type do throw s!"template type differs from the kernel declaration of {head}"
  if sig.forbiddenBinder then throw s!"forbidden autoParam or optParam in the type of {head}"
  unless ← sigs.dataHead head do throw s!"unavailable template head: {head}"
  let fields := sources.filterMap (fun | .field i => some i.val | _ => none)
  unless fields.mergeSort == List.range n do throw "each written field must occur once in the parameter map"
  let mut t ← liftM sig.type.raw
  let mut params := []
  for s in sources do
    let .forallE _ dom body _ := t | throw "template has fewer parameters than its notation"
    params := ⟨s, dom⟩ :: params
    t := body
  return ⟨head, sig.levels, params.reverse, t, none⟩

/-- A shaped private definition has its complete value in the kernel challenge.
Compare the declaration-site abstraction, including binder annotations, before
it can be invoked by a later row. References under its lambdas are positional. Each comparison is
`Term.sameErasure`, which charges the caller's allowance for every node pair it compares, level
nodes included, and stops at the first difference. -/
def ofBody (sig : Signature) (sigs : Signatures) (owner : Name) (type body : ClosedExpr) (sources : List (ParamSource n)) :
    Search (Template n) := do
  let name := owner.str "_template"
  let some value := sig.templateBody | throw s!"no transparent template definition at {name}"
  let some current := sigs[name]? | throw s!"template head absent from the kernel interface: {name}"
  let sameValue : Search Bool := match current.templateBody with
    | some b => b.sameErasure value
    | none => pure false
  unless ← (pure (current.levels == sig.levels) <&&> current.type.sameErasure sig.type <&&> sameValue) do
    throw s!"checked template differs from the current signature: {name}"
  unless ← (sig.type.sameErasure type <&&> value.sameErasure body) do
    throw s!"frozen template type or value differs at {name}"
  if sig.valueUsesForbiddenParam || current.valueUsesForbiddenParam then
    throw s!"forbidden autoParam or optParam in the value of {name}"
  if sig.forbiddenBinder then throw s!"forbidden autoParam or optParam in the type of {name}"
  let t ← ofHead sigs name type sources
  -- The two spines are walked as terms, each under its own binders. Erasure at 0 commutes with taking
  -- a subterm, so each pair compared is a pair of subterms of the two erasures.
  let mut expr : (Γ : Binders) × Term Γ := ⟨[], body⟩
  let mut telescope : (Δ : Binders) × Term Δ := ⟨[], type⟩
  for _ in sources do
    let ⟨_, .lam _ d inner bi⟩ := expr | throw "the template does not abstract every parameter"
    let ⟨_, .forallE _ expected rest info⟩ := telescope | throw "missing template parameter type"
    let differs := "template abstraction differs from its parameter type"
    unless info == bi do throw differs
    unless ← d.sameInterface expected do throw differs
    expr := ⟨_, inner⟩
    telescope := ⟨_, rest⟩
  let remaining ← liftM (expr.2.erase 0)
  for (param, i) in sources.zipIdx do
    if let .field f := param then
      unless remaining.hasLooseBVar (sources.length - (i + 1)) do throw s!"unused written field {f.val + 1} in {name}"
  return {t with body := some body}

private structure Solution (Γ : Binders) where
  args : Std.HashMap Nat (Argument Γ) := {}
  levels : Std.HashMap Name Level := {}

private abbrev Solve (Γ : Binders) := StateT (Solution Γ) Search

/-- An instance parameter is the dictionary its source supplies. A value that matching
already found for it must agree with that dictionary. -/
private def bindDictionary (i : Nat) (d : Dictionary Γ) : Solve Γ Unit := do
  if let some old := (← get).args[i]? then
    unless ← old.value.sameType d.term do throw s!"conflicting types or values for template parameter {i+1}"
  modify fun s => {s with args := s.args.insert i (.dictionary d)}

private def bindArg (i : Nat) (v : Argument Γ) : Solve Γ Unit := do
  if let some old := (← get).args[i]? then
    unless ← old.value.sameType v.value do throw s!"conflicting types or values for template parameter {i+1}"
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
      bindArg (prefixSize - 1 - (i - depth)) (.term (← liftM (Term.fromWire Γ x)))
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
private def fill (s : Solution Γ) (prefixSize depth : Nat) : Expr → OptionT SearchWork Expr
  | .bvar i =>
    if i < depth then return .bvar i
    else if i-depth < prefixSize then
      match s.args[prefixSize - 1 - (i-depth)]? with
      | some arg => liftM arg.value.toWireExpr
      | none => OptionT.fail
    else OptionT.fail
  | .sort u => match levelAt s u with
    | some u => return .sort u
    | none => OptionT.fail
  | .const n us => match us.mapM (levelAt s) with
    | some us => return .const n us
    | none => OptionT.fail
  | .app f a => return .app (← fill s prefixSize depth f) (← fill s prefixSize depth a)
  | .forallE n t b bi => return .forallE n (← fill s prefixSize depth t) (← fill s prefixSize (depth+1) b) bi
  | .lam n t b bi => return .lam n (← fill s prefixSize depth t) (← fill s prefixSize (depth+1) b) bi
  | .letE n t v b d =>
    return .letE n (← fill s prefixSize depth t) (← fill s prefixSize depth v) (← fill s prefixSize (depth+1) b) d
  | .proj n i e => return .proj n i (← fill s prefixSize depth e)
  | .lit v => return .lit v
  | .mdata _ e => fill s prefixSize depth e
  | .mvar _ | .fvar _ => OptionT.fail

/-- `fill`, decoded in Γ: `none` where `fill` gives none. -/
private def filled (s : Solution Γ) (prefixSize depth : Nat) (e : Expr) : Search (Option (Term Γ)) := do
  match ← liftM (fill s prefixSize depth e).run with
  | some x => some <$> Term.fromWire Γ x
  | none => return none

private def stripOutput (e : Expr) : Expr :=
  if e.isAppOfArity `outParam 1 || e.isAppOfArity `semiOutParam 1 then e.appArg! else e

private def fixedInstanceAt (c : Context Γ) (cls : Name) (args : List (Option (Term Γ))) :
    Search (Option (Dictionary Γ)) := do
  if let some inputs := args.mapM id then
    if let some d ← c.localInstance cls inputs.toArray then return some d
  let some carrier := args[0]?.join | return none
  let second : Option (Term Γ) := args[1]?.join
  if cls == innerClass then return some (← c.innerSpace carrier)
  if cls == vectorClass then return some (← c.vectorSpace carrier second)
  if cls == `Arta.Standing.Scalars then
    -- Scalars takes the field's carrier, whereas both space classes take the field itself.
    let field? := match second with
      | some (.app k f _) => if k.isConstOf scalarCarrier then some f else none
      | _ => none
    if let some f := field? then
      if let some i ← c.localInstance innerClass #[carrier, f] then return some (← c.scalars i)
    return some (← c.scalars (← c.vectorSpace carrier field?))
  if cls == `AddCommMonoid then return some (← c.operation cls carrier)
  return none

/-- At a template binder, the current world may infer outputs after the inputs
are determined. An absent input defers this binder to the next field pass. -/
abbrev TemplateInstance (Γ : Binders) (m : Type → Type := Canonical.Check) :=
  Name → List (Option Level) → List (Option (Term Γ)) → m (Option (Dictionary Γ))

variable {m : Type → Type} [Monad m] [MonadExceptOf String m]
  [MonadLiftT Read m] [MonadLiftT Search m] [MonadLiftT SearchWork m]

private def instanceAt (c : Context Γ) (t : Template n) (index : Nat) (domain : Expr)
    (s : Solution Γ) (resolve : Option (Context Γ → TemplateInstance Γ m)) : m (Option (Dictionary Γ × Solution Γ)) := do
  let .const cls us := domain.getAppFn | throw "instance parameter does not have a class head"
  let args ← domain.getAppArgs.toList.mapM fun a => liftM (filled s index 0 a)
  let inst ← match resolve with
    | some elect => elect c cls (us.map (levelAt s)) args
    | none => liftM (fixedInstanceAt c cls args)
  let some value := inst | return none
  let (_, state) ← (matchType t.levels index 0 domain (← liftM (m := SearchWork) (← c.typeOf value.term).toWireExpr)).run s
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
    let wanted ← liftM (m := SearchWork) dest.toWireExpr
    let trial ← liftM (m := SearchWork) ((matchType t.levels t.params.length 0 t.result wanted).run state).run
    if let .ok (_, s) := trial then
      state := s
  let mut checkedFields := []
  let instanceCount := t.params.countP fun p => p.source == .instanceArg
  let mut sourced := 0
  let mut defaultNumerals := false
  for _ in [:2*t.params.length+3] do
    let before := (state.args.size, state.levels.size, checkedFields.length, sourced)
    for (p, index) in t.params.zipIdx do
      let dom := stripOutput p.domain
      match p.source with
      | .infer => pure ()
      | .field i =>
        if !checkedFields.contains i then
          let expected ← liftM (filled state index 0 dom)
          if expected.isSome || !needsType i || defaultNumerals then
            let raw ← read i expected
            let x ← if dom.isAppOfArity `Set 1 then
                let c ← context
                pure ((← liftM (c.universalSet? raw)).getD raw)
              else pure raw
            state := (← (bindArg index (.term x)).run state).2
            checkedFields := i :: checkedFields
      | .instanceArg =>
        -- Matching only checks an instance parameter; its value comes from its source.
        unless state.args[index]? matches some (.dictionary _) do
          if let some (arg, s) ← instanceAt (← context) t index dom state resolve then
            state := (← (bindDictionary index arg).run s).2
            sourced := sourced + 1
      if let some x := state.args[index]? then
        let actual ← liftM (m := SearchWork) (unwrapType (← (← context).typeOf x.value)).toWireExpr
        state := (← (matchType t.levels index 0 dom actual).run state).2
    if checkedFields.length == n && state.args.size == t.params.length && state.levels.size == t.levels.length &&
        sourced == instanceCount then break
    if before == (state.args.size, state.levels.size, checkedFields.length, sourced) then
      if defaultNumerals then break
      defaultNumerals := true
  let c ← context
  let args ← t.params.zipIdx.mapM fun (p, i) => do
    let some a := state.args[i]? | throw s!"no active or inferable argument {i+1} for {t.head}"
    let some expected ← liftM (filled state i 0 (stripOutput p.domain)) | throw "undetermined template domain"
    unless ← (unwrapType (← c.typeOf a.value)).sameType (unwrapType expected) do throw s!"wrong operand type at {t.head}"
    return a
  let us ← t.levels.mapM fun p => (state.levels[p]?).elim (throw "undetermined template universe") pure
  let value ← c.call t.head us args.toArray
  -- A head that is data at its declared universes can still name a proof at these levels.
  if ← c.isProposition (← c.typeOf value) then throw s!"unavailable template head: {t.head}"
  let some body := t.body | return (value, ← liftM (value.denotesTruth c.sigs))
  let expansion := (body.atLevels (t.levels.zip us)).betaArgs (args.map (·.value))
  return (value, ← liftM (expansion.writesTruth c.sigs))

end Template
end ArtaReader
