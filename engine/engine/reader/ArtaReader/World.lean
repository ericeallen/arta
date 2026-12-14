module
public import ArtaReader.Term

/-!
# Fixed Host Algebra, Coercions, and Carrier Election

Fallback typeclass synthesis, carrier coercions, truth-value screening, and arithmetic dictionary
builders for formulas that do not consult a dynamic canonical row table (`FormulaRows`).

**Design choices:**
- **Deterministic projection paths instead of general typeclass search.** `Context.operation`,
  `Context.vectorSpace`, `Context.rc`, and `Context.scalars` consult active local instances first
  (refusing ambiguities) and otherwise follow fixed, explicitly named Mathlib/Axler superclass
  projection chains (`Context.path`).
- **Order-independent carrier election through the cast's own relation.** `offerCarriers` and
  `Context.electCarrier` pick the least common carrier across a set of operand types using
  `Context.convertsTo`, which is "`Context.conversion` finds one", the relation `castWith` dispatches
  on. So election never elects a carrier the cast does not convert to, and arithmetic expressions elect
  the same target carrier regardless of parenthesization or operand order.
- **Controlled template unfolding for truth-value screening (V8).** `inspectNotation` unfolds only
  checked `_template` definitions (under `Search.step` fuel) while keeping ordinary definitions
  opaque, letting `Term.writesTruth` and `Term.denotesTruth` reject hidden `True`/`False`/`⊤`/`⊥`
  values written through notations.

**Map:**
- `Context.available`, `Context.call`, `Context.asType`, `Context.project`, `Context.path`:
  scoped constant calls and superclass projections.
- `Context.localInstance`, `innerSpace`, `vectorSpace`, `scalars`, `rc`, `operation`: fixed
  dictionary lookup and synthesis.
- `Context.sameRange`, `rangeRepresentative`, `Term.writesTruth`, `Term.denotesTruth`: range
  comparison and V8 truth screening.
- `Context.identifies`, `Context.conversion`, `Context.castWith`, `Context.convertsTo`,
  `offerCarriers`, `Context.electCarrier`, `RingOp`, `Context.ringOp`, `Context.numeral`: the direct
  conversions, coercions, carrier election, and arithmetic/numeral emission.
-/

public section

namespace ArtaReader
open Lean

def scalarChoice := `Corpus.Axler.RealOrComplex
def scalarCarrier := `Corpus.Axler.RealOrComplex.carrier
def innerClass := `Corpus.Axler.InnerProductSpace
def vectorClass := `Corpus.Axler.VectorSpace

def Context.available (c : Context Γ) (n : Name) : Bool :=
  c.sigs.contains n && (chapterRoot n).all c.scope.chapterNames.contains

/-! ## Dictionaries and their three sources -/

/-- One of the reader's fixed ways to make a dictionary: the constant at its head, and the class it
makes. `output` is stated where the path is defined: a table entry's class, a fixed constructor's
class, or a projection's declared codomain. Every declaration that makes one is in the construction
census. -/
structure FixedPath where
  name : Name
  output : Name
  deriving BEq, Repr

/-- Where an instance argument comes from. Each source guarantees the argument's type. -/
inductive DictionarySource where
  | localInstance
  | row
  | fixedPath (path : FixedPath)
  deriving BEq, Repr

/-- An instance argument and the source that types it. Only the mints below make one. -/
structure Dictionary (Γ : Binders) where
  private mk ::
  term : Term Γ
  source : DictionarySource
  /-- The class the source vouches for. -/
  stated : Name

/-- An argument to an application the reader makes: a term, or a dictionary for an instance
position. -/
inductive Argument (Γ : Binders) where
  | term (t : Term Γ)
  | dictionary (d : Dictionary Γ)

instance : Coe (Term Γ) (Argument Γ) := ⟨.term⟩
instance : Coe (Dictionary Γ) (Argument Γ) := ⟨.dictionary⟩

def Argument.value : Argument Γ → Term Γ
  | .term t => t
  | .dictionary d => d.term

/-- Terms passed where no binder is an instance binder. -/
def Argument.terms (ts : Array (Term Γ)) : Array (Argument Γ) := ts.map .term

/-- A domain without `optParam` or `autoParam`, Init's reducible identities that the kernel unfolds,
and then through `unwrapType`. -/
def Term.unwrapDomain (t : Term Γ) : Term Γ :=
  if t.isAppOfArity `optParam 2 || t.isAppOfArity `autoParam 2 then
    match t.getAppArgs[0]? with
    | some wrapped => unwrapType wrapped
    | none => unwrapType t
  else unwrapType t

/-- The class a type names: the head constant under its leading binders and the domain wrappers, so
a family of dictionaries `(i : ι) → C (V i)` names `C`. -/
def Term.classHead? : Term Γ → Option Name
  | .forallE _ _ body _ => body.classHead?
  | t => match t.unwrapDomain.getAppFn with
    | .const n _ => some n
    | _ => none

/-- Binder `k` of a declared type: its domain, under the binders before it, and its information. -/
def Term.binderAt? : Nat → Term Γ → Option ((Δ : Binders) × Term Δ × BinderInfo)
  | 0, .forallE _ d _ bi => some ⟨_, d, bi⟩
  | k + 1, .forallE _ _ body _ => body.binderAt? k
  | _, _ => none

/-- Binder `k` of constant `n`'s declared type. -/
def Signatures.binderAt (sigs : Signatures) (n : Name) (k : Nat) : Read ((Δ : Binders) × Term Δ × BinderInfo) := do
  let some sig := sigs[n]? | throw s!"absent from inert export: {n}"
  let some binder := sig.type.binderAt? k | throw s!"{n} declares no binder {k}"
  return binder

/-- The class constant `n` makes: the head of its declared type under all its binders. -/
def Context.declaredClass (c : Context Γ) (n : Name) : Read Name := do
  let some sig := c.sigs[n]? | throw s!"absent from inert export: {n}"
  let some cls := sig.type.classHead? | throw s!"{n} makes no class"
  return cls

/-- The second source: the representative canonical election chose for `cls`. Its one caller is
`FormulaRows.fromWorld`; the construction census pins that. -/
def Dictionary.elected (cls : Name) (t : Term Γ) : Dictionary Γ := ⟨t, .row, cls⟩

/-- The constant at the head of `t` under its leading λs and arguments. -/
def Term.pathHead? : Term Γ → Option Name
  | .lam _ _ body _ => body.pathHead?
  | t => match t.getAppFn with
    | .const n _ => some n
    | _ => none

/-- The third source: a term that fixed path `p` made, stated as `p.output`. It refuses a term not
headed by the path's constant, so a path's label cannot be attached to another constant's term. -/
def FixedPath.dictionary (p : FixedPath) (t : Term Γ) : Read (Dictionary Γ) := do
  unless t.pathHead? == some p.name do
    throw s!"fixed path {p.name} given a term headed {(t.pathHead?).getD `«no constant»}"
  return ⟨t, .fixedPath p, p.output⟩

/-- The third source, for a class parameter that fixed path `p` reads off a typed term:
argument `k` of `t`, an application of a constant, stated as the class of that constant's binder `k`.
Its callers pass the type of a term they hold, or a typed argument of one. -/
def FixedPath.parameter (c : Context Γ) (p : FixedPath) (t : Term Γ) (k : Nat) : Read (Dictionary Γ) := do
  let .const head _ := t.getAppFn | throw s!"{p.name} reads a parameter of {c.operand t}, which applies no constant"
  let some arg := t.getAppArgs[k]? | throw s!"{p.name} reads parameter {k} of {head}, which has no such argument"
  let ⟨_, domain, info⟩ ← c.sigs.binderAt head k
  unless info == .instImplicit do throw s!"parameter {k} of {head} is not an instance binder"
  let some cls := domain.classHead? | throw s!"binder {k} of {head} names no class"
  return ⟨arg, .fixedPath p, cls⟩

/-- The arguments of `t`, a class or structure application that fixed path `p` holds, as `p` passes
them on: an argument at an instance binder of `t`'s head is a parameter `p` reads. -/
def Context.parameters (c : Context Γ) (p : FixedPath) (t : Term Γ) : Read (Array (Argument Γ)) := do
  let .const head _ := t.getAppFn | throw s!"{p.name} reads the parameters of {c.operand t}, which applies no constant"
  t.getAppArgs.mapIdxM fun k a => do
    let ⟨_, _, info⟩ ← c.sigs.binderAt head k
    if info == .instImplicit then return Argument.dictionary (← FixedPath.parameter c p t k)
    return Argument.term a

/-- Compare the nominal domain and both parameters. Literal arithmetic here
is conversion on the fixed natural constructors. -/
def Context.sameRange (c : Context Γ) (a b : Term Γ) : SearchWork Bool := do
  let .app (.app (.const n _) lo _) len _ := a | return false
  let .app (.app (.const m _) lo' _) len' _ := b | return false
  unless n == rangeIndexName && m == rangeIndexName do return false
  sameParameter lo lo' <&&> sameParameter len len'
where
  sameParameter (x y : Term Γ) : SearchWork Bool := do
    if ← x.sameOperand y then return true
    let some n ← c.natValueWork? x | return false
    return (← c.natValueWork? y) == some n

def Term.scalarRepresentative (t : Term Γ) : Term Γ :=
  match t with
  | .app (.const `Corpus.Axler.RealOrComplex.carrier _) (.const `Corpus.Axler.RealOrComplex.real _) _ => .const `Real []
  | .app (.const `Corpus.Axler.RealOrComplex.carrier _) (.const `Corpus.Axler.RealOrComplex.complex _) _ => .const `Complex []
  | _ => t

/-- Whether a value of carrier `a` is a value of carrier `b` uncast: the same type once each closed
scalar is spelled by its name (`sameType`), the same range (`sameRange`), or products over the same
range with the same binder information and one body. -/
def Context.identifies (c : Context Γ) (a b : Term Γ) : SearchWork Bool := do
  if ← a.scalarRepresentative.sameType b.scalarRepresentative then return true
  if ← c.sameRange a b then return true
  if let .forallE _ d body bi := a then
    if let .forallE _ d' body' bi' := b then
      if (← c.sameRange d d') && bi == bi' then
        return ← body.sameInterface body'
  return false

/-- A type as a refusal names it: a sort by its level, a product as a function type, anything else
by its kernel locator, which names declarations and never shows a proof body. -/
def Context.describeType (c : Context Γ) (t : Term Γ) : String :=
  match t with
  | .sort u => s!"Sort {u}"
  | .forallE .. => "a function type"
  | _ => toString (PathLocator.ofOperand c.sigs t none)

/-- The head of `t` if Lean's kernel never unfolds it: a sort, a product, a constant whose signature
says so, or a local without a value. -/
def Context.rigidHead? (c : Context Γ) (t : Term Γ) : Option (Term Γ) :=
  match t.getAppFn with
  | .sort u => some (.sort u)
  | .forallE b d body bi => some (.forallE b d body bi)
  | .const n us => if (c.sigs[n]?).any (·.neverUnfolds) then some (.const n us) else none
  | .var i => if c.isDefined i then none else some (.var i)
  | _ => none

/-- Two types Lean's kernel cannot identify: both heads rigid and different. Two sorts are not
apart, nor two products, nor one constant at any levels. Arguments are not compared. -/
def Context.apart (c : Context Γ) (a b : Term Γ) : Bool :=
  match c.rigidHead? a, c.rigidHead? b with
  | some (.sort _), some (.sort _) => false
  | some (.forallE ..), some (.forallE ..) => false
  | some (.const m _), some (.const n _) => m != n
  | some (.var i), some (.var j) => i != j
  | some _, some _ => true
  | _, _ => false

/-- Refuses `n` if it is absent from the signature or outside the current chapter's visible roots. -/
def Context.requireAvailable (c : Context Γ) (n : Name) : Read Unit := do
  unless c.available n do throw s!"name unavailable at this position: {n}"

/-- `f` applied to `args`, the one place the reader applies a function to arguments it chose. It
refuses an argument its domain does not type. An explicit or implicit argument's type must be the
domain up to the reader's conversion (`identifies`), with raw levels compared as the kernel
compares them. An instance argument must be a dictionary whose source states the domain's class and
whose type is not apart from the domain: its source types it, since the reader cannot
decide the unfoldings its class parameters may differ by. One step per argument. -/
def Context.apply (c : Context Γ) (f : Term Γ) (args : Array (Argument Γ)) : Search (Term Γ) := do
  let head := match f.getAppFn with
    | .const n _ => toString n
    | _ => "a local function"
  let mut type ← c.typeOf f
  let mut result := f
  for h : k in [:args.size] do
    Search.step
    let a := args[k]
    let .forallE _ dom body bi := unwrapType type | throw s!"not a function: {c.operand result}"
    let t ← match c.typeOf a.value with
      | .ok t => pure t
      | .error why => throw s!"cannot type argument {k + 1} of {head}: {why}"
    let (actual, domain) := (t.unwrapDomain, dom.unwrapDomain)
    if bi == .instImplicit then
      let .dictionary d := a | throw s!"instance argument {k + 1} of {head} is not a dictionary"
      if c.apart actual domain then
        throw s!"instance argument {k + 1} of {head} has class {c.describeType actual}, not {c.describeType domain}"
      unless dom.classHead? == some d.stated do
        throw s!"instance argument {k + 1} of {head} is a {d.stated} dictionary, not a {(dom.classHead?).getD .anonymous} one"
    else unless ← c.identifies actual domain do
      throw s!"argument {k + 1} of {head} has type {c.describeType actual}, not {c.describeType domain}"
    type := (body.instantiate a.value).headBeta
    result := .app result a.value
  return result

/-- Emits a call to constant `n` at universe levels `us` applied to `args`, refusing if `n` is
absent from the signature or outside the current chapter's visible roots. -/
def Context.call (c : Context Γ) (n : Name) (us : List Level) (args : Array (Argument Γ)) : Search (Term Γ) := do
  c.requireAvailable n
  c.apply (← c.constant n us) args

/-- The dictionary fixed path `p` makes by calling its constant. -/
def Context.fixedCall (c : Context Γ) (p : FixedPath) (us : List Level) (args : Array (Argument Γ)) :
    Search (Dictionary Γ) := do
  FixedPath.dictionary p (← c.call p.name us args)

/-- The dictionary fixed path `p` names: its constant, a table's entry. -/
def Context.fixedConstant (c : Context Γ) (p : FixedPath) : Read (Dictionary Γ) := do
  FixedPath.dictionary p (← c.constant p.name)

def Context.carrier (c : Context Γ) (f : Term Γ) := c.call scalarCarrier [] #[f]

def Context.asType (c : Context Γ) (e : Term Γ) : Search (Term Γ) := do
  let t := unwrapType (← c.typeOf e)
  if t.isSort then return e
  if t.isConstOf scalarChoice then return ← c.carrier e
  throw s!"expected a type, found {c.operand e}"

/-- Apply a fixed superclass projection or instance constructor to a dictionary, at the very
parameters of its input class. In particular this preserves the AddZero structures in an additive
map. The path states the constant's declared class. -/
def Context.project (c : Context Γ) (n : Name) (inst : Dictionary Γ) : Search (Dictionary Γ) := do
  let t ← c.typeOf inst.term
  let .const _ us := t.getAppFn | throw s!"expected a class for {n}"
  c.requireAvailable n
  let path : FixedPath := ⟨n, ← c.declaredClass n⟩
  c.fixedCall path us ((← c.parameters path t).push inst)

def Context.path (c : Context Γ) (start : Dictionary Γ) (steps : List Name) : Search (Dictionary Γ) :=
  steps.foldlM (fun e n => c.project n e) start

/-- The first source. Use only E-A's active instance vector. The telescope alone is insufficient. -/
def Context.localInstance (c : Context Γ) (cls : Name) (inputs : Array (Term Γ)) :
    Search (Option (Dictionary Γ)) := do
  let mut matching := #[]
  for i in List.finRange Γ.length do
    let d := c.lookup i
    unless d.activeClass == some cls do continue
    let x := Term.var i
    let t := d.type
    let prefixArgs := t.getAppArgs.extract 0 inputs.size
    if t.isAppOf cls && prefixArgs.size == inputs.size then
      if ← (prefixArgs.zip inputs).allM (fun (a, b) => liftM (a.sameInterface b)) then
        matching := matching.push x
  match matching with
  | #[] => return none
  | #[x] => return some ⟨x, .localInstance, cls⟩
  | _ => throw s!"ambiguous local instances of {cls} at {PathLocator.inputs inputs.toList c.operandSpan}"

def Context.innerSpace (c : Context Γ) (t : Term Γ) : Search (Dictionary Γ) := do
  let some x ← c.localInstance innerClass #[t] | throw s!"no active inner product space on {c.operand t}"
  return x

/-- A template can fix the field before asking for the space. In that case an unrelated
local vector space must not shadow the projection from the matching inner product. -/
def Context.vectorSpace (c : Context Γ) (t : Term Γ) (field? : Option (Term Γ) := none) :
    Search (Dictionary Γ) := do
  let inputs := match field? with | some f => #[t, f] | none => #[t]
  if let some x ← c.localInstance vectorClass inputs then return x
  if let some x ← c.localInstance innerClass inputs then return ← c.project `Corpus.Axler.InnerProductSpace.toVectorSpace x
  let scalarSpace : FixedPath := ⟨`Corpus.Axler.scalarVectorSpace, vectorClass⟩
  if t.isAppOfArity scalarCarrier 1 then return ← c.fixedCall scalarSpace [] #[(← t.lastArg c.operandSpan)]
  if let .forallE b index body _ := t then
    if let some cod := body.dropNewest then
      if cod.isAppOfArity scalarCarrier 1 then
        let f ← cod.lastArg c.operandSpan
        let d ← c.fixedCall scalarSpace [] #[f]
        -- The fibers' family is the scalar space's path under the index binder.
        let family ← FixedPath.dictionary scalarSpace (.lam b index (d.term.weaken b) .default)
        return ← c.fixedCall ⟨`Corpus.Axler.functionVectorSpace, vectorClass⟩ [← c.universe index, ← c.universe cod]
          #[f, index, Term.lam b index body .default, family]
  throw s!"no active vector space on {c.operand t}"

/-- Resolve Scalars at the carrier and field of the selected inner-product or vector space. -/
def Context.scalars (c : Context Γ) (space : Dictionary Γ) : Search (Dictionary Γ) := do
  let #[t,f] := (← c.typeOf space.term).getAppArgs | throw "expected a space and its scalar field"
  if let some x ← c.localInstance `Arta.Standing.Scalars #[t, ← c.carrier f] then return x
  let inner ← if space.stated == innerClass then pure (some space) else c.localInstance innerClass #[t,f]
  if let some i := inner then return ← c.project `Corpus.Axler.InnerProductSpace.scalars i
  c.project `Corpus.Axler.VectorSpace.scalars space

def Context.rc (c : Context Γ) (t : Term Γ) : Search (Dictionary Γ) := do
  if let some x ← c.localInstance `RCLike #[t] then return x
  if t.isConstOf `Complex then return ← c.fixedConstant ⟨`Complex.instRCLike, `RCLike⟩
  unless t.isAppOfArity scalarCarrier 1 do throw s!"no scalar-field instance on {c.operand t}"
  c.fixedCall ⟨`Corpus.Axler.RealOrComplex.rclike, `RCLike⟩ [] #[(← t.lastArg c.operandSpan)]

/-- One spelling for two ranges that `sameRange` identifies, whichever is written first: the
common spelling of each parameter, its numeral if both spell the same number, or the least
kernel expression for two generated readings of the same written operand. -/
def Context.rangeRepresentative (c : Context Γ) (a b : Term Γ) : SearchWork (Term Γ) := do
  if ← a.sameInterface b then return a
  let args ← (a.getAppArgs.zip b.getAppArgs).mapM fun (x, y) => do
    if ← x.sameInterface y then return x
    if let some m ← c.natValueWork? x then
      if (← c.natValueWork? y) == some m then return .lit (.natVal m)
    minExpr x y
  return a.getAppFn.apps args
where
  minExpr (x y : Term Γ) : SearchWork (Term Γ) := do
    if ← x.erasureLt y then return x else return y

def Term.isDegree (t : Term Γ) : Bool := t.isAppOfArity `WithBot 1 && t.getAppArgs[0]?.any (·.isConstOf `Nat)

/-- Inspect an occurrence's head. Only top and bottom need their carrier reduced. -/
private def truthAtHead [Monad m] (reduce : Term Γ → m (Term Γ)) (t : Term Γ) : m Bool := do
  if t.isConstOf `True || t.isConstOf `False then return true
  unless t.isAppOf `Top.top || t.isAppOf `Bot.bot do return false
  let some carrier := t.getAppArgs[0]? | return false
  let .sort u := unwrapType (← reduce carrier) | return false
  return u.isEquiv .zero

/-- A truth head at a carrier already reduced by the caller. -/
def Term.isTruthValue (t : Term Γ) : Bool := Id.run <| truthAtHead pure t

/-- Normalize a checked notation at its call and remember any truth value in the expansion.
Ordinary definitions stay opaque. Each visit, including a revisit after substitution, consumes
the formula's search allowance. -/
private partial def inspectNotation (sigs : Signatures) (term : Term Γ) :
    StateT Bool Search (Term Γ) := do
  liftM Search.step
  let reduced : Term Γ ← match term with
    | .const n us => do
      let some sig := sigs[n]? | pure term
      let some body := sig.templateBody | pure term
      inspectNotation sigs (body.atLevels (sig.levels.zip us))
    | .app f x written => do
      let f ← inspectNotation sigs f
      let x ← inspectNotation sigs x
      match f with
      | .lam _ _ body _ => inspectNotation sigs (body.instantiate x)
      | _ => pure (.app f x written)
    | .letE _ type value body _ => do
      discard <| inspectNotation sigs type
      let value ← inspectNotation sigs value
      inspectNotation sigs (body.instantiate value)
    | .forallE b d body bi => return .forallE b (← inspectNotation sigs d) (← inspectNotation sigs body) bi
    | .lam b d body bi => return .lam b (← inspectNotation sigs d) (← inspectNotation sigs body) bi
    | .proj n i e => return .proj n i (← inspectNotation sigs e)
    | .sort _ | .lit _ | .var _ => pure term
  if reduced.isTruthValue then set true
  return reduced

/-- A checked body exposes each subterm of its expansion at the written occurrence. -/
def Term.writesTruth (t : Term Γ) (sigs : Signatures) : Search Bool :=
  return (← (inspectNotation sigs t).run false).2

/-- A named call denotes its head. The reader checks its written operands at their own spans. -/
def Term.denotesTruth (t : Term Γ) (sigs : Signatures) : Search Bool :=
  truthAtHead (fun carrier => (inspectNotation sigs carrier).run' false) t

def Context.localProof? (c : Context Γ) (p : Term Γ) : Search (Option (Term Γ)) := do
  unless ← c.isProposition p do throw "an exact domain premise must be a proposition"
  let i ← (List.finRange Γ.length).reverse.findM? fun i =>
    pure (Γ.get i).visible <&&> (c.lookup i).type.sameOperand p
  return i.map Term.var

/-- A carrier written where its universal set is expected denotes `Set.univ` of that carrier. -/
def Context.universalSet? (c : Context Γ) (x : Term Γ) : Search (Option (Term Γ)) := do
  let t := unwrapType (← c.typeOf x)
  if t.isAppOfArity `Set 1 || (x matches .sort _) then return none
  let carrier? : Option (Term Γ × Level) ← match t with
    | .sort (.succ u) => pure (some (x, u))
    | _ => if t.isConstOf scalarChoice then pure (some (← c.carrier x, .zero)) else pure none
  let some (carrier, u) := carrier? | return none
  return some (← c.call `Set.univ [u] #[carrier])

/-- The four numeric carriers a range index projects to. -/
inductive RangeTarget where
  | nat | int | real | complex

namespace RangeTarget

def all : List RangeTarget := [.nat, .int, .real, .complex]

/-- Each target's carrier and the row of the range that projects to it, in one table. -/
def spelling : RangeTarget → Name × String
  | .nat => (`Nat, "val")
  | .int => (`Int, "integer")
  | .real => (`Real, "real")
  | .complex => (`Complex, "complex")

end RangeTarget

/-- The direct conversions between carriers, as data: what `castWith` applies to a value of the first
carrier to read it at the second. `castWith` dispatches on it exhaustively. -/
inductive Conversion where
  /-- The value as it is. -/
  | identity
  /-- A range index into `Nat`, `Int`, `Real` or `Complex`, through the range's row. -/
  | rangeProjection (target : RangeTarget)
  /-- A range index into a scalar carrier, through `indexScalarInclusion`. -/
  | rangeScalar
  /-- A range index into degrees, through `indexDegreeInclusion`, once `naturalDegree` is in scope. -/
  | rangeDegree
  /-- `Real` into `Complex`, through `Complex.ofReal`. -/
  | realComplex
  /-- `Real` into a scalar carrier, through `RCLike.ofReal`. -/
  | realScalar

/-- The direct conversion from carrier `a` to carrier `b`, if there is one, in the order `castWith`
has always tried them: an identification, a range's rows, a range into a scalar carrier, a range into
degrees once `naturalDegree` is in scope, then `Real` into `Complex` and into a scalar carrier. -/
def Context.conversion (c : Context Γ) (a b : Term Γ) : SearchWork (Option Conversion) := do
  if ← c.identifies a b then return some .identity
  if a.isAppOfArity rangeIndexName 2 then
    if let some target := RangeTarget.all.find? (b.isConstOf ·.spelling.1) then
      return some (.rangeProjection target)
    if b.isAppOfArity scalarCarrier 1 then return some .rangeScalar
    if b.isDegree && c.scope.chapterNames.contains `Corpus.Axler.Identifications.naturalDegree then
      return some .rangeDegree
  if a.isConstOf `Real && b.isConstOf `Complex then return some .realComplex
  if a.isConstOf `Real && b.isAppOfArity scalarCarrier 1 then return some .realScalar
  return none

/-- Converts `x` to target type `t` by the direct conversion between their carriers
(`Context.conversion`). Two coercions depend on the value as well as its carrier, so they come after
it and election never offers them: a scalar choice or a type read at a sort, and a carrier read as its
`Set.univ` where a set of it is expected. Any other cast is refused. -/
def Context.castWith [Monad m] [MonadLiftT Read m] [MonadLiftT SearchWork m] [MonadLiftT Search m]
    (c : Context Γ) (field : Term Γ → m (Dictionary Γ)) (x t : Term Γ) : m (Term Γ) := do
  let fromType := unwrapType (← c.typeOf x)
  let toType := unwrapType t
  if let some conversion ← c.conversion fromType toType then
    let index := Argument.terms (fromType.getAppArgs.push x)
    match conversion with
    | .identity => return x
    | .rangeProjection target => return ← c.call (rangeIndexName.str target.spelling.2) [] index
    | .rangeScalar =>
      return ← c.call `Corpus.Axler.Identifications.indexScalarInclusion [] (#[Argument.term (← toType.lastArg c.operandSpan)] ++ index)
    | .rangeDegree => return ← c.call `Corpus.Axler.Identifications.indexDegreeInclusion [] index
    | .realComplex => return ← c.call `Complex.ofReal [] #[x]
    | .realScalar => return ← c.call `RCLike.ofReal [.zero] #[toType, ← field toType, x]
  if toType.isAppOfArity `Set 1 then
    if let some univ ← c.universalSet? x then
      let univType := unwrapType (← c.typeOf univ)
      if ← univType.sameType toType then return univ
  if let .sort expected := toType then
    let x' ← c.asType x
    -- The raw level, as the kernel compares it: Lean's normal form of a level is not the kernel's.
    if let .sort actual := unwrapType (← c.typeOf x') then
      if ← Term.levelEquiv actual expected then return x'
  liftM (m := Read) (throw s!"no direct coercion from {c.operand fromType} to {PathLocator.ofOperand c.sigs toType c.expectedSpan}")

def Context.cast (c : Context Γ) (x t : Term Γ) : Search (Term Γ) :=
  c.castWith c.rc x t

/-- Whether a value of carrier `a` converts directly to carrier `b`: whether `Context.conversion`, the
relation `castWith` dispatches on, finds a conversion between them. It is election's only relation, so
election never elects a carrier that the cast does not convert to. -/
def Context.convertsTo (c : Context Γ) (a b : Term Γ) : SearchWork Bool :=
  Option.isSome <$> c.conversion (unwrapType a) (unwrapType b)

/-- Keep the first spelling of each carrier offer. The charged comparison requires equal
interfaces and the same scoped `Written` key or absence at every application. Conversion
can distinguish keys through `sameRange`, even when the interfaces agree. It ignores
reader `Binder` metadata, so a binder rename cannot add an offer or change the charge. -/
def offerCarriers (offered more : Array (Term Γ)) : SearchWork (Array (Term Γ)) :=
  more.foldlM (init := offered) fun set t => do
    return if ← set.anyM (·.sameOffer t) then set else set.push t

/-- Elect a least common carrier or return `none`. Every offer must convert directly to
a common bound, and a least bound must convert directly to every common bound.
If all offers agree by interface (`==`), keep the first. The same shortcut applies after
filtering to least bounds. Interface equality reads `BinderInfo` and let nondependence
but ignores all reader `Binder` metadata and written keys. Otherwise elect the least
`scalarRepresentative` by `electionLt`, keeping the first on ties. -/
def Context.electCarrier (c : Context Γ) (offered : Array (Term Γ)) : SearchWork (Option (Term Γ)) := do
  -- Interface equality implies identity conversion. Only take this shortcut for the
  -- whole set, since written keys can affect conversion to a third, different offer.
  let agree (ts : Array (Term Γ)) (first : Term Γ) :=
    ts.allM (·.sameInterface first) (start := 1)
  let some initial := offered[0]? | return none
  if ← agree offered initial then return some initial
  let bounds ← offered.filterM fun b => offered.allM (c.convertsTo · b)
  let least ← bounds.filterM fun b => bounds.allM (c.convertsTo b ·)
  let some first := least[0]? | return none
  -- Filtering preserves order. If nothing was removed, agreement already failed.
  if least.size < offered.size then
    if ← agree least first then return some first
  some <$> least.foldlM (init := first.scalarRepresentative) (start := 1) fun elected t => do
    let candidate := t.scalarRepresentative
    return if ← candidate.electionLt elected then candidate else elected

/-- The refusal for offers without a common carrier: the first two, in source order, of which
neither converts to the other. -/
def Context.incompatibleCarriers (c : Context Γ) (offers : Array (Term Γ × Option OperandSpan)) :
    SearchWork String := do
  for later in [0:offers.size] do
    for earlier in [0:later] do
      let (a, left) := offers[earlier]!
      let (b, right) := offers[later]!
      unless ← (if ← c.convertsTo a b then pure true else c.convertsTo b a) do
        return s!"no common carrier for {PathLocator.ofOperand {} a left} and {PathLocator.ofOperand {} b right}"
  return "no common carrier"

/-- Follow only the named host projections for the arithmetic on the scalar field. -/
private def scalarPath (c : Context Γ) (t : Term Γ) (tail : List Name) : Search (Dictionary Γ) := do
  c.path (← c.rc t) ([`RCLike.toDenselyNormedField, `DenselyNormedField.toNormedField,
    `NormedField.toField] ++ tail)

private def vectorGroup (c : Context Γ) (t : Term Γ) : Search (Dictionary Γ) := do
  let v ← c.vectorSpace t
  let f := (← (← c.typeOf v.term).lastArg c.operandSpan)
  c.fixedCall ⟨`Corpus.Axler.vectorAddCommGroup, `AddCommGroup⟩ [← c.universe t] #[f, t, ← c.scalars v, v]

/-- The instance of `cls` on host carrier `t` (`Nat`, `Int`, `Complex` or `Real`) that the fixed
tables name, if they name one. This is the one place those instances are named. -/
def Context.tableInstance? (c : Context Γ) (cls : Name) (t : Term Γ) : Read (Option (Dictionary Γ)) := do
  let table : List FixedPath :=
    if t.isConstOf `Nat then [⟨`instAddNat, `Add⟩, ⟨`instSubNat, `Sub⟩, ⟨`instMulNat, `Mul⟩,
      ⟨`instLENat, `LE⟩, ⟨`instLTNat, `LT⟩, ⟨`Nat.instAddCommMonoid, `AddCommMonoid⟩,
      ⟨`Nat.instCommMonoid, `CommMonoid⟩]
    else if t.isConstOf `Int then [⟨`Int.instAdd, `Add⟩, ⟨`Int.instSub, `Sub⟩, ⟨`Int.instMul, `Mul⟩, ⟨`Int.instDiv, `Div⟩,
      ⟨`Int.instNegInt, `Neg⟩, ⟨`Int.instLEInt, `LE⟩, ⟨`Int.instLTInt, `LT⟩, ⟨`instNatCastInt, `NatCast⟩,
      ⟨`Int.instAddCommMonoid, `AddCommMonoid⟩, ⟨`Int.instMonoid, `Monoid⟩, ⟨`Int.instCommMonoid, `CommMonoid⟩]
    else if t.isConstOf `Complex then [⟨`Complex.instAdd, `Add⟩, ⟨`Complex.instSub, `Sub⟩, ⟨`Complex.instMul, `Mul⟩, ⟨`Complex.instNeg, `Neg⟩, ⟨`Complex.instInv, `Inv⟩,
      ⟨`Complex.instNorm, `Norm⟩, ⟨`Complex.instZero, `Zero⟩, ⟨`Complex.instOne, `One⟩, ⟨`Complex.instNatCast, `NatCast⟩,
      ⟨`Complex.instAddCommMonoid, `AddCommMonoid⟩]
    else if t.isConstOf `Real then [⟨`Real.instAdd, `Add⟩, ⟨`Real.instMul, `Mul⟩, ⟨`Real.instOne, `One⟩,
      ⟨`Real.instSub, `Sub⟩, ⟨`Real.instZero, `Zero⟩,
      ⟨`Real.instLT, `LT⟩, ⟨`Real.instLE, `LE⟩, ⟨`Real.instAddCommMonoid, `AddCommMonoid⟩,
      ⟨`Real.instMonoid, `Monoid⟩, ⟨`Real.instCommMonoid, `CommMonoid⟩, ⟨`Real.instNeg, `Neg⟩, ⟨`Real.instInv, `Inv⟩, ⟨`Real.instNatCast, `NatCast⟩,
      ⟨`Real.norm, `Norm⟩]
    else []
  let some p := table.find? (·.output == cls) | return none
  return some (← c.fixedConstant p)

/-- The instance of `cls` on host carrier `t` that the fixed tables name. The range code's own
orders take theirs here rather than from `operation`, which would prefer an active local instance. -/
def Context.tableInstance (c : Context Γ) (cls : Name) (t : Term Γ) : Read (Dictionary Γ) := do
  let some x ← c.tableInstance? cls t | throw s!"no fixed {cls} on {c.operand t}"
  return x

/-- Synthesizes a fixed algebraic typeclass instance for `cls` on carrier `t`, checking active
local instances first and then fixed tables for `Nat`, `Int`, `Complex`, `Real`, scalar fields,
and vector/inner-product spaces. -/
def Context.operation (c : Context Γ) (cls : Name) (t : Term Γ) : Search (Dictionary Γ) := do
  if let some x ← c.localInstance cls #[t] then return x
  if t.isAppOfArity rangeIndexName 2 && (cls == `LE || cls == `LT) then
    let projection := rangeIndexName.str (if cls == `LE then "coordinateLE" else "coordinateLT")
    return ← c.fixedCall ⟨projection, cls⟩ [] (Argument.terms t.getAppArgs)
  if let some x ← c.tableInstance? cls t then return x
  if t.isConstOf `Nat then
    if cls == `Monoid then return ← c.project `CommMonoid.toMonoid (← c.fixedConstant ⟨`Nat.instCommMonoid, `CommMonoid⟩)
  if t.isConstOf `Int then
    if cls == `Zero then return ← c.path (← c.fixedConstant ⟨`Int.instSemiring, `Semiring⟩) [`instMulZeroClassOfSemiring,`MulZeroClass.toZero]
    if cls == `One then return ← c.path (← c.fixedConstant ⟨`Int.instRing, `Ring⟩) [`Ring.toAddGroupWithOne,`AddGroupWithOne.toAddMonoidWithOne,`AddMonoidWithOne.toOne]
  if t.isConstOf `Complex then
    if cls == `Div then return ← c.project `DivInvMonoid.toDiv (← c.fixedConstant ⟨`Complex.instDivInvMonoid, `DivInvMonoid⟩)
    if cls == `Monoid then return ← c.project `Semiring.toMonoid (← c.fixedConstant ⟨`Complex.instSemiring, `Semiring⟩)
    if cls == `CommMonoid then return ← c.project `CommRing.toCommMonoid (← c.fixedConstant ⟨`Complex.commRing, `CommRing⟩)
  if t.isConstOf `Real then
    if cls == `Div then return ← c.project `DivInvMonoid.toDiv (← c.fixedConstant ⟨`Real.instDivInvMonoid, `DivInvMonoid⟩)
  if cls == `Add || cls == `Zero then
    if t.isAppOfArity scalarCarrier 1 && !c.available `Corpus.Axler.scalarVectorSpace then
      return ← c.path (← c.rc t) [`Arta.Almanac.RealOrComplex.scalar_field,
        if cls == `Add then `Arta.Almanac.Field.ScalarField.toAdd else `Arta.Almanac.Field.ScalarField.toZero]
    return ← c.project (if cls == `Add then `Corpus.Axler.VectorSpace.toAdd else `Corpus.Axler.VectorSpace.toZero)
      (← c.vectorSpace t)
  if cls == `Norm then
    if t.isAppOfArity scalarCarrier 1 then
      return ← c.path (← c.rc t) [`RCLike.toDenselyNormedField,`DenselyNormedField.toNormedField,`NormedField.toNorm]
    let i ← c.innerSpace t
    return ← c.fixedCall ⟨`Corpus.Axler.innerSpaceNorm, `Norm⟩ [← c.universe t]
      #[(← (← c.typeOf i.term).lastArg c.operandSpan), t, ← c.scalars i, i]
  if t.isAppOfArity scalarCarrier 1 || t.isConstOf `Complex then
    if cls == `Mul then
      return ← c.path (← c.rc t) [`Arta.Almanac.RealOrComplex.scalar_field, `Arta.Almanac.Field.ScalarField.toMul]
    if cls == `Star then
      return ← c.path (← c.rc t) [`RCLike.toStarRing, `StarRing.toStarAddMonoid, `StarAddMonoid.toInvolutiveStar, `InvolutiveStar.toStar]
    let ring := [`Field.toDivisionRing,`DivisionRing.toRing]
    let semiring := [`Field.toSemifield,`Semifield.toDivisionSemiring,`DivisionSemiring.toSemiring]
    if cls == `One then return ← scalarPath c t (semiring ++ [`Semiring.toMonoid, `Monoid.toOne])
    if cls == `CommMonoid then return ← scalarPath c t [`Field.toCommRing,`CommRing.toCommMonoid]
    if cls == `Monoid then return ← scalarPath c t (semiring ++ [`Semiring.toMonoid])
    if cls == `AddCommMonoid then return ← scalarPath c t (semiring ++ [`Semiring.toAddCommMonoid])
    if cls == `NatCast then return ← scalarPath c t (ring ++
      [`Ring.toAddGroupWithOne,`AddGroupWithOne.toAddMonoidWithOne,`AddMonoidWithOne.toNatCast])
    if cls == `Div || cls == `Inv then return ← scalarPath c t [`Field.toDivisionRing,`DivisionRing.toDivInvMonoid,
      if cls == `Div then `DivInvMonoid.toDiv else `DivInvMonoid.toInv]
    if cls == `Sub || cls == `Neg then return ← scalarPath c t (ring ++
      [`Ring.toAddGroupWithOne,`AddGroupWithOne.toAddGroup,`AddGroup.toSubNegMonoid, if cls == `Neg then `SubNegMonoid.toNeg else `SubNegMonoid.toSub])
  if cls == `AddCommMonoid then return ← c.project `AddCommGroup.toAddCommMonoid (← vectorGroup c t)
  if cls == `Sub || cls == `Neg then
    return ← c.path (← vectorGroup c t) [`AddCommGroup.toAddGroup,`AddGroup.toSubNegMonoid, if cls == `Neg then `SubNegMonoid.toNeg else `SubNegMonoid.toSub]
  throw s!"no fixed host instance for {cls} on {c.operand t}"

inductive RingOp where | add | sub | mul | div

def RingOp.names : RingOp → Name × Name × Name
  | .add => (`Add,`instHAdd,`HAdd.hAdd)
  | .sub => (`Sub,`instHSub,`HSub.hSub)
  | .mul => (`Mul,`instHMul,`HMul.hMul)
  | .div => (`Div,`instHDiv,`HDiv.hDiv)

def RingOp.numericInstance? (op : RingOp) (t : Term Γ) : Option Name :=
  if t.isConstOf `Nat then some (match op with | .add => `instAddNat | .sub => `instSubNat | .mul => `instMulNat | .div => `Nat.instDiv)
  else if t.isConstOf `Int then some (match op with | .add => `Int.instAdd | .sub => `Int.instSub | .mul => `Int.instMul | .div => `Int.instDiv)
  else none

def RingOp.isNumericHead (op : RingOp) (head : Term Γ) (carrier : Name) : Bool := Id.run do
  let (_,inst,fn) := op.names
  let #[t,u,v,dict] := head.getAppArgs | return false
  let some fixed := op.numericInstance? t | return false
  let #[base,witness] := dict.getAppArgs | return false
  return head.isAppOf fn && [t,u,v,base].all (·.isConstOf carrier) && dict.isAppOf inst && witness.isConstOf fixed

/-- The one emission of a ring operation `fn` at carrier `t` in universe `u`, from its class
`dictionary`. -/
private def Context.emitRingOp (c : Context Γ) (op : RingOp) (u : Level) (t : Term Γ) (dictionary : Dictionary Γ) (a b : Term Γ) :
    Search (Term Γ) := do
  let (_, inst, fn) := op.names
  c.call fn [u,u,u] #[t,t,t,← c.project inst dictionary,a,b]

/-- A ring operation at a carrier whose dictionary `numericInstance?` fixes (`Nat` or `Int`). That
dictionary is a constant, so no instance is searched and the range layer emits its bounds here, in
`Search`. Any other carrier is refused. -/
def Context.numericRingOp (c : Context Γ) (op : RingOp) (t a b : Term Γ) : Search (Term Γ) := do
  let .succ u ← c.sortOf t | throw s!"expected a carrier in Type, found {c.operand t}"
  let some fixed := op.numericInstance? t | throw s!"no fixed ring operation on {c.operand t}"
  c.emitRingOp op u t (← c.fixedConstant ⟨fixed, op.names.1⟩) a b

/-- Bounds and ordinary arithmetic emit the same admitted class operation. -/
def Context.ringOp (c : Context Γ) (op : RingOp) (t a b : Term Γ) : Search (Term Γ) := do
  if (op.numericInstance? t).isSome then return ← c.numericRingOp op t a b
  let (cls, _, _) := op.names
  let u ← c.universe t
  c.emitRingOp op u t (← c.operation cls t) a b

def Context.natNumeral (c : Context Γ) (n : Nat) : Search (Term Γ) := do
  let lit : Term Γ := .lit (.natVal n)
  c.call `OfNat.ofNat [.zero] #[← c.constant `Nat, lit, ← c.fixedCall ⟨`instOfNatNat, `OfNat⟩ [] #[lit]]

/-- Emits an `OfNat.ofNat` numeral `n` at carrier `t` (`Zero` for 0, `One` for 1, `NatCast` with
`AtLeastTwo` for `n ≥ 2`). -/
def Context.numeral (c : Context Γ) (n : Nat) (t : Term Γ) : Search (Term Γ) := do
  if t.isConstOf `Nat then return ← c.natNumeral n
  let u ← c.universe t
  let lit : Term Γ := .lit (.natVal n)
  let inst ← match n with
    | 0 => c.project `Zero.toOfNat0 (← c.operation `Zero t)
    | 1 => c.project `One.toOfNat1 (← c.operation `One t)
    | k+2 => do
      let positive ← c.fixedCall ⟨`Nat.instNeZeroSucc, `NeZero⟩ [] #[← c.natNumeral k]
      let two ← c.fixedCall ⟨`Nat.instAtLeastTwoHAddOfNat, `Nat.AtLeastTwo⟩ [] #[← c.natNumeral (k+1), positive]
      c.fixedCall ⟨`instOfNatAtLeastTwo, `OfNat⟩ [u] #[t, lit, ← c.operation `NatCast t, two]
  c.call `OfNat.ofNat [u] #[t, lit, inst]

end ArtaReader
