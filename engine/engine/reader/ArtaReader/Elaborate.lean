module
public import ArtaReader.RangeReading
public import ArtaReader.Patterns
public import ArtaReader.RowShape

public section
namespace ArtaReader
open Lean
open Range (Position ReadingM currentContext)

/-- In an unannotated generator, an application f i supplies the domain of i.
Levels counted from the outside stay fixed when a nested binder is entered. -/
private def applicationHint (c : Context Γ) (index : Nat) (fn : Formula lib table Δ) :
    Formula lib table Δ → List (Term Γ)
  | .var arg => if arg.val.rev.val == index then (fn.applicationDomain? c).toList else []
  | _ => []

private def domainHints (c : Context Γ) (index : Nat) : Nat → Formula.Child lib table → SearchWork (List (Term Γ))
  | 0, _ => Search.exhausted
  | fuel+1, ⟨_, tree⟩ => do
    Search.step
    let own := match tree with
      | .select ref arg => applicationHint c index (.var ref.val) arg
      | .app fn arg | .call fn arg .. => applicationHint c index fn arg
      | _ => []
    return own ++ (← tree.children.flatMapM (domainHints c index fuel))

private def inferredDomain (c : Context Γ) (body : Formula lib table Δ) : Search (Term Γ) := do
  match (← domainHints c Γ.length body.depth ⟨_,body⟩).eraseDups with
  | [d] => return d
  | [] => throw "undetermined binder domain"
  | _ => throw "conflicting binder domains"

private def closeBinder (k : Binding) (c : Context Γ) (n : Name) (t : Term Γ)
    (body : Term ({name := n} :: Γ)) : Read (Term Γ) := do
  match k with
  | .lambda => return .lam {name := n} t body .default
  | .all => return .forallE {name := n} t body .default
  | .exists_ => c.call `Exists [← c.sortOf t] #[t, .lam {name := n} t body .default]

/-- Formula requests keep the class's structural inputs separate from
the outputs to be checked. A resource failure survives to the caller. -/
structure FormulaRows (m : Type → Type := Canonical.Check) where
  outputLevels : Name → List Nat
  resolve : {Γ : Binders} → Context Γ → Name → List Level → List (Term Γ) →
    List (Canonical.ExpectedOutput Γ) → m (Term Γ)

def FormulaRows.fromWorld (world : Canonical.Resolution) (fuel : Nat) : FormulaRows where
  outputLevels := world.outputLevels
  resolve ctx cls us inputs outputs := do
    let key ← world.key ctx cls us inputs fuel
    let some answer ← world.lookup fuel ctx key outputs
      | throw (.refused s!"no registered instance of {cls} on {PathLocator.inputs inputs ctx.operandSpan}")
    return answer.result.representative.value

/-- A node of the author's tree. Its path keys its typed node, and its operands give
its source interval. A step to a child extends both, so no node is found again from
the root: the walk costs the same at every depth. -/
private structure WrittenAt where
  path : Position
  operands : Option OperandTree

private def WrittenAt.child (w : WrittenAt) (i : Nat) : WrittenAt :=
  ⟨w.path.child i, w.operands.bind fun | .node _ children => children[i]?⟩

/-- Range declarations keep their published ordering. The source path indexes
only nodes of the author's tree; a generated expression has no such path. -/
private structure Cursor where
  site : Position
  written : Option WrittenAt
  expectedSpan : Option OperandSpan := none
  saveRoot : Bool := true

private def Cursor.root (source : Option OperandTree) (expectedSpan : Option OperandSpan := none) : Cursor :=
  {site := .root, written := some ⟨.root, source⟩, expectedSpan}

private def Cursor.subtree (p : Cursor) : Option OperandTree := p.written.bind (·.operands)

private def Cursor.path? (p : Cursor) : Option Position := p.written.map (·.path)

private def Cursor.span? (p : Cursor) := p.subtree.map OperandTree.span

private def Cursor.context (p : Cursor) (c : Context Γ) : Context Γ :=
  c.atOperand (p.span? <|> c.operandSpan) p.expectedSpan

private def Cursor.child (p : Cursor) (field : Nat) (sourceField := field) : Cursor :=
  {site := p.site.child field, written := p.written.map (·.child sourceField)}

/-- V8 on the written occurrence: what a row denotes there may not be a truth value. The emitted
call hides a checked template's body behind its name, so the test reads the denotation. The
refusal names the author's bytes. -/
private def Cursor.denoting [Monad m] [MonadExceptOf String m] (p : Cursor) (reading : Term Γ × Bool) :
    m (Term Γ) := do
  let (value, writesTruth) := reading
  if writesTruth then
    throw (match p.span? with
      | some span => s!"a truth value is written at {(PathLocator.written span).render}"
      | none => "a truth value is written through a notation")
  return value

private def Cursor.record (p : Cursor) (c : Context Γ) (t : Term Γ) : ReadingM (Term Γ) := do
  unless p.saveRoot do return t
  let some path := p.path? | return t
  Range.recordWritten path c t

section
variable {m : Type → Type} [Monad m] [MonadExceptOf String m]
  [MonadLiftT Read m] [MonadLiftT Search m] [MonadLiftT SearchWork m]
  [MonadLiftT ReadingM m] [MonadControlT ReadingM m]

/-- Keep the written guard active while its body reads operands and resolves rows. -/
private def underGuard (kind : Range.GuardKind) (pos : Position) (left : Term Γ) (body : m α) : m α :=
  controlAt ReadingM fun run => Range.underGuard kind pos left (run body)

private def inferBinders (k : Binding) (body : Formula lib table Δ)
    (readBody : Context Δ → Option (Term Δ) → m (Term Δ)) :
    {Γ : Binders} → InferredBinders Γ Δ → Context Γ → Option (Term Γ) → m (Term Γ)
  | _, .done, c, want => readBody c want
  | _, .next n rest, c, want => do
    Search.step
    if k == .lambda then
      if let some dest := want then
        let .forallE previous dom cod bi := unwrapType dest | throw "expected a function type for the lambda"
        let b : Binder := {name := n}
        let codomain := Term.rename (Γ := previous :: _) (Δ := b :: _) (fun i => ⟨i.val, i.isLt⟩) cod
        return .lam b dom (← inferBinders k body readBody rest (← c.bind n dom) (some codomain)) bi
    let t ← inferredDomain c body
    let e ← inferBinders k body readBody rest (← c.bind n t) (if k == .lambda then none else some (.sort .zero))
    closeBinder k c n t e

private def FormulaRows.template (rows : FormulaRows m) (ctx : Context Γ) : Template.TemplateInstance Γ m :=
  fun cls levels args => do
    let some sig := ctx.sigs[cls]? | throw s!"missing class signature at {cls}"
    let modes := (Canonical.ClassSignature.fromSignature sig).modes.map (· != .output)
    unless modes.length == args.length do throw s!"missing class parameter modes at {cls}"
    let some us := (levels.zipIdx.filterMap fun (u,i) => if (rows.outputLevels cls).contains i then none else some u).mapM id
      | return none
    let some inputs := ((modes.zip args).filterMap fun (input,a) => if input then some a else none).mapM id
      | return none
    let outputs := (modes.zip args).filterMap fun (input,a) =>
      if input then none else some (a.elim .bind Canonical.ExpectedOutput.check)
    some <$> rows.resolve ctx cls us inputs outputs

private def dictionary (rows : Option (FormulaRows m)) (c : Context Γ) (cls : Name)
    (levels : List Level) (inputs : List (Term Γ)) (outputs : List (Canonical.ExpectedOutput Γ))
    (fixed : Unit → Read (Term Γ)) : m (Term Γ) := do
  match rows with
  | some table => table.resolve c cls levels inputs outputs
  | none => liftM (fixed ())

private def innerSpace (rows : Option (FormulaRows m)) (c : Context Γ) (v : Term Γ) : m (Term Γ) := do
  dictionary rows c innerClass [← c.universe v] [v] [.bind] fun _ => c.innerSpace v

/-- Unlike an inner space, VectorSpace has two inputs. ScalarTag supplies
the field in the direction checked at the formal binder's declaration. -/
private def vectorSpace (rows : Option (FormulaRows m)) (c : Context Γ) (v : Term Γ) : m (Term Γ) := do
  let some rows := rows | return ← c.vectorSpace v
  let u ← c.universe v
  let tag ← rows.resolve c `Corpus.Axler.ScalarTag [u] [v] [.bind]
  let f ← (← c.typeOf tag).lastArg c.operandSpan
  rows.resolve c vectorClass [u] [v,f] []

private def scalars (rows : Option (FormulaRows m)) (c : Context Γ) (space : Term Γ) : m (Term Γ) := do
  let #[v,f] := (← c.typeOf space).getAppArgs | throw "expected a space and its scalar field"
  dictionary rows c `Arta.Standing.Scalars [← c.sortOf v] [v] [.check (← c.carrier f)] fun _ => c.scalars space

private def scalarField (rows : Option (FormulaRows m)) (c : Context Γ) (t : Term Γ) : m (Term Γ) := do
  dictionary rows c `RCLike [← c.universe t] [t] [] fun _ => c.rc t

private def cast (rows : Option (FormulaRows m)) (c : Context Γ) (x t : Term Γ) : m (Term Γ) :=
  c.castWith (scalarField rows c) x t

/-- Each written argument extends the application past any dictionaries it
determines. Its preceding function is the reading of the corresponding call head. -/
private structure HostApplication (Γ : Binders) where
  term : Term Γ
  prefixes : Array (Term Γ) := #[]

private def HostApplication.argument (call : HostApplication Γ) (value : Term Γ)
    (instances : Array (Term Γ) := #[]) : HostApplication Γ :=
  ⟨(call.term.app value).apps instances, call.prefixes.push call.term⟩

private def realPartFunction (rows : Option (FormulaRows m)) (c : Context Γ) (n : Name) (t : Term Γ) : m (Term Γ) := do
  let u ← c.universe t
  let rc ← scalarField rows c t
  let hom ← c.call n [u] #[t,rc]
  let h ← c.typeOf hom
  let args := h.getAppArgs
  let #[a,b,_,_] := args | throw "expected an additive homomorphism"
  let v ← c.universe b
  let arg : Binder := {name := `x}
  let family := Term.lam arg a (b.weaken arg) .default
  let hLevel ← c.sortOf h
  let inst ← dictionary rows c `DFunLike [hLevel] [h] [.check a,.check family] fun _ =>
    c.call `AddMonoidHom.instFunLike [u,v] args
  c.call `DFunLike.coe [hLevel, .succ u, .succ v] #[h,a,family,inst,hom]

private def linearMapType (rows : Option (FormulaRows m)) (c : Context Γ) (t x : Term Γ) : m (HostApplication Γ) := do
  let v ← vectorSpace rows c t
  let f ← (← c.typeOf v).lastArg c.operandSpan
  let w ← c.asType x
  let vw ← vectorSpace rows c w
  unless (← (← c.typeOf vw).lastArg c.operandSpan) == f do throw "linear map has different scalar fields"
  let levels := [← c.universe t, ← c.universe w]
  let scalar ← scalars rows c v
  let head : HostApplication Γ := ⟨← c.call `Corpus.Axler.LinearMap levels #[f], #[]⟩
  return (head.argument t #[v,scalar]).argument w #[vw]

private def readNumeral (rows : Option (FormulaRows m)) (c : Context Γ) (n : Nat)
    (carrier : Term Γ) : m (Term Γ) := do
  let some rows := rows | return ← c.numeral n carrier
  let u ← c.universe carrier
  let index := Term.lit (.natVal n)
  let inst ← rows.resolve c `OfNat [u] [carrier,index] []
  c.call `OfNat.ofNat [u] #[carrier,index,inst]

/-- Dispatch once on the manifest identity. Source never selects implicit
arguments by inspecting binder annotations in the inert export. -/
private def applyName (rows : Option (FormulaRows m)) (c : Context Γ) (h : HostName)
    (args : List (Term Γ)) (want : Option (Term Γ)) (spans : List (Option OperandSpan) := []) : m (HostApplication Γ) := do
  let arg := fun (i : Nat) => c.atOperand (spans[i]?.join <|> c.operandSpan)
  let n := h.kernelName
  let arityError : m (HostApplication Γ) := throw s!"no fixed calling convention for {n} at arity {args.length}"
  let start := fun (t : Term Γ) => (⟨t, #[]⟩ : HostApplication Γ)
  match h with
  | .nat | .int | .real | .complex | .fieldChoice =>
    unless args.isEmpty do return ← arityError
    return start (← c.constant n)
  | .rangeIndex =>
    let [lo,len] := args | return ← arityError
    let nat ← c.constant `Nat
    let lo ← cast rows (arg 0) lo nat
    let len ← cast rows (arg 1) len nat
    return ((start (← c.call n [] #[])).argument lo).argument len
  | .fin =>
    let [x] := args | return ← arityError
    let value ← cast rows (arg 0) x (← c.constant `Nat)
    return (start (← c.call n [] #[])).argument value
  | .finset | .set | .list | .withBot | .norm =>
    let [x] := args | return ← arityError
    let t ← (arg 0).asType x
    return (start (← c.call n [← c.universe t] #[])).argument t
  | .outParam =>
    let [x] := args | return ← arityError
    let t ← (arg 0).asType x
    return (start (← c.call n [← c.sortOf t] #[])).argument t
  | .innerSpace =>
    let [x,f] := args | return ← arityError
    let t ← (arg 0).asType x
    let u ← c.universe t
    let field ← cast rows (arg 1) f (← c.constant scalarChoice)
    return ((start (← c.call n [u] #[])).argument t).argument field
  | .scalars =>
    let [x,y] := args | return ← arityError
    let v ← (arg 0).asType x
    let f ← (arg 1).asType y
    return ((start (← c.call n [← c.sortOf f, ← c.sortOf v] #[])).argument v).argument f
  | .linearMap =>
    let [x,y] := args | return ← arityError
    linearMapType rows (arg 1) (← (arg 0).asType x) y
  | .realPart | .imagPart =>
    let [x] := args | return ← arityError
    return (start (← realPartFunction rows (arg 0) n (← (arg 0).typeOf x))).argument x
  | .star =>
    let [x] := args | return ← arityError
    let t ← c.typeOf x
    let u ← c.universe t
    let inst ← dictionary rows (arg 0) `Star [u] [t] [] fun _ => (arg 0).operation `Star t
    return (start (← c.call n [u] #[t,inst])).argument x
  | .sqrt =>
    let [x] := args | return ← arityError
    let value ← cast rows (arg 0) x (← c.constant `Real)
    return (start (← c.call n [] #[])).argument value
  | .orthogonal =>
    let [x,y] := args | return ← arityError
    let t ← c.typeOf x
    let i ← innerSpace rows (arg 0) t
    let u ← c.universe t
    let inputs := #[← (← c.typeOf i).lastArg c.operandSpan, t, i, ← scalars rows c (← vectorSpace rows c t)]
    let y ← cast rows (arg 1) y t
    return ((start (← c.call n [u] inputs)).argument x).argument y
  | .vectorNorm =>
    unless args.isEmpty do return ← arityError
    let some (.forallE _ t _ _) := want | throw "vectorNorm needs its function domain"
    let i ← innerSpace rows c t
    return start (← c.call n [← c.universe t] #[← (← c.typeOf i).lastArg c.operandSpan,t,i,← scalars rows c (← vectorSpace rows c t)])

/-- Read the explicit argument domain from the export. A name whose implicit arguments are
not yet determined is handled by its existing call convention. -/
private def fixedArgumentDomain (c : Context Γ) (name : HostName) (previous : List (Term Γ)) :
    Option (Term Γ) := do
  let sig ← c.sigs[name.kernelName]?
  guard sig.levels.isEmpty
  let mut type ← (c.typeOf (.const name.kernelName [])).toOption
  for value in previous do
    let .forallE _ _ body .default := unwrapType type | none
    type := (body.instantiate value).headBeta
  let .forallE _ domain _ .default := unwrapType type | none
  return domain

private def applyLocal (rows : Option (FormulaRows m)) (pos : Cursor) (c : Context Γ) (f x : Term Γ) (functionSpan argumentSpan : Option OperandSpan) : m (Term Γ) := do
  let c := (← currentContext c).atOperand functionSpan
  let arg := c.atOperand argumentSpan
  let t ← c.typeOf f
  if let .forallE _ dom _ _ := unwrapType t then
    let index ← if dom.isAppOfArity rangeIndexName 2 then liftM (Range.readIndex pos.site arg dom x) else cast rows arg x dom
    return .app f index
  if t.isAppOfArity `Corpus.Axler.LinearMap 6 then
    let .const _ us := t.getAppFn | throw "invalid linear map"
    let args := t.getAppArgs
    let some d := args[1]? | throw "missing linear map domain"
    return ← c.call `Corpus.Axler.LinearMap.toFun us (args ++ #[f,← cast rows arg x d])
  throw s!"no function row for {c.operand f}"

/-- Keep the actual source path of each argument while retaining the legacy
flat application order for range declarations. A multi-argument call has a
single result node. A curried application has a result at each application. -/
private structure CallArgument (lib : Library) (table : BookTable) (Γ : Binders) where
  formula : Formula lib table Γ
  path : Option WrittenAt
  partialResult : Option WrittenAt

private def spine (t : Formula lib table Γ) (path : Option WrittenAt) (inner : Bool)
    (tail : List (CallArgument lib table Γ)) :
    Formula lib table Γ × Option WrittenAt × List (CallArgument lib table Γ) :=
  let within := fun (i : Nat) => path.map (·.child i)
  let result := if inner then path else none
  match t with
  | .app f a => spine f (within 0) true (⟨a, within 1, result⟩ :: tail)
  | .select v a => (.var v.val, none, ⟨a, within 0, result⟩ :: tail)
  | .call f a n more =>
    let args := (a :: (List.finRange n).map more).zipIdx.map fun (arg,i) =>
      ⟨arg, within (i+1), if i == n then result else none⟩
    spine f (within 0) true (args ++ tail)
  | f => (f, path, tail)

private abbrev ReadOperand (m : Type → Type) (lib : Library) (table : BookTable) (Γ : Binders) :=
  Nat → Formula lib table Γ → Option (Term Γ) → m (Term Γ)

private abbrev ReadAt (m : Type → Type) (lib : Library) (table : BookTable) (Γ : Binders) :=
  Cursor → Formula lib table Γ → Option (Term Γ) → m (Term Γ)

/-- Arithmetic and numerals take their carrier from the enclosing operation.
All other leaves already have their scoped reading, including any range sites. -/
private structure Operand (m : Type → Type) (Γ : Binders) where
  /-- The types of the determined operands beneath this one, as a set. A numeral offers none. -/
  offered : Array (Term Γ)
  complete : Context Γ → Term Γ → m (Term Γ)
  direct : Bool := false
  span : Option OperandSpan := none

private def Operand.atCarrier (o : Operand m Γ) (c : Context Γ) (t : Term Γ) : m (Term Γ) :=
  o.complete (c.atOperand (o.span <|> c.operandSpan) c.expectedSpan) t

/-- The carrier elected from everything offered. Ranges that share none fall to the numeric
default, as `numericCarrier` gives it. -/
private def offeredCarrier (offered : Array (Term Γ)) : Option (Term Γ) :=
  if offered.isEmpty then none else some ((electCarrier offered).getD (.const `Nat []))

private def Operand.carrier? (o : Operand m Γ) : Option (Term Γ) := offeredCarrier o.offered

/-- Join what two sides offer. The carrier is elected from the whole set, so it does not depend on
which side, or which grouping, met an operand first. Ranges alone are left to the numeric default. -/
private def combineCarriers (left right : Option OperandSpan) (a b : Array (Term Γ)) : Read (Array (Term Γ)) := do
  let offered := offerCarriers a b
  if offered.all (·.isAppOfArity rangeIndexName 2) || (electCarrier offered).isSome then return offered
  let (some x, some y) := (offeredCarrier a, offeredCarrier b) | throw "no common carrier"
  throw s!"no common carrier for {PathLocator.ofOperand {} x left} and {PathLocator.ofOperand {} y right}"

private def numericCarrier (hint : Option (Term Γ)) : Term Γ :=
  (hint.filter fun t => !t.isAppOfArity rangeIndexName 2).getD (.const `Nat [])

private def InfixOp.ring? : InfixOp → Option RingOp
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div
  | .eq | .ne | .le | .lt | .and | .or | .iff | .smul | .pow => none

private def ringAt (rows : Option (FormulaRows m)) (c : Context Γ) (op : RingOp) (t x y : Term Γ) : m (Term Γ) := do
  let some rows := rows | return ← c.ringOp op t x y
  let (_, _, head) := op.names
  let u ← c.universe t
  let inst ← rows.resolve c head.getPrefix [u,u] [t,t] [.check t]
  c.call head [u,u,u] #[t,t,t,inst,x,y]

private def powerAt (rows : Option (FormulaRows m)) (c : Context Γ) (t x y : Term Γ) : m (Term Γ) := do
  let u ← c.universe t
  let nat ← c.constant `Nat
  let inst ← dictionary rows c `HPow [u,.zero] [t,nat] [.check t] fun _ => do
    let pow ← c.path (← c.operation `Monoid t) [`Monoid.toNPow,`NPow.toPow]
    c.call `instHPow [u,.zero] #[t,nat,pow]
  c.call `HPow.hPow [u,.zero,u] #[t,nat,t,inst,x,y]

/-- Resolve each written operand once, left to right. The arithmetic constructors
can then choose the common carrier without visiting a written selection again. -/
private def operand (rows : Option (FormulaRows m)) (c : Context Γ) (read : ReadAt m lib table Γ) (pos : Cursor) (f : Formula lib table Γ) : m (Operand m Γ) := do
  let finish := fun (ctx : Context Γ) (t : Term Γ) => liftM (m := ReadingM) (pos.record ctx t)
  match f with
  | .numeral n => return ⟨#[], fun ctx t => do finish ctx (← readNumeral rows ctx n t), false, pos.span?⟩
  | .binary op a b =>
    if let some ring := op.ring? then
      let x ← operand rows c read (pos.child 0) a
      let y ← operand rows c read (pos.child 1) b
      return ⟨← combineCarriers (pos.child 0).span? (pos.child 1).span? x.offered y.offered, fun ctx t => do
        let result ← ringAt rows ctx ring t (← x.atCarrier ctx t) (← y.atCarrier ctx t)
        finish ctx (← Range.recordOperation pos.site ctx result), false, pos.span?⟩
    if op == .pow then
      let x ← operand rows c read (pos.child 0) a
      let y ← read (pos.child 1) b (some (← c.constant `Nat))
      return ⟨x.offered, fun ctx t => do finish ctx (← powerAt rows ctx t (← x.atCarrier ctx t) y), false, pos.span?⟩
  | .unary .negative a =>
    let x ← operand rows c read (pos.child 0) a
    return ⟨x.offered, fun ctx t => do
      let u ← ctx.universe t
      let inst ← dictionary rows ctx `Neg [u] [t] [] fun _ => ctx.operation `Neg t
      finish ctx (← ctx.call `Neg.neg [u] #[t,inst,← x.atCarrier ctx t]), false, pos.span?⟩
  | _ => pure ()
  let value ← read {pos with saveRoot := false} f none
  let type ← (← currentContext c).typeOf value
  return ⟨#[type], fun ctx t => do finish ctx (← if t == type then pure value else cast rows ctx value t), true, pos.span?⟩

private def scalarAction (rows : Option (FormulaRows m)) (c : Context Γ) (t : Term Γ) (a v : Operand m Γ) (compact := false) : m (Term Γ) := do
  let space ← vectorSpace rows c t
  let scalar ← c.carrier (← (← c.typeOf space).lastArg c.operandSpan)
  if compact && !a.carrier?.any (fun s => s.scalarRepresentative == scalar.scalarRepresentative) then
    throw "compact product has incompatible scalar and vector carriers"
  if let some carrier := a.carrier? then
    let source := unwrapType carrier
    let target := unwrapType scalar
    unless source.scalarRepresentative.sameType target.scalarRepresentative || c.sameRange source target do
      throw "scalar operand requires an explicit cast to the field of the vector"
  let s ← c.universe scalar
  let u ← c.universe t
  let inst ← dictionary rows c `HSMul [s,u] [scalar,t] [.check t] fun _ => do
    c.call `Arta.Standing.numeralScalars [s,u] #[t,scalar,← c.scalars space,
      ← c.project `Corpus.Axler.VectorSpace.toSMul space]
  c.call `HSMul.hSMul [s,u,u] #[scalar,t,t,inst,← a.atCarrier c scalar,← v.atCarrier c t]

private def readBinary (rows : Option (FormulaRows m)) (c : Context Γ) (pos : Cursor) (op : InfixOp) (a b : Formula lib table Γ)
    (want : Option (Term Γ)) (read : ReadAt m lib table Γ) : m (Term Γ) := do
  let logical := fun n (kind : Option Range.GuardKind) => do
    let left ← read (pos.child 0) a (some (.sort .zero))
    let right := read (pos.child 1) b (some (.sort .zero))
    let right ← match kind with
      | some k => underGuard k (pos.site.child 0) left right
      | none => right
    c.call n [] #[left,right]
  match op with
  | .iff => logical `Iff none
  | .and => logical `And (some .conjunction)
  | .or => logical `Or (some .disjunction)
  | .add | .sub | .mul | .div | .pow =>
    let x ← operand rows c read {pos with saveRoot := false} (.binary op a b)
    let hint := offeredCarrier (← combineCarriers pos.span? pos.expectedSpan x.offered (want.filter fun e => !e.isSort).toArray)
    x.atCarrier (← currentContext c) (numericCarrier hint)
  | .smul =>
    let x ← operand rows c read (pos.child 0) a
    let y ← operand rows c read (pos.child 1) b
    scalarAction rows (← currentContext c) (numericCarrier y.carrier?) x y
  | .eq | .ne | .le | .lt =>
    let x ← operand rows c read (pos.child 0) a
    let y ← operand rows c read (pos.child 1) b
    let c ← currentContext c
    let hint := offeredCarrier (← combineCarriers (pos.child 0).span? (pos.child 1).span? x.offered y.offered)
    let t := match x.carrier?, y.carrier? with
      | some p, some q => if x.direct && y.direct && c.sameRange p q then c.rangeRepresentative p q else numericCarrier hint
      | _, _ => numericCarrier hint
    let left ← x.atCarrier c t
    let right ← y.atCarrier c t
    if op == .eq || op == .ne then
      c.call (if op == .eq then `Eq else `Ne) [← c.sortOf t] #[t,left,right]
    else
      let (cls, fn) := if op == .le then (`LE, `LE.le) else (`LT, `LT.lt)
      let u ← c.universe t
      let inst ← dictionary rows c cls [u] [t] [] fun _ => c.operation cls t
      c.call fn [u] #[t,inst,left,right]

private def readPrefix (rows : Option (FormulaRows m)) (c : Context Γ) (pos : Cursor) (op : UnaryOp) (a : Formula lib table Γ)
    (want : Option (Term Γ)) (read : ReadOperand m lib table Γ) : m (Term Γ) := do
  let c := (pos.child 0).context c
  match op with
  | .norm =>
    let x ← read 0 a none
    let t ← c.typeOf x
    let u ← c.universe t
    let inst ← dictionary rows c `Norm [u] [t] [] fun _ => c.operation `Norm t
    c.call `Norm.norm [u] #[t,inst,x]
  | .sqrt => Range.recordOperation pos.site c (← c.call `Real.sqrt [] #[← read 0 a (some (← c.constant `Real))])
  | .square => do
    let x ← read 0 a (want.filter fun e => !e.isSort)
    powerAt rows (← currentContext c) (← (← currentContext c).typeOf x) x (← c.natNumeral 2)
  | .inverse | .negative => do
    let x ← read 0 a (want.filter fun e => !e.isSort)
    let t ← c.typeOf x
    let (cls, name) := if op == .inverse then (`Inv, `Inv.inv) else (`Neg, `Neg.neg)
    let u ← c.universe t
    let inst ← dictionary rows c cls [u] [t] [] fun _ => c.operation cls t
    c.call name [u] #[t,inst,x]
  | .negation => c.call `Not [] #[← read 0 a (some (.sort .zero))]
  | .constructor =>
    let some t := want | throw "constructor needs an expected structure"
    unless t.isAppOfArity `Norm 1 do throw "no constructor row for expected type"
    let v ← t.lastArg c.operandSpan
    let slot : Binder := {name := .anonymous}
    let fn ← read 0 a (some (.forallE slot v ((← c.constant `Real).weaken slot) .default))
    c.call `Norm.mk [← c.universe v] #[v,fn]

private def readBigOp (rows : Option (FormulaRows m)) (op : BigOp) (c : Context Γ) (n : Name) (d set : Term Γ)
    (body : Context ({name := n} :: Γ) → m (Term ({name := n} :: Γ))) : m (Term Γ) := do
  let inner ← c.bind n d
  let e ← body inner
  let t ← (← currentContext inner).typeOf e
  -- A finite sum or product has one carrier for all of its entries.
  let some carrier := t.dropNewest | throw s!"{op.token} carrier depends on its index"
  let fn := Term.lam {name := n} d e .default
  let (name, cls) := match op with
    | .sum => (`Finset.sum, `AddCommMonoid)
    | .product => (`Finset.prod, `CommMonoid)
  let u ← c.universe carrier
  let inst ← dictionary rows c cls [u] [carrier] [] fun _ => c.operation cls carrier
  c.call name [← c.universe d,u] #[d,carrier,inst,set,fn]

private def readList (c : Context Γ) (xs : Entries lib table Γ) (expected : Option (Term Γ))
    (read : ReadOperand m lib table Γ) : m (Term Γ) := do
  let some (.forallE _ d body _) := expected | throw "an explicit list needs its range and element type"
  unless d.isAppOfArity rangeIndexName 2 do throw "expected a range family for the list literal"
  let #[lo, len] := d.getAppArgs | throw "invalid range domain"
  let some t := body.dropNewest | throw "list elements need a common type"
  let vs ← xs.toList.zipIdx.mapM (fun (x, i) => read i x (some t))
  unless c.natValue? len == some vs.length do throw "list length differs from the expected range"
  let u ← c.universe t
  let nil ← c.call `Arta.Almanac.RangeLists.empty [u] #[t,lo]
  let (_, value) ← vs.foldrM (init := (0, nil)) fun v (n, tail) => do
    let next ← c.call `Arta.Almanac.RangeLists.cons [u] #[lo,← c.natNumeral n,t,v,tail]
    return (n+1, next)
  return value

private abbrev ReadChild (m : Type → Type) (lib : Library) (table : BookTable) := {Δ : Binders} → Context Δ → Cursor → Formula lib table Δ →
  Option (Term Δ) → m (Term Δ)

private def readBinderBody (k : Binding) (read : ReadChild m lib table) (c : Context Γ) (pos : Cursor)
    (body : Formula lib table Γ) : m (Term Γ) := do
  match k with
  | .lambda => read c pos body none
  | .exists_ => read c pos body (some (.sort .zero))
  | .all =>
    let result ← read c pos body none
    (pos.context (← currentContext c)).asType result

private inductive GroupDomain (Γ : Binders) (family : Bool) where
  | typed (type : Term Γ)
  | members (carrier membership : Term Γ) (ordinary : family = false)

private def GroupDomain.carrier : GroupDomain Γ family → Term Γ
  | .typed t | .members t _ _ => t

/-- The collection is a single written child of the group. All introduced names
reuse its typed membership function, weakened into their actual prefixes. -/
private def membershipDomain (c : Context Γ) (s : Term Γ) : Read (GroupDomain Γ false) := do
  let st ← c.typeOf s
  let some α := st.getAppArgs[0]? | throw "membership requires a collection"
  let u ← c.universe α
  let inst ← if st.isAppOfArity `Set 1 then c.call `Set.instMembership [u] #[α]
    else if st.isAppOfArity `List 1 then c.call `List.instMembership [u] #[α]
    else if st.isAppOfArity `Finset 1 then
      c.call `SetLike.instMembership [u,u] #[st,α,← c.call `Finset.instSetLike [u] #[α]]
    else throw "membership requires a set or list"
  return .members α (← c.call `Membership.mem [u,← c.universe st] #[α,st,inst,s]) rfl

/-- Both kinds of written group enter the body at the same source position.
The membership premises extend only the kernel scope. -/
private def bindGroup (k : Binding) (read : ReadChild m lib table) (pos : Cursor) (c : Context Γ)
    (domain : GroupDomain Γ family) : (names : List Ident) →
    Formula lib table (bindNames Γ family names) → m (Term Γ)
  | [], body => match domain with
    | .typed _ => readBinderBody k read c (pos.child 1) body
    | .members .. => read c (pos.child 1) body (some (.sort .zero))
  | n :: ns, body => do
    let b : Binder := {name := n, rangeFamily := family}
    let t := domain.carrier
    let inner ← c.bind n t family
    let t' := t.weaken b
    match domain with
    | .typed _ =>
      let e ← bindGroup k read pos inner (.typed (family := family) t') ns body
      match k with
      | .lambda => return .lam b t e .default
      | .all => return .forallE b t e .default
      | .exists_ => c.call `Exists [← c.sortOf t] #[t,.lam b t e .default]
    | .members _ member ordinary =>
      let member' := member.weaken b
      let premise := member'.app (.var 0)
      match k with
      | .lambda => throw "a membership quantifier must be universal or existential"
      | .all =>
        let e ← bindGroup k read pos (inner.underArrow premise) (.members (t'.weaken _) (member'.weaken _) ordinary)
          ns (← body.weakenGroup (family := family) ns implicationBinder)
        return .forallE b t (.forallE implicationBinder premise e .default) .default
      | .exists_ =>
        let e ← underGuard .conjunction (pos.site.child 0) premise
          (bindGroup k read pos inner (.members t' member' ordinary) ns body)
        c.call `Exists [← c.sortOf t] #[t,.lam b t (← inner.call `And [] #[premise,e]) .default]

/-- A range operand is read in the outer telescope. Its signed value belongs
to the written row even when the host term uses only natural parameters. -/
private def coordinateReading (c : Context Γ) (path : Option Position) :
    Formula lib table Δ → ReadingM (Endpoint.Reading Γ)
  | .var i => do
    let some (.coordinate j) := (Endpoint.coordinate i).inPrefix c
      | throw "an endpoint must be a natural or a range coordinate"
    record (.coordinate j)
  | .numeral n => record (.numeral n)
  | .binary op a b => do
    let left ← coordinateReading c (path.map (·.child 0)) a
    let right ← coordinateReading c (path.map (·.child 1)) b
    match op with
    | .add => record (left.add right)
    | .sub => record (left.sub right)
    | .mul => record (left.mul right)
    | _ => throw "expected coordinate arithmetic at range endpoint"
  | .ascribe a (.global h _) => do
    unless h.val == .nat do throw "expected a natural endpoint"
    let value ← coordinateReading c (path.map (·.child 0)) a
    if let some p := path then discard <| Range.recordWritten (p.child 1) c (← c.constant `Nat)
    record value
  | _ => throw "expected coordinate arithmetic at range endpoint"
where
  record (value : Endpoint.Reading Γ) : ReadingM (Endpoint.Reading Γ) := do
    if let some p := path then Range.insertWritten p (.ofEndpoint c value)
    return value

private def writtenRange (pos : Cursor) (c : Context Γ) (lo hi : Formula lib table Γ) : ReadingM (Term Γ) := do
  let a ← coordinateReading c (pos.child 0).path? lo
  let b ← coordinateReading c (pos.child 1).path? hi
  Range.readFormation pos.site ((pos.child 0).context c) (← Range.formationWith c a b)

private def naturalAscription? : Formula lib table Γ → Option (Formula lib table Γ)
  | .ascribe value (.global head _) => if head.val == .nat then some value else none
  | _ => none

/-- An ellipsis endpoint denotes the abstracted body under its index. At a
varying coordinate, retain the actual written bound in the outer telescope. -/
private def recordPattern (c : Context Γ) (rows : Range.WrittenNodes) :
    Nat → Formula.Child lib table → Formula.Child lib table → Position → Position → ReadingM Unit
  | 0, _, _, _, _ => liftM Search.exhausted
  | fuel+1, ⟨_, body⟩, ⟨_, source⟩, bodyPath, path => do
    if let .var i := body then
      if i.val.rev.val == Γ.length then
        return ← discard (coordinateReading c (some path) source)
    let some row := rows.find? bodyPath | throw s!"missing typed ellipsis body at {bodyPath}"
    -- Coordinate comparison ignores a natural ascription. Reuse the typed value
    -- at the written operand and give each annotation its own source row.
    match naturalAscription? body, naturalAscription? source with
    | some value, none =>
      return ← recordPattern c rows fuel ⟨_, value⟩ ⟨_, source⟩ (bodyPath.child 0) path
    | none, some value =>
      Range.insertWritten path row
      discard <| Range.recordWritten (path.child 1) row.context (← row.context.constant `Nat)
      return ← recordPattern c rows fuel ⟨_, body⟩ ⟨_, value⟩ bodyPath (path.child 0)
    | _, _ => pure ()
    Range.insertWritten path row
    let children := source.children
    unless children.length == body.children.length do throw "ellipsis abstraction changed a fixed source node"
    for ((b, s), i) in (body.children.zip children).zipIdx do
      recordPattern c rows fuel b s (bodyPath.child i) (path.child i)

private def readPattern (pos : Cursor) (start : Nat) (c : Context Γ) (leading : Entries lib table Γ) (first last : Formula lib table Γ)
    (want : Option (Term Γ)) (read : ReadChild m lib table) :
    m (Term Γ × Term ({name := ellipsisIndex} :: Γ)) := do
  let pattern ← expandEllipsis c leading first last
  let domain ← Range.readRange pos.site c pattern.lower pattern.upper
  let inner ← c.bind ellipsisIndex domain
  let outer ← Range.swapWritten .empty
  let firstIndex := start + leading.toList.length
  let templateIndex := if pattern.displayed.isEmpty then firstIndex else firstIndex + 1
  let body ← read inner {Cursor.root (pos.child templateIndex).subtree with site := pos.site.child 1} pattern.body (want.map (·.weaken _))
  let bodyRows ← Range.swapWritten outer
  if let some path := pos.path? then
    let save := fun (source : Formula _ _ _) index =>
      recordPattern c bodyRows (source.depth + pattern.body.depth) ⟨_,pattern.body⟩ ⟨_,source⟩ .root (path.child index)
    save last (firstIndex + 1)
    if pattern.displayed.isEmpty then save first firstIndex
  if !pattern.displayed.isEmpty then
    let some carrier := (← (← currentContext inner).typeOf body).dropNewest
      | throw "displayed values need a common element type"
    for (value, j) in pattern.displayed.zipIdx do
      let g ← Range.LeadingGuard.make c domain j (← pattern.offsetKeys c j value)
      let site := (pos.site.child 0).child j
      let written ← read (c.underArrow g.condition (some (domain,j))) {site := site.child 0, written := pos.written.map (·.child (start + j))} (← value.weaken implicationBinder)
        (some (carrier.weaken implicationBinder))
      Range.recordLeading site c g ellipsisIndex body written
  return (domain, body)

private def readSegments (pos : Cursor) (c : Context Γ) (pieces : Segments lib table Γ)
    (read : ReadChild m lib table) : m (Term Γ) := do
  go 0 0 none pieces
where
  piece (i start : Nat) (leading : Entries lib table Γ) (first last : Formula lib table Γ) : m (Term Γ) := do
    let (domain, body) ← readPattern {pos with site := pos.site.child i} start c leading first last none read
    return .lam {name := ellipsisIndex} domain body .default
  appendTo (c : Context Γ) (previous : Option (Term Γ)) (v : Term Γ) : Read (Term Γ) := do
    let some u := previous | return v
    let .forallE _ dr elem _ ← c.typeOf u | throw "first segment needs a range"
    let .forallE _ ds next _ ← c.typeOf v | throw "next segment needs a range"
    let some t := elem.dropNewest | throw "list element type depends on its index"
    unless next.dropNewest == some t do throw "segments have different element types"
    let #[a,m] := dr.getAppArgs | throw "invalid first segment domain"
    let #[b,n] := ds.getAppArgs | throw "invalid next segment domain"
    c.call `Arta.Almanac.RangeLists.append [← c.universe t] #[a,b,m,n,t,u,v]
  go (i start : Nat) (acc : Option (Term Γ)) : Segments lib table Γ → m (Term Γ)
    | .last pre a b => do let v ← piece i start pre a b; appendTo (c := ← currentContext c) acc v
    | .cons pre a b rest => do
      let v ← piece i start pre a b
      go (i+1) (start + pre.toList.length + 2) (some (← appendTo (c := ← currentContext c) acc v)) rest

private def needsExpected : Formula lib table Γ → Bool
  | .numeral _ | .bindInferred .lambda .. => true
  | .binary .add a b | .binary .sub a b | .binary .mul a b | .binary .div a b => needsExpected a && needsExpected b
  | .binary .pow a _ | .unary .inverse a | .unary .negative a | .unary .square a => needsExpected a
  | _ => false

private def readField (rows : Option (FormulaRows m)) (c : Context Γ) (kind : Category) (read : Option (Term Γ) → m (Term Γ))
    (want : Option (Term Γ)) : m (Term Γ) := do
  match kind with
  | .term => read want
  | .type =>
    let x ← read want
    (← currentContext c).asType x
  | .proposition =>
    let p ← read (some (.sort .zero))
    if let some t := want then cast rows (← currentContext c) p t else pure p

private def checkFormation (field : Category) : Nat → Formula.Child lib table → Canonical.Check Unit
  | 0, _ => throw (.noVerdict "formation exceeds formula depth")
  | fuel+1, ⟨_, tree⟩ => do
    match tree with
    | .typeStar _ => match field with
      | .term => throw (.refused "Type* requires a type field")
      | .proposition => throw (.refused "Type* is not a proposition")
      | .type => pure ()
    | .generator _ _ _ k _ f _ b => do
      let inner := if field == .type then .term else field
      (List.finRange k.count).forM fun j => checkFormation inner fuel ⟨_, f j⟩
      checkFormation inner fuel ⟨_,b⟩
    | .book row _ _ f =>
      (List.finRange _).forM fun j =>
        checkFormation (if field == .type then (table.rows.get row).pattern.category j else field) fuel ⟨_, f j⟩
    | _ => tree.children.forM (checkFormation field fuel)

/-- Source operands are checked in the outer context. Only the abstracted
body sees the index, whose type is fixed by the collection or endpoints. -/
private def generatorSource (pos : Cursor) (c : Context Γ) (read : ReadOperand m lib table Γ) : (k : DomainForm) →
    (Fin k.count → Formula lib table Γ) → m (Term Γ × (Fin k.count → Term Γ))
  | .collection, sources => do
    let set ← read 0 (sources 0) none
    let st ← c.typeOf set
    unless st.isAppOfArity `Finset 1 do throw "generator domain must be a finite set"
    return (← st.lastArg c.operandSpan, fun _ => set)
  | .interval, sources => do
    let lower ← coordinateReading c (pos.child 0).path? (sources 0)
    let upper ← coordinateReading c (pos.child 1).path? (sources 1)
    let bounds ← liftM (m := ReadingM) (liftM (Range.closedBounds lower upper))
    bounds.arguments c

private def elaborateAt (rows : Option (FormulaRows m)) (lib : Library) (table : BookTable) : Nat → {Γ : Binders} → Context Γ → Cursor → Formula lib table Γ → Option (Term Γ) → m (Term Γ)
  | 0, _, _, _, _, _ => liftM Search.exhausted
  | fuel+1, _, c, pos, tree, want => do
    Search.step
    let c := pos.context (← currentContext c)
    let read : ReadOperand m lib table _ := fun child => elaborateAt rows lib table fuel c (pos.child child)
    let term ← match tree with
      | .typeStar occurrence => do
        let determined := want.bind fun
          | .sort (.succ (.succ u)) => some u
          | _ => none
        match determined with
        | some u => pure (.sort (.succ u))
        | none =>
          unless c.scope.site == .heading do throw "free universe outside a heading"
          pure (.sort (.succ (.param (.num c.freshLevel occurrence))))
      | .var i => pure (.var i.val)
      | .arrow a b => do
        let dom ← ((pos.child 0).context c).asType (← read 0 a none)
        let inner := c.underArrow dom
        let cod ← ((pos.child 1).context inner).asType (← elaborateAt rows lib table fuel inner (pos.child 1) b none)
        pure (.forallE implicationBinder dom cod .default)
      | .compound _ a b => do
        let readAt := elaborateAt rows lib table fuel c
        let x ← operand rows c readAt (pos.child 0) a
        let y ← operand rows c readAt (pos.child 1) b
        let c ← currentContext c
        let ta := numericCarrier x.carrier?
        let tb := numericCarrier y.carrier?
        unless ta.isConstOf `Real || ta.isConstOf `Complex || ta.isAppOfArity scalarCarrier 1 do
          throw "a compact product needs a scalar on the left"
        if ta.scalarRepresentative == tb.scalarRepresentative then
          let offers := offerCarriers x.offered y.offered
          let t := numericCarrier (offeredCarrier (← combineCarriers (pos.child 0).span? pos.expectedSpan offers
            (want.filter fun e => !e.isSort).toArray))
          ringAt rows c .mul t (← x.atCarrier c t) (← y.atCarrier c t)
        else
          scalarAction rows c tb x y true
      | .range lo hi => writtenRange pos c lo hi
      | .explicitList xs => readList c xs want read
      | .segmentList pieces => readSegments pos c pieces (elaborateAt rows lib table fuel)
      | .pair a b => do
        let types := want.filter (·.isAppOfArity `Prod 2) |>.map Term.getAppArgs
        let left ← read 0 a (types.bind (·[0]?))
        let right ← read 1 b (types.bind (·[1]?))
        let t ← c.typeOf left
        let s ← c.typeOf right
        c.call `Prod.mk [← c.universe t, ← c.universe s] #[t,s,left,right]
      | .ellipsis pre a b => do
        let (d, body) ← readPattern pos 0 c pre a b want (elaborateAt rows lib table fuel)
        let univ ← c.generatorUniv d
        readBigOp rows .sum c ellipsisIndex d univ fun _ => pure body
      | .bounded op n lo hi body => do
        let d ← writtenRange pos c lo hi
        let univ ← c.generatorUniv d
        readBigOp rows op c n d univ fun inner => elaborateAt rows lib table fuel inner (pos.child 1 2) body (want.map (·.weaken {name := n}))
      | .global h _ => (·.term) <$> applyName rows c h.val [] want
      | .numeral n => readNumeral rows c n (← want.elim (c.constant `Nat) pure)
      | .select .. | .app .. | .call .. => do
        let (base, headPath, args) := spine tree pos.written false []
        let headPos : Cursor := {site := pos.site.child 0, written := headPath}
        match base with
        | .global h _ =>
          let mut values := #[]
          for (arg,i) in args.zipIdx do
            let expected := fixedArgumentDomain (← currentContext c) h.val values.toList
            values := values.push (← elaborateAt rows lib table fuel c {site := pos.site.child (i+1), written := arg.path} arg.formula expected)
          let c ← currentContext c
          let spans := args.map fun a => {pos with written := a.path}.span?
          let call ← applyName rows c h.val values.toList want spans
          let paths := headPath :: args.map (·.partialResult)
          let prefixes := call.prefixes.push call.term
          unless prefixes.size == paths.length do throw "host calling convention omitted a written argument"
          for (path, value) in paths.zip prefixes.toList do
            if let some p := path then discard <| Range.recordWritten p.path c value
          Range.recordOperation pos.site c call.term
        | _ =>
          let mut f ← elaborateAt rows lib table fuel c headPos base none
          let mut key := base.keyIn _
          let mut functionSpan := headPos.span?
          let single := (base matches .var _) && args.length == 1
          for (arg,i) in args.zipIdx do
            let step := if single then pos else pos.child (i+1)
            let type ← (← currentContext c).typeOf f
            let expected := match unwrapType type with
              | .forallE _ d _ _ => if d.isAppOfArity rangeIndexName 2 then none else some d
              | _ => none
            key := .app key (arg.formula.keyIn _)
            let argPos : Cursor := {site := step.site.child 0, written := arg.path}
            let x ← elaborateAt rows lib table fuel c argPos arg.formula expected
            f := (← applyLocal rows step c f x functionSpan argPos.span?).atSource (some key)
            functionSpan := {pos with written := arg.partialResult}.span? <|> functionSpan
            if let some path := arg.partialResult then discard <| Range.recordWritten path.path (← currentContext c) f
          pure f
      | .ascribe x (.typeStar occurrence) => do
        let value ← read 0 x none
        let c ← currentContext c
        let annotationType ← c.typeOf (← c.typeOf value)
        cast rows (c.atOperand (pos.child 0).span? (pos.child 1).span?) value (← read 1 (.typeStar occurrence) (some annotationType))
      | .ascribe x t => do
        let ty ← ((pos.child 1).context c).asType (← read 1 t none)
        elaborateAt rows lib table fuel c {pos.child 0 with expectedSpan := (pos.child 1).span?} x (some ty)
      | .generator i ref _ k shape sources name body => do
        let row := table.rows.get i
        let (domain, arguments) ← generatorSource pos c read k sources
        let binder : Binder := {name}
        let reading ← row.meaning.apply (currentContext c) ref want (fun j expected => do
          let ordinal := j.cast (congrArg Pattern.arity shape)
          if h : ordinal.val < k.count then
            let a := arguments ⟨ordinal.val, h⟩
            if let some ty := expected then return ← cast rows ((pos.child ordinal.val).context (← currentContext c)) a ty
            return a
          let codomain ← expected.mapM fun ty => do
            let .forallE b dom cod _ := unwrapType ty | throw "generator body parameter must be a function"
            unless dom.sameType domain do throw "generator index differs from the template's domain"
            return Term.rename (Γ := b :: _) (Δ := binder :: _) (fun p => ⟨p.val, p.isLt⟩) cod
          return .lam binder domain (← elaborateAt rows lib table fuel (← c.bind name domain) (pos.child k.count) body codomain) .default)
          (fun j => j.val == k.count && needsExpected body) (rows.map FormulaRows.template)
        pos.denoting reading
      | .book i _ ref fields => do
        let r := table.rows.get i
        pos.denoting (← r.meaning.apply (currentContext c) ref want (fun j => readField rows ((pos.child j.val).context c) (r.pattern.category j) (read j.val (fields j))) (fun j => needsExpected (fields j))
          (rows.map FormulaRows.template))
      | .unary op a => readPrefix rows c pos op a want read
      | .binary op a b => readBinary rows c pos op a b want (elaborateAt rows lib table fuel c)
      | .bind k n ns dom source body => do
        if source == .membership && (dom matches .typeStar _) then throw "membership requires a collection"
        if source == .membership && k == .lambda then throw "a membership quantifier must be universal or existential"
        let term ← read 0 dom none
        let c := (pos.child 0).context (← currentContext c)
        match source, body with
        | .typed family, body => bindGroup k (elaborateAt rows lib table fuel) pos c (.typed (family := family) (← c.asType term)) (n :: ns) body
        | .membership, body =>
          let domain ← if dom.isRangeType then pure (.typed (← c.asType term)) else membershipDomain c term
          bindGroup k (elaborateAt rows lib table fuel) pos c domain (n :: ns) body
      | .bindInferred k n ns body => do
        inferBinders k body (fun inner => elaborateAt rows lib table fuel inner (pos.child 0) body)
          (.next n (.ofNames ({name := n} :: _) ns)) c want
      | .bigOver op n kind domain body => do
        let value ← read 0 domain none
        let c := (pos.child 0).context (← currentContext c)
        let (d, set) ← match kind with
          | .typed => do
            let d ← c.asType value
            pure (d, ← c.generatorUniv d)
          | .members => do
            if domain.isRangeType then pure (value, ← c.generatorUniv value)
            else
              let st ← c.typeOf value
              unless st.isAppOfArity `Finset 1 do throw "generator domain must be a finite set"
              pure (← st.lastArg c.operandSpan, value)
        readBigOp rows op c n d set fun inner =>
          elaborateAt rows lib table fuel inner (pos.child 1) body (want.map (·.weaken {name := n}))
      | .big op n body => do
        let d ← inferredDomain c body
        readBigOp rows op c n d (← c.generatorUniv d) fun inner =>
          elaborateAt rows lib table fuel inner (pos.child 1 0) body (want.map (·.weaken {name := n}))
    let value ← match want with
      | none => pure term
      | some t => cast rows (← currentContext c) term t
    pos.record c value

end

/-- Keep each row lookup's verdict and reason through the shared range traversal. -/
def elaborateWithNodes (rows : Option FormulaRows) (c : Context Γ) (tree : ParsedFormula (Library.atScope c.scope) table Γ)
    (expected : Option (Term Γ)) (expectedSpan : Option OperandSpan := none) : FormulaRead (Range.TypedFormula Γ) := do
  liftM (checkFormation .type tree.formula.depth ⟨_,tree.formula⟩)
  let checked : Option (FormulaRows ReadingM) := rows.map fun r => {
    outputLevels := r.outputLevels
    resolve ctx cls us inputs outputs := liftM (r.resolve ctx cls us inputs outputs) }
  let (term, state) ← (elaborateAt checked _ table tree.formula.depth c (.root tree.operands expectedSpan) tree.formula expected).run .oracle
  return ⟨term, state.written⟩

def elaborateWith (rows : Option FormulaRows) (c : Context Γ) (tree : ParsedFormula (Library.atScope c.scope) table Γ)
    (expected : Option (Term Γ)) (expectedSpan : Option OperandSpan := none) : FormulaRead (Term Γ) :=
  (·.term) <$> elaborateWithNodes rows c tree expected expectedSpan

def elaborateFormula (c : Context Γ) (tree : ParsedFormula (Library.atScope c.scope) table Γ)
    (expected : Option (Term Γ)) (expectedSpan : Option OperandSpan := none) : FormulaRead (Term Γ) :=
  elaborateWith none c tree expected expectedSpan

def elaborate (c : Context Γ) (tree : ParsedFormula (Library.atScope c.scope) table Γ)
    (expected : Option (Term Γ)) : SearchWork (Canonical.Check (Term Γ)) :=
  (elaborateFormula c tree expected).run

/-- Read an entire written formula with one mandatory domain declaration per
surviving dependent site. The owner's preceding slots supply the initial offset. -/
def elaborateRegistered (reg : Range.Inventory) (owner : Name) (offset : Nat) (c : Context Γ)
    (tree : ParsedFormula (Library.atScope c.scope) table Γ) (expected : Option (Term Γ)) : FormulaRead (Range.Reading Γ) := do
  ExceptT.mk (pure (checkFormation .type tree.formula.depth ⟨_,tree.formula⟩))
  liftM <| Range.readRegistered reg owner offset (elaborateAt none _ table tree.formula.depth c (.root tree.operands) tree.formula expected)

/-- The written-slot ordinal and the preceding domain count are separate inventories. -/
def elaborateRegisteredSlot (reg : Range.Inventory) (slot : Range.Site) (offset : Nat) (c : Context Γ)
    (tree : ParsedFormula (Library.atScope c.scope) table Γ) (expected : Option (Term Γ)) : FormulaRead (Range.WrittenSlot Γ) := do
  let reading ← elaborateRegistered reg slot.owner offset c tree expected
  reading.writtenSlot slot c

structure FamilyIntroduction (Γ : Binders) (stem : Name) where
  domain : Range.Reading Γ
  context : Context ({name := stem, rangeFamily := true} :: Γ)
  condition? : Option (Range.Reading ({name := stem, rangeFamily := true} :: Γ))

/-- The list contributes one function domain. Both readers use the same endpoints,
element carrier and written operand spans. -/
def ListBinder.familyDomain (b : ListBinder lib Γ) : Read (ParsedFormula lib .empty Γ) := do
  let family := Formula.arrow (.range b.lo.formula b.hi.formula) (← b.carrier.formula.weaken implicationBinder)
  let ranges := OperandTree.node ⟨b.lowerSpan.startByte, b.upperSpan.endByte⟩
    [.node b.lowerSpan [], .node b.upperSpan []]
  let operands := b.carrier.operands.map fun carrier =>
    .node ⟨b.lowerSpan.startByte, carrier.span.endByte⟩ [ranges, carrier]
  return ⟨family, operands⟩

/-- Supply the ordinary Let or Suppose rule with its checked family domain and
the optional proposition in its precisely extended context. -/
def ListBinder.introduce (c : Context Γ) (b : ListBinder (Library.atScope c.scope) Γ)
    (reg : Range.Inventory) (owner : Name) (offset : Nat) : FormulaRead (FamilyIntroduction Γ b.stem) := do
  let d ← elaborateRegistered reg owner offset c (← b.familyDomain) none
  let inner ← (c.withSignatures d.inventory.signatures).bind b.stem d.term true
  let condition ← b.condition?.mapM fun p =>
    Range.readRegistered d.inventory owner (offset + d.occurrences.size)
      (elaborateAt none _ .empty p.formula.depth inner (.root p.operands) p.formula (some (.sort .zero)))
  return ⟨d, inner, condition⟩

end ArtaReader
