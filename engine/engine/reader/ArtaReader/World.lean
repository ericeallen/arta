module
public import ArtaReader.Term

public section

namespace ArtaReader
open Lean

def scalarChoice := `Corpus.Axler.RealOrComplex
def scalarCarrier := `Corpus.Axler.RealOrComplex.carrier
def innerClass := `Corpus.Axler.InnerProductSpace
def vectorClass := `Corpus.Axler.VectorSpace

def Context.available (c : Context Γ) (n : Name) : Bool :=
  c.sigs.contains n && (chapterRoot n).all c.scope.chapterNames.contains

def Context.call (c : Context Γ) (n : Name) (us : List Level) (args : Array (Term Γ)) : Read (Term Γ) := do
  unless c.available n do throw s!"name unavailable at this position: {n}"
  return (← c.constant n us).apps args

def Context.carrier (c : Context Γ) (f : Term Γ) := c.call scalarCarrier [] #[f]

def Context.asType (c : Context Γ) (e : Term Γ) : Read (Term Γ) := do
  let t := unwrapType (← c.typeOf e)
  if t.isSort then return e
  if t.isConstOf scalarChoice then return ← c.carrier e
  throw s!"expected a type, found {c.operand e}"

/-- Apply a fixed superclass projection to the very parameters of its input
class. In particular this preserves the AddZero structures in an additive map. -/
def Context.project (c : Context Γ) (n : Name) (inst : Term Γ) : Read (Term Γ) := do
  let t ← c.typeOf inst
  let .const _ us := t.getAppFn | throw s!"expected a class for {n}"
  c.call n us (t.getAppArgs.push inst)

def Context.path (c : Context Γ) (start : Term Γ) (steps : List Name) : Read (Term Γ) :=
  steps.foldlM (fun e n => c.project n e) start

/-- Use only E-A's active instance vector. The telescope alone is insufficient. -/
def Context.localInstance (c : Context Γ) (cls : Name) (inputs : Array (Term Γ)) :
    Read (Option (Term Γ)) := do
  let mut matching := #[]
  for i in List.finRange Γ.length do
    let d := c.lookup i
    unless d.activeClass == some cls do continue
    let x := Term.var i
    let t := d.type
    let prefixArgs := t.getAppArgs.extract 0 inputs.size
    if t.isAppOf cls && prefixArgs.size == inputs.size &&
        (prefixArgs.zip inputs).all (fun (a,b) => sameInterface a.toWireExpr b.toWireExpr) then
      matching := matching.push x
  match matching with
  | #[] => return none
  | #[x] => return some x
  | _ => throw s!"ambiguous local instances of {cls} at {PathLocator.inputs inputs.toList c.operandSpan}"

def Context.innerSpace (c : Context Γ) (t : Term Γ) : Read (Term Γ) := do
  let some x ← c.localInstance innerClass #[t] | throw s!"no active inner product space on {c.operand t}"
  return x

def Context.vectorSpace (c : Context Γ) (t : Term Γ) : Read (Term Γ) := do
  if let some x ← c.localInstance vectorClass #[t] then return x
  if let some x ← c.localInstance innerClass #[t] then return ← c.project `Corpus.Axler.InnerProductSpace.toVectorSpace x
  if t.isAppOfArity scalarCarrier 1 then return ← c.call `Corpus.Axler.scalarVectorSpace [] #[(← t.lastArg c.operandSpan)]
  if let .forallE b index body _ := t then
    if let some cod := body.dropNewest then
      if cod.isAppOfArity scalarCarrier 1 then
        let f ← cod.lastArg c.operandSpan
        let d ← c.call `Corpus.Axler.scalarVectorSpace [] #[f]
        return ← c.call `Corpus.Axler.functionVectorSpace [← c.universe index, ← c.universe cod]
          #[f, index, .lam b index body .default, .lam b index (d.weaken b) .default]
  throw s!"no active vector space on {c.operand t}"

def Context.scalars (c : Context Γ) (v : Term Γ) : Read (Term Γ) := do
  let args := (← c.typeOf v).getAppArgs
  let #[t,f] := args | throw "expected a vector space"
  if let some x ← c.localInstance `Arta.Standing.Scalars #[t, ← c.carrier f] then return x
  if let some x ← c.localInstance innerClass #[t,f] then return ← c.project `Corpus.Axler.InnerProductSpace.scalars x
  c.project `Corpus.Axler.VectorSpace.scalars v

def Context.rc (c : Context Γ) (t : Term Γ) : Read (Term Γ) := do
  if let some x ← c.localInstance `RCLike #[t] then return x
  if t.isConstOf `Complex then return ← c.constant `Complex.instRCLike
  unless t.isAppOfArity scalarCarrier 1 do throw s!"no scalar-field instance on {c.operand t}"
  c.call `Corpus.Axler.RealOrComplex.rclike [] #[(← t.lastArg c.operandSpan)]

/-- Compare the nominal domain and both parameters. Literal arithmetic here
is conversion on the fixed natural constructors. -/
def Context.sameRange (c : Context Γ) (a b : Term Γ) : Bool := Id.run do
  unless a.isAppOfArity rangeIndexName 2 && b.isAppOfArity rangeIndexName 2 do return false
  return (a.getAppArgs.zip b.getAppArgs).all fun (x,y) =>
    x.sameOperand y || (c.natValue? x).any (fun n => c.natValue? y == some n)

/-- One spelling for two ranges that `sameRange` identifies, whichever is written first: the
common spelling of each parameter, its numeral if both spell the same number, or the least
kernel expression for two generated readings of the same written operand. -/
def Context.rangeRepresentative (c : Context Γ) (a b : Term Γ) : Term Γ :=
  if a == b then a else
    a.getAppFn.apps <| (a.getAppArgs.zip b.getAppArgs).map fun (x, y) =>
      if x == y then x else
        match c.natValue? x, c.natValue? y with
        | some m, some n => if m == n then .lit (.natVal n) else minExpr x y
        | _, _ => minExpr x y
where
  minExpr (x y : Term Γ) := if x.toWireExpr.lt y.toWireExpr then x else y

def Term.scalarRepresentative (t : Term Γ) : Term Γ :=
  match t with
  | .app (.const `Corpus.Axler.RealOrComplex.carrier _) (.const `Corpus.Axler.RealOrComplex.real _) _ => .const `Real []
  | .app (.const `Corpus.Axler.RealOrComplex.carrier _) (.const `Corpus.Axler.RealOrComplex.complex _) _ => .const `Complex []
  | _ => t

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

def Context.localProof? (c : Context Γ) (p : Term Γ) : Read (Option (Term Γ)) := do
  unless ← c.isProposition p do throw "an exact domain premise must be a proposition"
  let i := (List.finRange Γ.length).reverse.find? fun i =>
    (Γ.get i).visible && (c.lookup i).type.sameOperand p
  return i.map Term.var

def Context.castWith [Monad m] [MonadLiftT Read m]
    (c : Context Γ) (field : Term Γ → m (Term Γ)) (x t : Term Γ) : m (Term Γ) := do
  let fromType := unwrapType (← c.typeOf x)
  let toType := unwrapType t
  if fromType.scalarRepresentative.sameType toType.scalarRepresentative || c.sameRange fromType toType then return x
  if let .forallE _ d b bi := fromType then
    if let .forallE _ d' b' bi' := toType then
      if c.sameRange d d' && bi == bi' && b.sameSyntax b' then return x
  if fromType.isAppOfArity rangeIndexName 2 then
    let args := fromType.getAppArgs.push x
    let rows := [(`Nat, "val"), (`Int, "integer"), (`Real, "real"), (`Complex, "complex")]
    if let some (_, row) := rows.find? (fun (target, _) => toType.isConstOf target) then
      return ← c.call (rangeIndexName.str row) [] args
    if toType.isAppOfArity scalarCarrier 1 then
      return ← c.call `Corpus.Axler.Identifications.indexScalarInclusion [] (#[← toType.lastArg c.operandSpan] ++ args)
    if toType.isDegree && c.scope.chapterNames.contains `Corpus.Axler.Identifications.naturalDegree then
      return ← c.call `Corpus.Axler.Identifications.indexDegreeInclusion [] args
  if fromType.isConstOf `Real && toType.isConstOf `Complex then
    return ← c.call `Complex.ofReal [] #[x]
  if fromType.isConstOf `Real && toType.isAppOfArity scalarCarrier 1 then
    return ← c.call `RCLike.ofReal [.zero] #[toType, ← field toType, x]
  if let .sort expected := toType then
    let x' ← c.asType x
    let actual ← c.sortOf x'
    if actual == expected then return x'
  liftM (m := Read) (throw s!"no direct coercion from {c.operand fromType} to {PathLocator.ofOperand c.sigs toType c.expectedSpan}")

def Context.cast (c : Context Γ) (x t : Term Γ) : Read (Term Γ) :=
  c.castWith c.rc x t

/-- The direct conversions between carriers that `castWith` performs. Two spellings of one closed
scalar are one carrier. -/
def Term.convertsTo (a b : Term Γ) : Bool :=
  a.scalarRepresentative == b.scalarRepresentative ||
    (a.isAppOfArity rangeIndexName 2 &&
      ([`Nat,`Int,`Real,`Complex].any b.isConstOf || b.isAppOfArity scalarCarrier 1 || b.isDegree)) ||
    (a.isConstOf `Real && (b.isAppOfArity scalarCarrier 1 || b.isConstOf `Complex))

/-- Add offered types to a set of offered types: each distinct type once, in the order of first
offer. This union is associative, commutative and idempotent as a set, so nothing elected from it
depends on the order or grouping of the operands. -/
def offerCarriers (offered more : Array (Term Γ)) : Array (Term Γ) :=
  more.foldl (fun set t => if set.contains t then set else set.push t) offered

/-- The common carrier of all the offered types at once: the least offered type that every one of
them converts to directly. A later operand can therefore supply the carrier of two earlier ones.
Offers that differ only in the spelling of a closed scalar elect its closed name. `none` says that
no offered type is such a bound. -/
def electCarrier (offered : Array (Term Γ)) : Option (Term Γ) :=
  let bounds := offered.filter fun c => offered.all (·.convertsTo c)
  let least := bounds.filter fun c => bounds.all (c.convertsTo ·)
  least[0]?.map fun first => if least.all (· == first) then first else first.scalarRepresentative

/-- The refusal for offers without a common carrier: the first two, in source order, of which
neither converts to the other. -/
def incompatibleCarriers (offers : Array (Term Γ × Option OperandSpan)) : String := Id.run do
  for later in [0:offers.size] do
    for earlier in [0:later] do
      let (a, left) := offers[earlier]!
      let (b, right) := offers[later]!
      unless a.convertsTo b || b.convertsTo a do
        return s!"no common carrier for {PathLocator.ofOperand {} a left} and {PathLocator.ofOperand {} b right}"
  return "no common carrier"

/-- Follow only the named host projections for the arithmetic on the scalar field. -/
private def scalarPath (c : Context Γ) (t : Term Γ) (tail : List Name) : Read (Term Γ) := do
  c.path (← c.rc t) ([`RCLike.toDenselyNormedField, `DenselyNormedField.toNormedField,
    `NormedField.toField] ++ tail)

private def vectorGroup (c : Context Γ) (t : Term Γ) : Read (Term Γ) := do
  let v ← c.vectorSpace t
  let f := (← (← c.typeOf v).lastArg c.operandSpan)
  c.call `Corpus.Axler.vectorAddCommGroup [← c.universe t] #[f, t, ← c.scalars v, v]

def Context.operation (c : Context Γ) (cls : Name) (t : Term Γ) : Read (Term Γ) := do
  if let some x ← c.localInstance cls #[t] then return x
  if t.isAppOfArity rangeIndexName 2 && (cls == `LE || cls == `LT) then
    let projection := rangeIndexName.str (if cls == `LE then "coordinateLE" else "coordinateLT")
    return ← c.call projection [] t.getAppArgs
  if t.isConstOf `Nat then
    let table := [(`Add, `instAddNat), (`Sub, `instSubNat), (`Mul, `instMulNat),
      (`LE, `instLENat), (`LT, `instLTNat), (`AddCommMonoid, `Nat.instAddCommMonoid),
      (`CommMonoid, `Nat.instCommMonoid)]
    if let some (_, n) := table.find? (·.1 == cls) then return ← c.constant n
    if cls == `Monoid then return ← c.project `CommMonoid.toMonoid (← c.constant `Nat.instCommMonoid)
  if t.isConstOf `Int then
    let table := [(`Add,`Int.instAdd), (`Sub,`Int.instSub), (`Mul,`Int.instMul), (`Div,`Int.instDiv),
      (`Neg,`Int.instNegInt), (`LE,`Int.instLEInt), (`LT,`Int.instLTInt), (`NatCast,`instNatCastInt),
      (`AddCommMonoid,`Int.instAddCommMonoid), (`Monoid,`Int.instMonoid), (`CommMonoid,`Int.instCommMonoid)]
    if let some (_, n) := table.find? (·.1 == cls) then return ← c.constant n
    if cls == `Zero then return ← c.path (← c.constant `Int.instSemiring) [`instMulZeroClassOfSemiring,`MulZeroClass.toZero]
    if cls == `One then return ← c.path (← c.constant `Int.instRing) [`Ring.toAddGroupWithOne,`AddGroupWithOne.toAddMonoidWithOne,`AddMonoidWithOne.toOne]
  if t.isConstOf `Complex then
    let table := [(`Add,`Complex.instAdd), (`Sub,`Complex.instSub), (`Mul,`Complex.instMul), (`Neg,`Complex.instNeg), (`Inv,`Complex.instInv),
      (`Norm,`Complex.instNorm), (`Zero,`Complex.instZero), (`One,`Complex.instOne), (`NatCast,`Complex.instNatCast),
      (`AddCommMonoid,`Complex.instAddCommMonoid)]
    if let some (_, n) := table.find? (·.1 == cls) then return ← c.constant n
    if cls == `Div then return ← c.project `DivInvMonoid.toDiv (← c.constant `Complex.instDivInvMonoid)
    if cls == `Monoid then return ← c.project `Semiring.toMonoid (← c.constant `Complex.instSemiring)
    if cls == `CommMonoid then return ← c.project `CommRing.toCommMonoid (← c.constant `Complex.commRing)
  if t.isConstOf `Real then
    let table := [(`Add, `Real.instAdd), (`Mul, `Real.instMul), (`One, `Real.instOne),
      (`Sub, `Real.instSub), (`Zero, `Real.instZero),
      (`LT, `Real.instLT), (`LE, `Real.instLE), (`AddCommMonoid, `Real.instAddCommMonoid),
      (`Monoid, `Real.instMonoid), (`CommMonoid, `Real.instCommMonoid), (`Neg, `Real.instNeg), (`Inv, `Real.instInv), (`NatCast, `Real.instNatCast),
      (`Norm, `Real.norm)]
    if let some (_, n) := table.find? (·.1 == cls) then return ← c.constant n
    if cls == `Div then return ← c.project `DivInvMonoid.toDiv (← c.constant `Real.instDivInvMonoid)
  if cls == `Add || cls == `Zero then
    return ← c.project (if cls == `Add then `Corpus.Axler.VectorSpace.toAdd else `Corpus.Axler.VectorSpace.toZero)
      (← c.vectorSpace t)
  if cls == `Norm then
    if t.isAppOfArity scalarCarrier 1 then
      return ← c.path (← c.rc t) [`RCLike.toDenselyNormedField,`DenselyNormedField.toNormedField,`NormedField.toNorm]
    let i ← c.innerSpace t
    return ← c.call `Corpus.Axler.innerSpaceNorm [← c.universe t]
      #[(← (← c.typeOf i).lastArg c.operandSpan), t, ← c.scalars (← c.vectorSpace t), i]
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

/-- Bounds and ordinary arithmetic emit the same admitted class operation. -/
def Context.ringOp (c : Context Γ) (op : RingOp) (t a b : Term Γ) : Read (Term Γ) := do
  let (cls, inst, fn) := op.names
  let u ← c.universe t
  let dictionary ← match op.numericInstance? t with
    | some fixed => c.constant fixed
    | none => c.operation cls t
  c.call fn [u,u,u] #[t,t,t,← c.project inst dictionary,a,b]

def Context.natNumeral (c : Context Γ) (n : Nat) : Read (Term Γ) := do
  let lit := Term.lit (.natVal n)
  c.call `OfNat.ofNat [.zero] #[← c.constant `Nat, lit, ← c.call `instOfNatNat [] #[lit]]

def Context.numeral (c : Context Γ) (n : Nat) (t : Term Γ) : Read (Term Γ) := do
  if t.isConstOf `Nat then return ← c.natNumeral n
  let u ← c.universe t
  let lit := Term.lit (.natVal n)
  let inst ← match n with
    | 0 => c.project `Zero.toOfNat0 (← c.operation `Zero t)
    | 1 => c.project `One.toOfNat1 (← c.operation `One t)
    | k+2 => do
      let positive ← c.call `Nat.instNeZeroSucc [] #[← c.natNumeral k]
      let two ← c.call `Nat.instAtLeastTwoHAddOfNat [] #[← c.natNumeral (k+1), positive]
      c.call `instOfNatAtLeastTwo [u] #[t, lit, ← c.operation `NatCast t, two]
  c.call `OfNat.ofNat [u] #[t, lit, inst]

end ArtaReader
