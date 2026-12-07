module
public import ArtaReader.Parser
public import ArtaReader.World

public section
namespace ArtaReader
open Lean

private def indexConstant (suffix : String) := rangeIndexName.str suffix

private def closedInteger (c : Context Γ) : Term Γ → Option Int
  | .app (.const `Int.ofNat _) n _ => Int.ofNat <$> c.natValue? n
  | .app (.app f a _) b _ => do
    let x ← closedInteger c a
    let y ← closedInteger c b
    if RingOp.add.isNumericHead f `Int then return x + y
    if RingOp.sub.isNumericHead f `Int then return x - y
    if RingOp.mul.isNumericHead f `Int then return x * y
    none
  | _ => none

/-- A literal contradicting either known bound is invalid even in a displayed pattern
whose generated domain is empty. A general length preserves its signed upper operand. -/
def Range.checkLiteral (c : Context Γ) (domain : Term Γ) (n : Nat) : Read Unit := do
  let #[lo, len] := domain.getAppArgs | throw "invalid range domain"
  let a := c.natValue? lo
  let size := c.natValue? len
  let upper := if len.isAppOfArity (indexConstant "length") 2 then
      (len.getAppArgs[1]?).bind (closedInteger c)
    else do return Int.ofNat (← a) + Int.ofNat (← size) - 1
  if size == some 0 || a.any (n < ·) || upper.any (Int.ofNat n > ·) then
    throw s!"coordinate {n} is outside the list"

/-- A displacement can move across an addition when its written and signed readings
give the same natural number. This includes closed expressions such as 2 - 1. -/
private def Endpoint.displacement? (e : Endpoint Γ) : Option Nat := do
  let z ← e.closed
  let n ← e.closedOver id
  guard (z == Int.ofNat n)
  return n

/-- A key for specialization can only be taken from a node in the displayed formula. -/
structure OffsetKey (Γ : Binders) where
  private mk ::
  written : Written (Var Γ)
  deriving BEq

def Endpoint.offsetKey (node : Formula lib table Δ) (outer : Binders) : OffsetKey outer :=
  ⟨node.keyIn outer⟩

/-- When the Nat reading of a base agrees with its signed reading, or with its
truncation at zero. Two potentially negative factors cannot be truncated separately. -/
private inductive NatAgreement where
  | nonnegative | truncated | unknown
  deriving BEq

private def Endpoint.natAgreement : Endpoint Γ → NatAgreement
  | .coordinate _ | .numeral _ => .nonnegative
  | .add a b =>
    if a.natAgreement == .nonnegative && b.natAgreement == .nonnegative then .nonnegative else .unknown
  | .sub a b =>
    if a.natAgreement != .unknown && b.natAgreement == .nonnegative then .truncated else .unknown
  | .mul a b =>
    match a.natAgreement, b.natAgreement with
    | .nonnegative, .nonnegative => .nonnegative
    | .nonnegative, .truncated | .truncated, .nonnegative => .truncated
    | _, _ => .unknown

/-- For translations of a base, the signed endpoint is base + shift.
Its written Nat value is max(floor, base + shift), accounting for truncated subtraction. -/
private structure Translation (Γ : Binders) where
  base : Option (Endpoint Γ)
  shift : Int
  floor : Nat

private def Translation.add (t : Translation Γ) (n : Nat) : Translation Γ :=
  {t with shift := t.shift + n, floor := t.floor + n}

private def Endpoint.translationBase (e : Endpoint Γ) : Option (Translation Γ) := do
  guard (e.natAgreement != .unknown)
  if let some n := e.closed then return ⟨none, n, n.toNat⟩
  return ⟨some e, 0, 0⟩

private def Endpoint.translation (e : Endpoint Γ) : Option (Translation Γ) := do
  match e with
  | .numeral n => return ⟨none, n, n⟩
  | .add a b =>
    if let some n := b.displacement? then return (← a.translation).add n
    if let some n := a.displacement? then return (← b.translation).add n
    e.translationBase
  | .sub a b =>
    let some n := b.displacement? | e.translationBase
    let t ← a.translation
    return {t with shift := t.shift - n, floor := t.floor - n}
  | _ => e.translationBase

/-- Formation establishes a nonnegative origin, so the point at offset j is at
least j. Its shift gives another lower bound only if its base is nonnegative. -/
def Endpoint.denotesOffset (written lower : Endpoint Γ) (j : Nat) : Bool := Id.run do
  if let some z := lower.closed then
    if let some n := written.closedOver id then return z.toNat + j == n
  let some a := lower.translation | return false
  let some b := written.translation | return false
  let minimum := if b.base.any (fun base => base.natAgreement == .nonnegative) then max j b.shift.toNat else j
  return a.base == b.base && a.shift + j == b.shift && b.floor ≤ minimum

/-- Subtract the number of earlier displayed entries in the signed endpoint
grammar. A closed result is a literal origin for the usual range shortcuts. -/
def Endpoint.before (a : Endpoint Γ) (earlier : Nat) : Read (Endpoint Γ) := do
  let some n := a.closed | return .sub a (.numeral earlier)
  let lo := n - earlier
  if lo < 0 then throw s!"negative range origin {lo}"
  return .numeral lo.toNat

private def Range.coordinateAt (c : Context Γ) (x : Term Γ) : Read (Bool → Read (Term Γ)) := do
  let t ← c.typeOf x
  if t.isConstOf `Nat then
    return fun signed => if signed then c.call `Int.ofNat [] #[x] else pure x
  if t.isAppOfArity rangeIndexName 2 then
    return fun signed => do
      let value ← c.call (indexConstant (if signed then "integer" else "val")) [] (t.getAppArgs.push x)
      return value.atSource (x.written?.map fun source => .app (.atom (if signed then `integerCoordinate else `naturalCoordinate)) source)
  throw "an endpoint must be a natural or a range coordinate"

def Range.coordinate (c : Context Γ) (x : Term Γ) (signed : Bool) : Read (Term Γ) := do
  (← coordinateAt c x) signed

/-- A natural tree without subtraction also supplies its own nonnegativity. -/
private def Endpoint.natural (c : Context Γ) : Endpoint Γ → Read (Option (Term Γ))
  | .coordinate i => some <$> Range.coordinate c (.var i.val) false
  | .numeral n => some <$> c.natNumeral n
  | .sub .. => pure none
  | .add x y => do combine .add (← x.natural c) (← y.natural c)
  | .mul x y => do combine .mul (← x.natural c) (← y.natural c)
where
  combine (op : RingOp) (x y : Option (Term Γ)) : Read (Option (Term Γ)) := do
    match x, y with
    | some a, some b => some <$> c.ringOp op (← c.constant `Nat) a b
    | _, _ => pure none

/-- Failure to form the range layer's own host expression gives no verdict. -/
private def rangeDependency (r : Read α) : Canonical.Check α :=
  r.mapError fun e => .noVerdict s!"range formation requires its Almanac interface: {e}"

private def Endpoint.signed (c : Context Γ) : Endpoint Γ → Canonical.Check (Term Γ)
  | .coordinate i => do
    let build ← Range.coordinateAt c (.var i.val)
    rangeDependency (build true)
  | .numeral n => rangeDependency (c.intLiteral n)
  | .add x y => do combine .add (← x.signed c) (← y.signed c)
  | .sub x y => do combine .sub (← x.signed c) (← y.signed c)
  | .mul x y => do combine .mul (← x.signed c) (← y.signed c)
where
  combine op a b := rangeDependency (do c.ringOp op (← c.constant `Int) a b)

/-- An open signed origin has a formation obligation even when the family is empty. -/
structure Range.Formation (Γ : Binders) where
  private mk ::
  domain : Term Γ
  originObligation? : Option (Term Γ × Term Γ)

def Range.originGoal (c : Context Γ) (a : Term Γ) : Read (Term Γ) := do
  let z ← c.call `Int.ofNat [] #[← c.natNumeral 0]
  c.call `LE.le [.zero] #[← c.constant `Int, ← c.constant `Int.instLEInt, z, a]

/-- Closed and shortcut ranges need only natural terms. Only the general
case constructs the signed host expressions used by the Almanac length. -/
def Range.formationWith (c : Context Γ) (lowerBound upperBound : Endpoint.Reading Γ) :
    Canonical.Check (Formation Γ) := do
  let lower := lowerBound.tree
  let upper := upperBound.tree
  let index : Term Γ → Term Γ → Read (Formation Γ) := fun lo len => do
    return ⟨← c.call rangeIndexName [] #[lo, len], none⟩
  let lit := c.natNumeral
  if let some a := lowerBound.closed then
    if a < 0 then throw (.refused s!"negative range origin {a}")
    if let some b := upperBound.closed then return ⟨← (ClosedBounds.mk a.toNat b).domain c, none⟩
  let origin ← lower.natural c
  let top ← upper.natural c
  match lower, upper with
  | .numeral 1, _ => if let some e := top then return ← index (← lit 1) e
  | _, _ => pure ()
  match lower, upper with
  | .numeral 0, .sub e (.numeral 1) =>
    if let some n ← e.natural c then return ← index (← lit 0) n
  | _, .sub (.add a e) (.numeral 1) =>
    if a == lower then
      if let some lo := origin then
        if let some n ← e.natural c then return ← index lo n
  | _, _ => pure ()
  if let some lo := origin then
    if lower == .numeral 0 then
      if let some n := top then return ← index lo (← c.ringOp .add (← c.constant `Nat) n (← lit 1))
    if lower == upper then return ← index lo (← lit 1)
  let a ← lower.signed c
  let b ← upper.signed c
  rangeDependency do
    let (lo, obligation?) ← match origin, lowerBound.closed with
      | some t, _ => pure (t, none)
      | _, some z => pure (← lit z.toNat, none)
      | none, none => pure (← c.call (indexConstant "origin") [] #[a], some (a, ← originGoal c a))
    let domain ← c.call rangeIndexName [] #[lo, ← c.call (indexConstant "length") [] #[a, b]]
    return ⟨domain, obligation?⟩

def Range.formation (c : Context Γ) (lower upper : Endpoint Γ) : Canonical.Check (Formation Γ) :=
  formationWith c lower.reading upper.reading

/-- The formula-only oracle has no declaration inventory to carry an open goal. -/
def Range.Formation.localDomain (formed : Formation Γ) (c : Context Γ) : Read (Term Γ) := do
  if let some (origin, goal) := formed.originObligation? then
    unless (← c.localProof? goal).isSome do
      throw s!"range origin requires a proof of nonnegativity: {c.operand origin}"
  return formed.domain

def Range.read (c : Context Γ) (lower upper : Endpoint Γ) : Canonical.Check (Term Γ) := do
  (← formation c lower upper).localDomain c

def Context.rangeFintype (c : Context Γ) (d : Term Γ) : Read (Term Γ) := do
  if d.isAppOfArity rangeIndexName 2 then
    c.call (indexConstant "instFintype") [] d.getAppArgs
  else if d.isAppOfArity `Fin 1 then
    c.call `Fin.fintype [] #[← d.lastArg c.operandSpan]
  else if let some inst ← c.localInstance `Fintype #[d] then return inst
  else throw "no fixed Fintype for this generator"

/-- An unrestricted finite generator iterates over the entire written index type. -/
def Context.generatorUniv (c : Context Γ) (d : Term Γ) : Read (Term Γ) := do
  c.call `Finset.univ [← c.universe d] #[d,← c.rangeFintype d]

/-- The original scoped operands determine both the goal and its unique coordinate value. -/
structure Range.Bounds (Γ : Binders) where
  private mk ::
  lo : Term Γ
  len : Term Γ
  value : Term Γ

private def natLE (c : Context Γ) (a b : Term Γ) : Read (Term Γ) := do
  c.call `LE.le [.zero] #[← c.constant `Nat, ← c.constant `instLENat, a, b]

def Range.Bounds.goal (bounds : Bounds Γ) (c : Context Γ) : Read (Term Γ) := do
  let nat ← c.constant `Nat
  let stop ← c.ringOp .add nat bounds.lo bounds.len
  c.call `And [] #[← natLE c bounds.lo bounds.value,
    ← c.call `LT.lt [.zero] #[nat, ← c.constant `instLTNat, bounds.value, stop]]

/-- A local premise is selected by its exact scoped type, before a prover is consulted. -/
inductive Range.BoundRule (Γ : Binders) where
  | closed | first (rest : Term Γ) | zeroLast
  | exactPremise (proof : Term Γ) | oneFirst (proof : Term Γ) | oneLast (proof : Term Γ)
  | atOffset (offset : Nat) (proof : Term Γ)
  | connectedPrefix

structure Range.Obligation (Γ : Binders) where
  private mk ::
  bounds : Bounds Γ
  rule : BoundRule Γ
  argument : Term Γ

private def Range.BoundRule.rename (f : Name → Name) : BoundRule Γ → BoundRule Γ
  | .closed => .closed
  | .first m => .first (m.mapConstants f)
  | .zeroLast => .zeroLast
  | .exactPremise h => .exactPremise (h.mapConstants f)
  | .oneFirst h => .oneFirst (h.mapConstants f)
  | .oneLast h => .oneLast (h.mapConstants f)
  | .atOffset j h => .atOffset j (h.mapConstants f)
  | .connectedPrefix => .connectedPrefix

def Range.Obligation.mapConstants (o : Obligation Γ) (f : Name → Name) : Obligation Γ :=
  {rule := o.rule.rename f, argument := o.argument.mapConstants f,
   bounds := ⟨o.bounds.lo.mapConstants f, o.bounds.len.mapConstants f, o.bounds.value.mapConstants f⟩}

inductive Range.Selection (Γ : Binders) where
  | carried (value : Term Γ)
  | dependent (site : Obligation Γ)

/-- Make the same decision for subscript and ordinary application. An unsolved symbolic
bound is returned to the rule checker, while a contradictory literal is a reading error. -/
def Range.selection (c : Context Γ) (domain arg : Term Γ) : Read (Selection Γ) := do
  unless domain.isAppOfArity rangeIndexName 2 do throw "expected an Index domain"
  let #[lo, len] := domain.getAppArgs | throw "invalid range domain"
  unless (← c.typeOf lo).isConstOf `Nat && (← c.typeOf len).isConstOf `Nat do
    throw "range origin and length must be natural numbers"
  let argType ← c.typeOf arg
  if c.sameRange argType domain then return .carried arg
  let x ← Range.coordinate c arg false
  let bounds : Bounds Γ := ⟨lo, len, x⟩
  let needs := fun rule => Selection.dependent (Obligation.mk bounds rule arg)
  if let some n := c.natValue? x then checkLiteral c domain n
  -- A structural rule recognizes the operands themselves. Conversion in a child
  -- term is tracked separately by the recorded equations in the enclosing prefix.
  let base := lo.natValue?
  let size := len.natValue?
  let pos := x.natValue?
  if pos.isSome && base.isSome && size.isSome then return needs .closed
  if size == some 1 && lo.sameOperand x then return needs (.first (← c.natNumeral 0))
  if let .app (.app f m _) n _ := len then
    if (RingOp.add.isNumericHead f `Nat || f.isConstOf `Nat.add) && n.natValue? == some 1 then
      if lo.sameOperand x then return needs (.first m)
      if base == some 0 && m.sameOperand x then return needs .zeroLast
  -- A displayed value has a genuine kernel binder for this ordinal. Its own
  -- range membership needs that guard alone, even when other bounds are in scope.
  for i in List.finRange Γ.length do
    if let some (d,j) := (c.lookup i).leadingOffset? then
      if d.sameOperand domain then
        let ordinal ← c.natNumeral j
        let guardType ← c.call `LT.lt [.zero] #[← c.constant `Nat, ← c.constant `instLTNat, ordinal, len]
        let coordinate ← c.ringOp .add (← c.constant `Nat) lo ordinal
        if (c.lookup i).type.sameOperand guardType &&
            ((j == 0 && x.sameOperand lo) || x.sameOperand coordinate || (base.map (· + j)).any (some · == pos)) then
          return needs (.atOffset j (.var i))
  if let some h ← c.localProof? (← bounds.goal c) then return needs (.exactPremise h)
  if base == some 1 && (pos == some 1 || x.sameOperand len) then
    if let some h ← c.localProof? (← natLE c (← c.natNumeral 1) len) then
      return needs (if pos == some 1 then .oneFirst h else .oneLast h)
  return needs .connectedPrefix

/-- Optional local evidence for the standalone reader. Registration takes only the shape. -/
def Range.Obligation.localWitness? (o : Obligation Γ) (c : Context Γ) : Read (Option (Term Γ)) := do
  let ⟨lo,len,x⟩ := o.bounds
  let use := fun n args => some <$> c.call (indexConstant n) [] args
  match o.rule with
  | .closed =>
    let h ← c.call `Eq.refl [.succ .zero] #[← c.constant `Bool, ← c.constant `Bool.true]
    use "bounds_of_true" #[lo,len,x,h]
  | .first m => use "first_bounds" #[lo,m]
  | .zeroLast => use "zero_last_bounds" #[x]
  | .exactPremise h => return some h
  | .oneFirst h => use "one_first_bounds" #[len,h]
  | .oneLast h => use "one_last_bounds" #[len,h]
  | .atOffset j h =>
    let i ← c.call (indexConstant "atOffset") [] #[lo,len,← c.natNumeral j,h]
    let p ← c.call (indexConstant "isGe") [] #[lo,len,i]
    let q ← c.call (indexConstant "isLt") [] #[lo,len,i]
    let #[left,right] := (← o.bounds.goal c).getAppArgs | throw "expected two coordinate bounds"
    return some (← c.call `And.intro [] #[left,right,p,q])
  | .connectedPrefix =>
    let argType ← c.typeOf o.argument
    if argType.isAppOfArity rangeIndexName 2 then
      let #[a,n] := argType.getAppArgs | throw "invalid coordinate range"
      if a.sameOperand lo then
        if let some h ← c.localProof? (← natLE c n len) then
          return ← use "subrange_bounds" #[lo,n,len,o.argument,h]
    return none

def Range.index (c : Context Γ) (domain arg : Term Γ) : Read (Term Γ) := do
  match ← selection c domain arg with
  | .carried value => return value
  | .dependent o =>
    let some h ← o.localWitness? c | throw s!"range selection requires its domain proof: {c.operand arg}"
    c.call (indexConstant "ofBounds") [] #[o.bounds.lo, o.bounds.len, o.bounds.value, h]

end ArtaReader
