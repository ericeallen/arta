module
public import ArtaReader.Ranges

/-!
# Ellipsis Pattern Abstraction and Scope Embeddings

Expands informal ellipsis sums (`a₁ + ⋯ + aₙ`, `1 + x + ⋯ + xⁿ`) and segment lists into an
explicit `EllipsisPattern` consisting of a lower endpoint, an upper endpoint, a body parameterized
by the synthetic index `_rangeIndex`, and any displayed leading terms that require guarded equality
obligations.

**Design choices:**
- **Type-preserving scope embeddings (`Embedding`).** Weakening formulas across binders (both for
  `Formula.weaken`/`weakenGroup` and for inserting `_rangeIndex`) carries a proof `same` that every
  mapped binder keeps its exact `Binder` record, preserving `DataRef` and `ListRef` invariants.
- **Anti-unification restricted to coordinate positions (`pattern`).** `pattern` walks the first
  and last terms in lockstep and permits variation only at coordinate positions (subscripts,
  exponents, and natural-indexed function arguments), requiring all varying sites to yield a single
  `(lower, upper)` pair.
- **Abbreviated-ellipsis fallback (`abbreviated`).** When the first and last terms have different
  outer shapes (for example `1 + x + ⋯ + xⁿ`, where `1` hides `x⁰`), `abbreviated` extracts the
  unique maximal varying natural coordinate from the final term and anchors the range at `0`.
-/

public section
namespace ArtaReader
open Lean

/-- Inserting a sum index preserves every previously resolved binder and its role. -/
private structure Embedding (Γ Δ : Binders) where
  atVar : Var Γ → Var Δ
  same : ∀ i, Δ.get (atVar i) = Γ.get i
  hole : Option (DataRef Δ) := none

private def Embedding.skip (b : Binder) : Embedding Γ (b :: Γ) := ⟨Fin.succ, fun _ => rfl, none⟩

private def Embedding.under (e : Embedding Γ Δ) (b : Binder) : Embedding (b :: Γ) (b :: Δ) :=
  ⟨Var.split 0 (fun i => (e.atVar i).succ),
   fun | ⟨0, _⟩ => rfl | ⟨j + 1, h⟩ => e.same ⟨j, Nat.lt_of_succ_lt_succ h⟩,
   e.hole.map fun v => ⟨v.val.succ,v.property⟩⟩

private def Embedding.group (e : Embedding Γ Δ) (family : Bool) (ns : List Ident) :
    Embedding (bindNames Γ family ns) (bindNames Δ family ns) :=
  match ns with
  | [] => e
  | n :: tail => (e.under {name := n, rangeFamily := family}).group family tail

private def Embedding.data (e : Embedding Γ Δ) (x : DataRef Γ) : DataRef Δ :=
  ⟨e.atVar x.val, by rw [e.same]; exact x.property⟩

private def Embedding.listRef (e : Embedding Γ Δ) (v : ListRef Γ) : ListRef Δ :=
  ⟨e.data v.val, by change (Δ.get (e.atVar v.val.val)).rangeFamily = true; rw [e.same]; exact v.property⟩

/-- A preceding-field row refers to the same outer field after inserting an index.
Fail if the insertion separates a row from its declaration telescope. -/
private def Embedding.meaning (e : Embedding Γ Δ) (meaning : Meaning n) (ref : meaning.At Γ) : Read (meaning.At Δ) :=
  match meaning, ref with
  | .operation _, _ => pure ⟨⟩
  | .priorField pos _, ⟨field, _⟩ => do
    let mapped := e.data field
    if h : Δ.length - (mapped.val.val + 1) = pos then return ⟨mapped, h⟩
    throw "ellipsis would change the preceding field selected by a book row"

/-- Only natural arguments, selections and exponents introduce coordinate
positions. Arithmetic inside one such position retains that role. -/
private def InfixOp.coordinatePositions (op : InfixOp) (inside : Bool) : Bool × Bool :=
  match op with
  | .add | .sub | .mul => (inside,inside)
  | .pow => (false,true)
  | .iff | .or | .and | .eq | .ne | .le | .lt | .div | .smul => (false,false)

private structure CoordinateMap (lib : Library) (table : BookTable) (m : Type → Type) where
  argument : {Δ : Binders} → Formula lib table Δ → Bool
  visit : {Γ Δ : Binders} → Embedding Γ Δ → Formula lib table Γ → m (Option (Formula lib table Δ))

mutual
private def Formula.mapCoordinates [Monad m] [MonadExceptOf String m] (policy : CoordinateMap lib table m) (e : Embedding Γ Δ)
    (coordinate : Bool) (t : Formula lib table Γ) : m (Formula lib table Δ) := do
  if coordinate then
    if let some changed ← policy.visit e t then return changed
  match t with
  | .var i => return .var (e.data i)
  | .finVal i => return .finVal (e.data i)
  | .global h spelling => return .global h spelling
  | .numeral n => return .numeral n
  | .typeStar n => return .typeStar n
  | .range a b => return .range (← a.mapCoordinates policy e false) (← b.mapCoordinates policy e false)
  | .select v a => return .select (e.listRef v) (← a.mapCoordinates policy e true)
  | .explicitList xs => return .explicitList (← xs.mapCoordinates policy e coordinate)
  | .segmentList xs => return .segmentList (← xs.mapCoordinates policy e)
  | .conjunctionList a rest => return .conjunctionList (← a.mapCoordinates policy e false) (← rest.mapCoordinates policy e false)
  | .pair a b => return .pair (← a.mapCoordinates policy e coordinate) (← b.mapCoordinates policy e coordinate)
  | .compound s a b => return .compound s (← a.mapCoordinates policy e false) (← b.mapCoordinates policy e false)
  | .ellipsis pre a b =>
    return .ellipsis (← pre.mapCoordinates policy e false) (← a.mapCoordinates policy e false) (← b.mapCoordinates policy e false)
  | .arrow a b => return .arrow (← a.mapCoordinates policy e false) (← b.mapCoordinates policy (e.under implicationBinder) false)
  | .app f a => return .app (← f.mapCoordinates policy e false) (← a.mapCoordinates policy e (policy.argument f))
  | .binary op a b =>
    let (l,r) := op.coordinatePositions coordinate
    return .binary op (← a.mapCoordinates policy e l) (← b.mapCoordinates policy e r)
  | .unary op a => return .unary op (← a.mapCoordinates policy e false)
  | .call f a n args =>
    let head ← f.mapCoordinates policy e false
    let first ← a.mapCoordinates policy e (policy.argument f)
    let more ← Vector.ofFnM fun j => (args j).mapCoordinates policy e false
    return .call head first n more.get
  | .book i ordinary ref fields =>
    let ref ← ofExcept (e.meaning (table.rows.get i).meaning ref)
    let mapped ← Vector.ofFnM fun j => (fields j).mapCoordinates policy e false
    return .book i ordinary ref mapped.get
  | .generator i ref sym kind shape fields n body =>
    let ref ← ofExcept (e.meaning (table.rows.get i).meaning ref)
    let mapped ← Vector.ofFnM fun j => (fields j).mapCoordinates policy e false
    return .generator i ref sym kind shape mapped.get n (← body.mapCoordinates policy (e.under {name := n}) false)
  | .ascribe a t => return .ascribe (← a.mapCoordinates policy e coordinate) (← t.mapCoordinates policy e false)
  | .bind k n ns d source body =>
    return .bind k n ns (← d.mapCoordinates policy e false) source
      (← body.mapCoordinates policy (e.group source.isFamily (n :: ns)) false)
  | .bindInferred k n ns body => return .bindInferred k n ns (← body.mapCoordinates policy (e.group false (n :: ns)) false)
  | .bounded op n a b t =>
    return .bounded op n (← a.mapCoordinates policy e false) (← b.mapCoordinates policy e false)
      (← t.mapCoordinates policy (e.under {name := n}) false)
  | .big op n b => return .big op n (← b.mapCoordinates policy (e.under {name := n}) false)
  | .bigOver op n kind s b => return .bigOver op n kind (← s.mapCoordinates policy e false) (← b.mapCoordinates policy (e.under {name := n}) false)

private def Entries.mapCoordinates [Monad m] [MonadExceptOf String m] (policy : CoordinateMap lib table m) (e : Embedding Γ Δ)
    (coordinate : Bool) : Entries lib table Γ → m (Entries lib table Δ)
  | .nil => pure .nil
  | .cons f fs => return .cons (← f.mapCoordinates policy e coordinate) (← fs.mapCoordinates policy e coordinate)

private def Segments.mapCoordinates [Monad m] [MonadExceptOf String m] (policy : CoordinateMap lib table m) (e : Embedding Γ Δ) :
    Segments lib table Γ → m (Segments lib table Δ)
  | .last pre a b => return .last (← pre.mapCoordinates policy e false) (← a.mapCoordinates policy e false) (← b.mapCoordinates policy e false)
  | .cons pre a b rest =>
    return .cons (← pre.mapCoordinates policy e false) (← a.mapCoordinates policy e false)
      (← b.mapCoordinates policy e false) (← rest.mapCoordinates policy e)
end

private def Formula.rename (e : Embedding Γ Δ) (t : Formula lib table Γ) : Read (Formula lib table Δ) :=
  t.mapCoordinates ⟨fun _ => false, fun _ _ => pure none⟩ e false

def Formula.weaken (e : Formula lib table Γ) (b : Binder) : Read (Formula lib table (b :: Γ)) :=
  e.rename (Embedding.skip b)

/-- Insert a membership premise before the remaining variables in a binder group. -/
def Formula.weakenGroup (ns : List Ident) (e : Formula lib table (bindNames Γ family ns)) (b : Binder) :
    Read (Formula lib table (bindNames (b :: Γ) family ns)) :=
  e.rename ((Embedding.skip b).group family ns)

def ellipsisIndex : Name := `_rangeIndex

private abbrev PatternBody (lib : Library) (table : BookTable) (Γ : Binders) := Formula lib table ({name := ellipsisIndex} :: Γ)
private abbrev Limits (Γ : Binders) := Endpoint Γ × Endpoint Γ

private def prefixVar (Γ : Binders) (i : Var Δ) : Option (DataRef Γ) := do
  let n := i.rev.val
  if h : n < Γ.length then
    let j := Fin.rev ⟨n, h⟩
    if hRole : (Γ.get j).visible && (Γ.get j).role == .data then return ⟨j,hRole⟩
  none

def Endpoint.inPrefix (c : Context Γ) : Endpoint Δ → Option (Endpoint Γ)
  | .numeral n => some (.numeral n)
  | .coordinate i => do
    let j ← prefixVar Γ i.val
    let t := (c.lookup j.val).type
    guard (t.isConstOf `Nat || t.isAppOfArity rangeIndexName 2)
    return .coordinate j
  | .add x y => return .add (← x.inPrefix c) (← y.inPrefix c)
  | .sub x y => return .sub (← x.inPrefix c) (← y.inPrefix c)
  | .mul x y => return .mul (← x.inPrefix c) (← y.inPrefix c)

/-- Compare the resolved operations first. Only an index operand or exponent can vary.
All varying positions must give one ordered pair of endpoints. -/
private inductive PatternError where
  | shape
  | invalid (reason : String)

/-- Inspect function domains without building an endpoint coordinate or demanding
a witness. A curried matrix exposes its second domain through its first codomain. -/
private def patternType? (c : Context Γ) : Formula lib table Δ → Option (Term Γ)
  | .var i => return (c.lookup (← prefixVar Γ i.val).val).type
  | .select f _ => do
    let .forallE _ _ body _ := (c.lookup (← prefixVar Γ f.val.val).val).type | none
    body.dropNewest
  | .app f _ => do
    let .forallE _ _ body _ ← patternType? c f | none
    body.dropNewest
  | .ascribe f _ => patternType? c f
  | _ => none

def Formula.applicationDomain? (c : Context Γ) (f : Formula lib table Δ) : Option (Term Γ) := do
  let .forallE _ domain _ _ ← patternType? c f | none
  return domain

private def coordinateArgument (c : Context Γ) (fn : Formula lib table Δ) : Bool :=
  (fn.applicationDomain? c).any fun t => t.isConstOf `Nat || t.isAppOfArity rangeIndexName 2

private def pattern (c : Context Γ) : Nat → Formula lib table Γ → Formula lib table Γ → Bool →
    Except PatternError (PatternBody lib table Γ × List (Limits Γ))
  | 0, _, _, _ => throw (.invalid "pattern exceeds its source depth")
  | fuel+1, left, right, coordinate => do
    let e := Embedding.skip (Γ := Γ) {name := ellipsisIndex}
    let natural := fun (f : Formula lib table Γ) => f.endpoint.toOption.bind (·.inPrefix c)
    let recurse := fun x y allowed => pattern c fuel x y allowed
    if coordinate then
      if let some a := natural left then
        if let some b := natural right then
          if a == b then return (← (right.rename e).mapError .invalid, [])
          -- Matching arithmetic is fixed structure. Only the first differing
          -- subtree varies, so 2⋅1 and 2⋅n preserve the factor 2.
          let sameOp := match a,b with
            | .add ..,.add .. | .mul ..,.mul .. => true
            | _,_ => false
          if !sameOp then return (.var ⟨0,rfl⟩, [(a,b)])
    match left with
    | .var x =>
      let .var y := right | throw .shape
      if x == y then return (← (right.rename e).mapError .invalid, []) else throw .shape
    | .finVal x =>
      let .finVal y := right | throw .shape
      if x == y then return (← (right.rename e).mapError .invalid, []) else throw .shape
    | .global x _ =>
      let .global y _ := right | throw .shape
      if x.val == y.val then return (← (right.rename e).mapError .invalid, []) else throw .shape
    | .numeral x =>
      let .numeral y := right | throw .shape
      if x == y then return (.numeral y, []) else throw .shape
    | .typeStar x =>
      let .typeStar y := right | throw .shape
      if x == y then return (.typeStar y, []) else throw .shape
    | .select x a =>
      let .select y b := right | throw .shape
      unless x.val.val == y.val.val do throw (.invalid "different families at ellipsis endpoints")
      let (arg, bounds) ← recurse a b true
      return (.select (e.listRef y) arg, bounds)
    | .binary op a b =>
      let .binary op' x y := right | throw .shape
      unless op == op' do throw .shape
      let (leftIndex,rightIndex) := op.coordinatePositions coordinate
      let (l, ls) ← recurse a x leftIndex
      let (r, rs) ← recurse b y rightIndex
      return (.binary op l r, ls ++ rs)
    | .compound _ a b =>
      let .compound _ x y := right | throw .shape
      let (l, ls) ← recurse a x false
      let (r, rs) ← recurse b y false
      return (.compound "" l r, ls ++ rs)
    | .app f a =>
      let .app g b := right | throw .shape
      let (fn, fs) ← recurse f g false
      let allowed := coordinateArgument c g
      if !allowed && (natural a).isSome && (natural b).isSome && natural a != natural b then
        throw (.invalid "varying application argument must be a natural coordinate")
      let (arg, xs) ← recurse a b allowed
      return (.app fn arg, fs ++ xs)
    | .unary op a =>
      let .unary op' b := right | throw .shape
      unless op == op' do throw .shape
      let (x, xs) ← recurse a b false
      return (.unary op x, xs)
    | .book i _ _ xs =>
      let .book j ordinary ref ys := right | throw .shape
      if h : i = j then
        let xs : Fin (table.rows.get j).pattern.arity → Formula lib table Γ := h ▸ xs
        let fields ← Vector.ofFnM (fun k => recurse (xs k) (ys k) false)
        let moved ← (e.meaning (table.rows.get j).meaning ref).mapError .invalid
        return (.book j ordinary moved (fun k => (fields.get k).1), fields.toList.flatMap Prod.snd)
      else throw .shape
    | .call f a n xs =>
      let .call g b m ys := right | throw .shape
      if h : n = m then
        let xs : Fin m → Formula lib table Γ := h ▸ xs
        let (head, hs) ← recurse f g false
        let (first, fs) ← recurse a b (coordinateArgument c g)
        let more ← Vector.ofFnM fun k => recurse (xs k) (ys k) false
        return (.call head first m (fun k => (more.get k).1), hs ++ fs ++ more.toList.flatMap Prod.snd)
      else throw .shape
    | .pair a b =>
      let .pair x y := right | throw .shape
      let (l,ls) ← recurse a x coordinate
      let (r,rs) ← recurse b y coordinate
      return (.pair l r, ls ++ rs)
    | .ascribe a t =>
      let .ascribe b u := right | throw .shape
      let (type,ts) ← recurse t u false
      unless ts.isEmpty do throw (.invalid "ellipsis changed an ascribed type")
      let (x,xs) ← recurse a b coordinate
      return (.ascribe x type,xs)
    | .explicitList as_ =>
      let .explicitList bs := right | throw .shape
      unless as_.toList.length == bs.toList.length do throw .shape
      let pairs ← (as_.toList.zip bs.toList).mapM fun (a,b) => recurse a b coordinate
      return (.explicitList (pairs.foldr (fun (x,_) xs => .cons x xs) .nil), (pairs.map Prod.snd).flatten)
    | .generator .. | .range .. | .arrow .. | .bind .. | .bindInferred .. | .bounded .. | .big .. | .bigOver .. |
      .ellipsis .. | .segmentList .. | .conjunctionList .. => throw .shape

/-- A child keeps its actual telescope, including binders inside an endpoint. -/
abbrev Formula.Child (lib : Library) (table : BookTable) := (Δ : Binders) × Formula lib table Δ

private def Segments.nodes : Segments lib table Γ → List (Formula.Child lib table)
  | .last pre a b => (pre.toList ++ [a,b]).map (fun t => ⟨_,t⟩)
  | .cons pre a b tail => (pre.toList ++ [a,b]).map (fun t => ⟨_,t⟩) ++ tail.nodes

def Formula.children (f : Formula lib table Γ) : List (Formula.Child lib table) :=
  match f with
  | .var _ | .finVal _ | .global .. | .numeral _ | .typeStar _ => []
  | .range a b => [⟨_,a⟩,⟨_,b⟩]
  | .bounded _ _ a b body => [⟨_,a⟩,⟨_,b⟩,⟨_,body⟩]
  | .select _ a | .unary _ a => [⟨_,a⟩]
  | .big _ _ b | .bindInferred _ _ _ b => [⟨_,b⟩]
  | .bind _ _ _ a _ b | .arrow a b | .bigOver _ _ _ a b => [⟨_,a⟩,⟨_,b⟩]
  | .app a b | .pair a b | .binary _ a b | .compound _ a b | .ascribe a b => [⟨_,a⟩,⟨_,b⟩]
  | .ellipsis pre a b => (pre.toList ++ [a,b]).map (fun t => ⟨_,t⟩)
  | .explicitList xs => xs.toList.map (fun t => ⟨_,t⟩)
  | .segmentList xs => xs.nodes
  | .conjunctionList a rest => (a :: rest.toList).map (fun t => ⟨_,t⟩)
  | .call fn a n args => [⟨_,fn⟩, ⟨_,a⟩] ++ (List.finRange n).map (fun j => ⟨_,args j⟩)
  | .book i _ _ fields => (List.finRange (table.rows.get i).pattern.arity).map (fun j => ⟨_,fields j⟩)
  | .generator _ _ _ k _ fields _ b => (List.finRange k.count).map (fun j => ⟨_,fields j⟩) ++ [⟨_,b⟩]

private def Endpoint.locals : Endpoint Γ → List Nat
  | .numeral _ => []
  | .coordinate i => [i.val.rev.val]
  | .add x y | .sub x y | .mul x y => x.locals ++ y.locals

private def Endpoint.hasNumeral : Endpoint Γ → Bool
  | .numeral _ => true
  | .coordinate _ => false
  | .add x y | .sub x y | .mul x y => x.hasNumeral || y.hasNumeral

private def inspectPattern (c : Context Γ) : Nat → Formula.Child lib table → Read (List Nat)
  | 0, _ => throw "ellipsis inspection exceeds its source depth"
  | fuel+1, ⟨_, f⟩ => do
    let own ← match f with
      | .var i | .finVal i => pure [i.val.rev.val]
      | .app fn arg | .call fn arg .. => do
        if let .numeral n := arg then
          if let some d := fn.applicationDomain? c then
            if d.isAppOfArity rangeIndexName 2 then Range.checkLiteral c d n
        pure []
      | .select v arg => do
        if let .numeral n := arg then
          if let some i := prefixVar Γ v.val.val then
            let .forallE _ d _ _ := (c.lookup i.val).type | throw "expected a range family"
            Range.checkLiteral c d n
        pure [v.val.val.rev.val]
      | .range .. | .bounded .. => pure []
      | .book .. | .generator .. | .global .. | .typeStar _ | .numeral _ | .ellipsis .. | .explicitList _ | .segmentList _ |
        .conjunctionList .. | .pair .. | .arrow .. | .compound .. | .binary .. | .unary .. | .ascribe .. |
        .bind .. | .bindInferred .. | .big .. | .bigOver .. => pure []
    return own ++ (← f.children.mapM (inspectPattern c fuel)).flatten

/-- Choose the unique maximal operand in a coordinate position. Both discovery
and substitution use the same scoped walk, including the domain of a call. -/
private def abbreviated (c : Context Γ) (displayedNames : List Nat) (last : Formula lib table Γ) :
    Read (PatternBody lib table Γ × Endpoint Γ) := do
  let e : Embedding Γ ({name := ellipsisIndex} :: Γ) :=
    {Embedding.skip _ with hole := some ⟨0,rfl⟩}
  let collect : CoordinateMap lib table (StateT (List (Endpoint Γ)) Read) := {
    argument := coordinateArgument c
    visit := fun embedding f => do
      let some x := f.endpoint.toOption.bind (·.inPrefix c) | return none
      let some v := embedding.hole | return none
      modify (x :: ·)
      return some (.var v)
  }
  let (_, positions) ← (last.mapCoordinates collect e false).run []
  let fresh := positions.filter fun x => x.locals.any (!displayedNames.contains ·)
  let candidates := if fresh.isEmpty then positions.filter Endpoint.hasNumeral else fresh
  let [bound] := candidates.eraseDups | throw "an abbreviated ellipsis needs one distinct maximal natural coordinate"
  let replace : CoordinateMap lib table Read := {
    argument := coordinateArgument c
    visit := fun embedding f =>
      if f.endpoint.toOption.bind (·.inPrefix c) == some bound then pure (embedding.hole.map Formula.var) else pure none
  }
  return (← last.mapCoordinates replace e false,bound)

/-- Result of expanding an ellipsis into a range `[lower, upper]`, an abstracted `body` bound over
`ellipsisIndex`, and any displayed prefix terms requiring guarded equality obligations. -/
structure EllipsisPattern (lib : Library) (table : BookTable) (Γ : Binders) where
  lower : Endpoint Γ
  upper : Endpoint Γ
  body : Formula lib table ({name := ellipsisIndex} :: Γ)
  displayed : List (Formula lib table Γ)

/-- Read candidate keys in coordinate positions of this displayed term. An abbreviated
scalar can have no such position. In that case the template keeps its own bound index. -/
def EllipsisPattern.offsetKeys (p : EllipsisPattern lib table Γ) (c : Context Γ) (j : Nat)
    (displayed : Formula lib table Γ) : Read (List (OffsetKey Γ)) := do
  let collect : CoordinateMap lib table (StateT (List (OffsetKey Γ)) Read) := {
    argument := coordinateArgument c
    visit := fun _ node => do
      if let some x := node.endpoint.toOption.bind (·.inPrefix c) then
        if x.denotesOffset p.lower j then modify (Endpoint.offsetKey node Γ :: ·)
      return none
  }
  let whole := match p.body with | .var i => i.val.val == 0 | _ => false
  let (_, keys) ← (displayed.mapCoordinates collect (Embedding.skip {name := ellipsisIndex}) whole).run []
  return keys.eraseDups

/-- Choose the varying sites before looking at any value or equality proof. -/
def expandEllipsis (c : Context Γ) (pre : Entries lib table Γ) (first last : Formula lib table Γ) :
    Read (EllipsisPattern lib table Γ) := do
  let earlier := pre.toList
  let displayed := earlier ++ [first]
  let inPrefix ← displayed.mapM fun t => inspectPattern c (t.depth+1) ⟨_,t⟩
  let _ ← inspectPattern c (last.depth+1) ⟨_,last⟩
  let whole := !earlier.isEmpty && (match first, last with
    | .numeral _, _ | .var _, .var _ => (first.endpoint.toOption.bind (·.inPrefix c)).isSome &&
      (last.endpoint.toOption.bind (·.inPrefix c)).isSome
    | _, _ => false)
  match pattern c (first.depth+1) first last whole with
  | .ok (body, limits) =>
    match limits.eraseDups with
    | [(a,b)] =>
      if earlier.isEmpty then return ⟨a,b,body,[]⟩
      return ⟨← a.before earlier.length,b,body,displayed⟩
    | [] => throw "an ellipsis needs a varying coordinate"
    | _ => throw "ellipsis selections have mismatched endpoint pairs"
  | .error (.invalid reason) => throw reason
  | .error .shape =>
    let (body,bound) ← abbreviated c inPrefix.flatten last
    return ⟨.numeral 0,bound,body,displayed⟩

end ArtaReader
