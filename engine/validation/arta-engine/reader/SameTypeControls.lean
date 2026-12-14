import ArtaReader.Elaborate
import ArtaReader.Input
import Lean.Environment
import Lean.Elab.Command

/-! These controls compare universe levels as Lean's kernel does and exercise the conversion
relation shared by carrier election and casting. ErasureCompare.lean checks the verdicts against
`Lean.Kernel.isDefEq`. -/

open Lean ArtaReader

private def u : Level := .param `u
private def v : Level := .param `v
private def w : Level := .param `w

/-- The signatures the controls need: the scalar choice and its carrier type, a range index with its
rows, the inclusions into scalars and degrees, the two real casts, `WithBot`, `Eq`, `Set` with its
universal set, `T.{u} : Type`, a constant whose level its type does not use, and an opaque `F : True → ℕ`,
whose values are range lengths. -/
private def sigs : Except String Signatures := do
  let type0 : Expr := .sort (.succ .zero)
  let typeU : Expr := .sort (.succ (.param `u))
  let nat : Expr := .const `Nat []
  let rc : Expr := .const `Corpus.Axler.RealOrComplex []
  let carrier (f : Expr) : Expr := .app (.const `Corpus.Axler.RealOrComplex.carrier []) f
  let index (n m : Expr) : Expr := mkApp2 (.const rangeIndexName []) n m
  let overIndex (result : Expr) : Expr :=
    .forallE `n nat (.forallE `m nat (.forallE `i (index (.bvar 1) (.bvar 0)) result .default) .default) .default
  let sig (ls : List Name) (e : Expr) : Except String Signature :=
    return {levels := ls, type := ← (Search.evaluate (ClosedExpr.fromWire e)).mapError toString}
  let entries : List (Name × List Name × Expr) := [
    (`Nat, [], type0), (`Int, [], type0), (`Real, [], type0), (`Complex, [], type0),
    (`Corpus.Axler.RealOrComplex, [], type0),
    (`Corpus.Axler.RealOrComplex.carrier, [], .forallE `F rc type0 .default),
    (`RCLike, [`u], .forallE `K typeU typeU .default),
    (`Corpus.Axler.RealOrComplex.rclike, [], .forallE `F rc (.app (.const `RCLike [.zero]) (carrier (.bvar 0))) .default),
    (rangeIndexName, [], .forallE `n nat (.forallE `m nat type0 .default) .default),
    (rangeIndexName.str "val", [], overIndex nat),
    (rangeIndexName.str "integer", [], overIndex (.const `Int [])),
    (rangeIndexName.str "real", [], overIndex (.const `Real [])),
    (rangeIndexName.str "complex", [], overIndex (.const `Complex [])),
    (`Corpus.Axler.Identifications.indexScalarInclusion, [],
      .forallE `F rc (overIndex (carrier (.bvar 3))) .default),
    (`WithBot, [`u], .forallE `α typeU typeU .default),
    (`Corpus.Axler.Identifications.indexDegreeInclusion, [], overIndex (.app (.const `WithBot [.zero]) nat)),
    (`Complex.ofReal, [], .forallE `x (.const `Real []) (.const `Complex []) .default),
    (`RCLike.ofReal, [`u], .forallE `K typeU (.forallE `i (.app (.const `RCLike [.param `u]) (.bvar 0))
      (.forallE `x (.const `Real []) (.bvar 2) .default) .instImplicit) .implicit),
    (`Eq, [`u], .forallE `α (.sort (.param `u)) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) (.sort .zero) .default) .default) .implicit),
    (`Nat.succ, [], .forallE `n nat nat .default),
    (`Set, [`u], .forallE `α typeU typeU .default),
    (`Set.univ, [`u], .forallE `α typeU (.app (.const `Set [.param `u]) (.bvar 0)) .implicit),
    (`T, [`u], type0),
    (`True, [], .sort .zero),
    (`F, [], .forallE `h (.const `True []) nat .default),
    (`f, [`v], .forallE `α (.sort (.param `v)) nat .default)]
  entries.foldlM (fun acc (n, ls, e) => return acc.insert n (← sig ls e)) {}

/-- The scope of a book that has, or has not yet, defined the natural degree. -/
private def scope (degree : Bool) : Scope :=
  {chapterNames := if degree then .ofList [`Corpus.Axler.Identifications.naturalDegree] else {}}

/-- Read a local `x : type` at `target`, after `K : RealOrComplex`; both are given as functions of `K`. -/
private def castAt (degree : Bool) (type target : ∀ {Γ : Binders}, Term Γ → Term Γ) : Canonical.Check Unit :=
  FormulaRead.result do
    let c ← (Context.empty (← sigs) (scope degree)).bind `K (.const `Corpus.Axler.RealOrComplex [])
    let c ← c.bind `x (type (.var 0))
    discard <| c.cast (.var 0) (target (.var 1))

private def reads : Canonical.Check α → Bool
  | .ok _ => true
  | .error _ => false

private def refusedAs (why : String) : Canonical.Check α → Bool
  | .error (.refused text) => why.isPrefixOf text
  | _ => false

private def sortOf (l : Level) : ∀ {Γ : Binders}, Term Γ → Term Γ := fun _ => .sort l

/-! L1 (R4): `Sort (max u u)` against `Sort u`, as `sameType` and as a cast in either direction; a scalar
choice read at `Sort (max 1 1)`; and a constant's levels. -/

#guard ((Term.sort (.max u u) : Term []).sameType (.sort u)).run' Search.defaultFuel == some true
#guard ((Term.sort u : Term []).sameType (.sort (.max u u))).run' Search.defaultFuel == some true
#guard reads (castAt false (sortOf u) (sortOf (.max u u)))
#guard reads (castAt false (sortOf (.max u u)) (sortOf u))
#guard reads (castAt false (fun _ => .const `Corpus.Axler.RealOrComplex []) (sortOf (.max (.succ .zero) (.succ .zero))))
#guard ((Term.const `List [.max u u] : Term []).sameType (.const `List [u])).run' Search.defaultFuel == some true

/-! L2 (R4): `Sort u` against `Sort v` is still refused. -/

#guard ((Term.sort u : Term []).sameType (.sort v)).run' Search.defaultFuel == some false
#guard refusedAs "no direct coercion" (castAt false (sortOf u) (sortOf v))

/-! L3 (D1): the kernel's relation, not Lean's `Level.isEquiv`. `imax v (u+1)` against `max v (u+1)`:
Lean identifies them, the kernel does not, so the cast is refused. `succ (imax vw vw)` against
`max (succ (imax vw vw)) vw`, vw := `max v w`: the kernel identifies them, Lean does not. -/

private def vw : Level := .max v w
#guard refusedAs "no direct coercion" (castAt false (sortOf (.imax v (.succ u))) (sortOf (.max v (.succ u))))
#guard reads (castAt false (sortOf (.succ (.imax vw vw))) (sortOf (.max (.succ (.imax vw vw)) vw)))

-- Both the direct reader and row inference must preserve a typed successor. A predecessor
-- of a composite level is only a candidate. Level.dec on imax (v+1) (u+1) produces
-- max v u, whose successor the kernel distinguishes from that imax.
private def inferredLevel (l : Level) (expected : Option Level) : Read Bool := do
  let c := (Context.empty (← sigs)).underBinder {name := `T} (.sort l) .default
  let direct := (c.universe (.var 0)).evaluate
  let row := RowAdmission.applyDeclaration c `Set [.var 0]
  match expected, direct, row with
  | some p, .ok q, .ok term => return q == p && term == .app (.const `Set [p]) (.var 0)
  | none, .error (.grammar _), .error why => return "incompatible universe".isPrefixOf why
  | _, _, _ => return false

#guard let raw := Level.imax v (.succ u)
       inferredLevel (.succ raw) (some raw) matches .ok true
#guard inferredLevel (.imax (.succ v) (.succ u)) none matches .ok true
#guard inferredLevel (.max .zero .one) (some .zero) matches .ok true

/-! L4 (G2): normalization is charged. ℓ₀ := u, ℓ_{k+1} := max ℓ_k ℓ_k, shared; ℓ″ differs from it only
at the first leaf the structural comparison reads (`w` for `u`), so `levelOrder` stops within a few dozen
steps and what is left is normalizing a level whose tree has 2^22 leaves. -/

private def ℓ : Nat → Level
  | 0 => u
  | k + 1 => let l := ℓ k; .max l l

private def ℓ'' : Nat → Level
  | 0 => w
  | k + 1 => .max (ℓ'' k) (ℓ k)

private def spending (work : SearchWork α) : Option (α × Nat) :=
  (work.run Search.defaultFuel).map fun (a, left) => (a, Search.defaultFuel - left)

-- A row with a composite universe cannot become a mere mismatch when the walk stops.
#guard RowAdmission.matchCheckedRowInputs (Δ := []) (Γ := []) [`u] [] [] [.succ u] [ℓ 22]
  matches .error (.noVerdict "notation search budget exhausted")

-- The structural comparison alone stops at the differing leaf after 24 steps; at ebb3ea065 `sameType`,
-- two such comparisons, answered `false` after 48. So what exhausts below is the normalization.
#guard spending ((Term.sort (ℓ 22) : Term []).sameInterface (Term.sort (ℓ'' 22) : Term [])) == some (false, 24)
#guard ((Term.sort (ℓ 22) : Term []).sameType (.sort (ℓ'' 22))).run' 10000 |>.isNone
#guard (spending ((Term.sort (ℓ 22) : Term []).sameType (.sort (ℓ'' 22)))).isNone
-- Equal levels are compared once, structurally, at today's cost.
#guard spending ((Term.sort (ℓ 5) : Term []).sameType (.sort (ℓ 5))) == some (true, 64)

/-! L5 (row 101): election's relation is the cast's. For each ordered pair of carriers, `convertsTo`
holds exactly when the cast reads a local of the first at the second, in a book with and without the
natural degree. The carriers: a range in two spellings, the four numeric types, a scalar carrier,
degrees, two spellings of one sort and of one constant's level, and a β-redex spelling `ℕ`. -/

/-- One range, `Index 3 1`, in two spellings. -/
private def index31 : ∀ {Γ : Binders}, Term Γ → Term Γ := fun _ =>
  .app (.app (.const rangeIndexName []) (.lit (.natVal 3))) (.lit (.natVal 1))
private def index3succ0 : ∀ {Γ : Binders}, Term Γ → Term Γ := fun _ =>
  .app (.app (.const rangeIndexName []) (.lit (.natVal 3))) (.app (.const `Nat.succ []) (.lit (.natVal 0)))

private def carriers : List (String × (∀ {Γ : Binders}, Term Γ → Term Γ)) := [
  ("Index 3 1", index31), ("Index 3 (succ 0)", index3succ0),
  ("ℕ", fun _ => .const `Nat []), ("ℤ", fun _ => .const `Int []), ("ℝ", fun _ => .const `Real []),
  ("ℂ", fun _ => .const `Complex []),
  ("carrier K", fun k => .app (.const `Corpus.Axler.RealOrComplex.carrier []) k),
  ("WithBot ℕ", fun _ => .app (.const `WithBot [.zero]) (.const `Nat [])),
  ("Sort u", sortOf u), ("Sort (max u u)", sortOf (.max u u)),
  ("T.{u}", fun _ => .const `T [u]), ("T.{max u u}", fun _ => .const `T [.max u u]),
  ("(fun α ↦ α) ℕ", fun _ => .app (.lam {name := `α} (.sort (.succ .zero)) (.var 0) .default) (.const `Nat []))]

/-- Whether election's relation holds from `a` to `b`, after `K : RealOrComplex`. -/
private def converts (degree : Bool) (a b : ∀ {Γ : Binders}, Term Γ → Term Γ) : Option Bool :=
  match sigs with
  | .ok s => ((Context.empty s (scope degree)).bind `K (.const `Corpus.Axler.RealOrComplex [])).toOption.bind
      fun c => (c.convertsTo (a (.var 0)) (b (.var 0))).run' Search.defaultFuel
  | .error _ => none

/-- The cast's verdict: it reads, it is refused, or `none`, no verdict, which no control may take for a
refusal. -/
private def castVerdict : Canonical.Check α → Option Bool
  | .ok _ => some true
  | .error (.refused _) => some false
  | .error (.noVerdict _) => none

/-- The ordered pairs on which election and the cast disagree, or either gives no verdict. -/
private def disagreements (degree : Bool) : List (String × String) := Id.run do
  let mut found := []
  for (p, a) in carriers do
    for (q, b) in carriers do
      let agree := match converts degree a b, castVerdict (castAt degree a b) with
        | some x, some y => x == y
        | _, _ => false
      unless agree do found := found ++ [(p, q)]
  return found

/-- info: [] -/
#guard_msgs in #eval disagreements false
/-- info: [] -/
#guard_msgs in #eval disagreements true

/-- Whether election from `offers` at `k` elects `expected` at `k`. -/
private def electsAt (c : Context Γ) (offers : List (∀ {Γ : Binders}, Term Γ → Term Γ))
    (expected : ∀ {Γ : Binders}, Term Γ → Term Γ) (k : Term Γ) : Bool :=
  (c.electCarrier (offers.toArray.map fun f => f k)).run' Search.defaultFuel == some (some (expected k))

/-- Whether election from `offers`, after `K : RealOrComplex`, elects `expected`. -/
private def elects (offers : List (∀ {Γ : Binders}, Term Γ → Term Γ)) (expected : ∀ {Γ : Binders}, Term Γ → Term Γ) :
    Bool :=
  match sigs with
  | .ok s => match ((Context.empty s (scope false)).bind `K (.const `Corpus.Axler.RealOrComplex [])).toOption with
    | some c => electsAt c offers expected (.var 0)
    | none => false
  | .error _ => false

-- Spellings of one carrier elect the `erasureLt`-least in either order (D6): `u` before `max u u`, and
-- `Nat.succ 0` before the numeral 1.
#guard elects [fun _ => .const `T [.max u u], fun _ => .const `T [u]] (fun _ => .const `T [u])
#guard elects [fun _ => .const `T [u], fun _ => .const `T [.max u u]] (fun _ => .const `T [u])
#guard elects [index31, index3succ0] index3succ0
#guard elects [index3succ0, index31] index3succ0

/-! `(fun (x : ℕ) ↦ ℕ) 0` and `(fun {x : ℕ} ↦ ℕ) 0` differ only in binder information,
which `erasureLt` does not read, and both are spellings of `ℕ`. Every order elects the explicit one, which
the interface order puts first, and `x = y` and `y = x` are written at it. -/

private def explicitNat : ∀ {Γ : Binders}, Term Γ → Term Γ := fun _ =>
  .app (.lam {name := `x} (.const `Nat []) (.const `Nat []) .default) (.lit (.natVal 0))
private def implicitNat : ∀ {Γ : Binders}, Term Γ → Term Γ := fun _ =>
  .app (.lam {name := `x} (.const `Nat []) (.const `Nat []) .implicit) (.lit (.natVal 0))

#guard elects [explicitNat, implicitNat] explicitNat
#guard elects [implicitNat, explicitNat] explicitNat

/-- The carriers `x = y` and `y = x` are written at, after `x : (fun (x : ℕ) ↦ ℕ) 0` and
`y : (fun {x : ℕ} ↦ ℕ) 0`: each equality's type argument. -/
private def equalityCarriers : Canonical.Check (Bool × Bool) := FormulaRead.result do
  let c ← (Context.empty (← sigs) (scope false)).bind `x (explicitNat (.sort .zero))
  let c ← c.bind `y (implicitNat (.sort .zero))
  let forward := (← elaborateFormula c (← parseFormula c.scope _ "x = y") none).getAppArgs[0]?
  let backward := (← elaborateFormula c (← parseFormula c.scope _ "y = x") none).getAppArgs[0]?
  return (forward == backward, forward == some (explicitNat (.sort .zero)))

#guard equalityCarriers matches .ok (true, true)

/-! For captured proofs `h₀ h₁ : True`, A has length
`F h₁` written `s`, U has the same length unwritten, and B has length `F h₀` written `s`. A identifies
with U by syntax and with B by `s`, while U and B do not identify in the reader. Every order must
elect A. Proof irrelevance makes the shared key sound in the kernel. -/

opaque Arta.Almanac.RangeLists.Index : Nat → Nat → Type
opaque F : True → Nat

/-- `Index 0 (F h)`, its length written `s` or unwritten. -/
private def lengthRange (h : Term Γ) (written : Bool) : Term Γ :=
  .app (.app (.const rangeIndexName []) (.lit (.natVal 0)))
    (.app (.const `F []) h (if written then some (.atom `s) else none))

/-- Whether election from the types of `operands` elects `a`, by `Term.identical`, and each operand
casts to it. -/
private def electsAndCasts (env : Environment) (c : Context Γ) (operands : List (Term Γ))
    (a : Term Γ) : FormulaRead Bool := do
  let offered ← operands.toArray.mapM fun x => do return ← c.typeOf x
  let offers ← offerCarriers #[] offered
  unless offers.size == 3 do return false
  let some carrier ← c.electCarrier offers | return false
  unless carrier.identical a do return false
  for x in operands do
    -- Applying id at the elected type checks the cast against its claim, even for an identity cast.
    let cast ← c.cast x carrier
    let closed ← (c.close ((Term.const `id [.one]).apps #[carrier, cast])).toWireExpr
    match Kernel.check env {} closed with
    | .ok _ => pure ()
    | .error (.appTypeMismatch ..) => throw (.refused "kernel appTypeMismatch at the elected carrier")
    | .error _ => throw (.refused "the kernel rejected the closed cast")
  return true

private def everyOrder (env : Environment) (c : Context Γ) (a u b : Term Γ) : FormulaRead (List Bool) := do
  let carrier ← c.typeOf a
  [[a, u, b], [a, b, u], [u, a, b], [u, b, a], [b, a, u], [b, u, a]].mapM fun order =>
    electsAndCasts env c order carrier

/-- For each of the six orders of locals of types A, U and B, whether election elects A and each local
casts to it. -/
private def tripleElections (env : Environment) : Canonical.Check (List Bool) := FormulaRead.result do
  let c := Context.empty (← sigs) (scope false)
  let c := c.underBinder {name := `h₀, role := .proofLocal} (.const `True []) .default
  let c := c.underBinder {name := `h₁, role := .proofLocal} (.const `True []) .default
  let c ← c.bind `a (lengthRange (.var 0) true)
  let c ← c.bind `u (lengthRange (.var 1) false)
  let c ← c.bind `b (lengthRange (.var 3) true)
  everyOrder env c (.var 2) (.var 1) (.var 0)

run_cmd
  match tripleElections (← getEnv) with
  | .ok [true, true, true, true, true, true] => pure ()
  | .ok _ => throwError "expected all six orders to elect A"
  | .error (.refused why) | .error (.noVerdict why) => throwError "{why}"

/-! Two coercions depend on the value, and election never offers them (G4): a scalar choice read as its
carrier type at `Sort 1`, and a type `α : Sort (u+1)` read as its universal set at `Set α`. -/

#guard reads (castAt false (fun _ => .const `Corpus.Axler.RealOrComplex []) (sortOf (.succ .zero)))
#guard converts false (fun _ => .const `Corpus.Axler.RealOrComplex []) (sortOf (.succ .zero)) == some false

/-- Cast a local `α : Sort (u+1)` to `Set α`, or say whether election's relation holds between them. -/
private def universalSet (cast : Bool) : Canonical.Check Bool := FormulaRead.result do
  let c ← (Context.empty (← sigs) (scope false)).bind `α (.sort (.succ u))
  if cast then return (← c.cast (.var 0) (.app (.const `Set [u]) (.var 0))) matches .app (.const `Set.univ _) _
  c.convertsTo (.sort (.succ u)) (.app (.const `Set [u]) (.var 0))

#guard universalSet true matches .ok true
#guard universalSet false matches .ok false

/-! L6 (row 101 end to end): a range index and a degree with no natural degree in the book have no
common carrier; once the book defines it, the index converts. -/

private def formula (degree : Bool) (text : String) : Canonical.Check Unit := FormulaRead.result do
  let c ← (Context.empty (← sigs) (scope degree)).bind `i
    (.app (.app (.const rangeIndexName []) (.lit (.natVal 3))) (.lit (.natVal 1)))
  let c ← c.bind `d (.app (.const `WithBot [.zero]) (.const `Nat []))
  discard <| elaborateFormula c (← parseFormula c.scope _ text) none

private def outcome : Canonical.Check Unit → String
  | .ok _ => "read"
  | .error (.refused why) => s!"refused: {why}"
  | .error _ => "no verdict"

/-- info: "refused: no common carrier for bytes 0–1 and bytes 4–5" -/
#guard_msgs in #eval outcome (formula false "i = d")
#guard formula true "i = d" matches .ok ()

/-! The two origins disagree after four nodes of each sameType pass.
The lengths are separately built applications of f.{L} : Sort L → Nat, with L equivalent
to 1. The charged comparisons must reach their own limit even after earlier passes succeed. -/

private def maxTree : Nat → Level → Level
  | 0, leaf => leaf
  | k+1, leaf => let l := maxTree k leaf; .max l l

/-- Rebuild the right spine, changing only the last leaf. -/
private def rightSpine : Nat → Level → Level → Level
  | 0, _, last => last
  | k+1, leaf, last => .max (maxTree k leaf) (rightSpine k leaf last)

private def lengthAt (l : Level) : Term Γ := .app (.const `f [l]) (.const `Nat [])

private def indexAt (origin length : Term Γ) : Term Γ :=
  .app (.app (.const rangeIndexName []) origin) length

private def leftIndex (k : Nat) : Term Γ :=
  indexAt (.lit (.natVal 1)) (lengthAt (maxTree k (.succ .zero)))

private def rightIndex (k : Nat) : Term Γ :=
  indexAt (.app (.const `Nat.succ []) (.lit (.natVal 0)))
    (lengthAt (rightSpine k (.succ .zero) (.succ .zero)))

/-- Three Term nodes plus 2^k leaves of two Level nodes each and 2^k−1 maxima. -/
private def lengthCost (k : Nat) := 3 * 2^k + 2

/-- Exact completion and exhaustion one step earlier. A grammar failure is never exhaustion. -/
private def costs (work : SearchWork Bool) (steps : Nat) : Bool :=
  work.run steps == some (true, 0) && (work.run' (steps - 1)).isNone

private def convertsRange (k : Nat) := (Context.empty {}).convertsTo (leftIndex k) (rightIndex k)

#guard (convertsRange 12).run' 8 == none
-- Eight type-comparison steps, one mismatched origin and its two numeric evaluations (1+2).
#guard costs (convertsRange 12) (8 + 4 + lengthCost 12)

private def castRange (k : Nat) : FormulaRead Bool := do
  let c := (Context.empty (← sigs)).underBinder {name := `x} (leftIndex k) .default
  return (← c.cast (.var 0) (rightIndex k)) == .var 0

private def carriedRange (k : Nat) : FormulaRead Bool := do
  let c := (Context.empty (← sigs)).underBinder {name := `x} (leftIndex k) .default
  return (← Range.selection c (rightIndex k) (.var 0)) matches .carried (.var ⟨0, _⟩)

private def readsAtCost (read : FormulaRead Bool) (steps : Nat) : Bool :=
  (FormulaRead.result read steps matches .ok true) &&
    (FormulaRead.result read (steps-1) matches .error (.noVerdict "notation search budget exhausted"))

#guard readsAtCost (castRange 12) (8 + 4 + lengthCost 12)
#guard readsAtCost (carriedRange 12) (4 + lengthCost 12)

/-- For the ordered offers A, B, election checks each of AA, AB, BA, BB twice.
Agreement first reads the four-node BA mismatch. Both offers survive, so only the order reads BA again. -/
private def electionCost (k : Nat) : Nat :=
  let d := lengthCost k
  2 * ((d+4) + (d+12) + (d+12) + (d+6)) + 4 + 4

#guard costs (do
  let elected ← (Context.empty {}).electCarrier #[leftIndex 8, rightIndex 8]
  return elected == some (rightIndex 8)) (electionCost 8)

private def rangeEquality (k : Nat) : FormulaRead Bool := do
  let c := (Context.empty (← sigs)).underBinder {name := `x} (leftIndex k) .default
  let c := c.underBinder {name := `y} (rightIndex k) .default
  let tree : Formula (Library.atScope c.scope) .empty [{name := `y}, {name := `x}] :=
    .binary .eq (.var ⟨1, by decide⟩) (.var ⟨0, by decide⟩)
  let result ← elaborateFormula c ⟨tree, none⟩ none
  return result.getAppArgs[0]? == some (leftIndex k)

/-- Three formula nodes. Combining offers compares four nodes, then elects. Each
singleton agrees without a walk. Direct range equality costs d+4,
the representative costs 4+1+3+d, and the two completions compare AA and AB
before casting B to A. Applying Eq charges three arguments, the three-node
sort comparison and the AA and AB checks on the two values. No parsing
or wire decoding is in this measurement. -/
private def rangeEqualityCost (k : Nat) : Nat :=
  let d := lengthCost k
  let application := 3 + 3 + (d+4) + (d+12)
  3 + 4 + electionCost k + (d+4) + (4+1+3+d) + (d+4) + 4 + (d+12) + application

#guard readsAtCost (rangeEquality 8) (rangeEqualityCost 8)

-- Three formula nodes, one three-node offer comparison, three application steps,
-- three sort nodes and both three-node domain checks. A binder rename costs nothing.
private def productEquality (name : Name) : FormulaRead Bool := do
  let product {Γ : Binders} (n : Name) : Term Γ :=
    .forallE {name := n} (.const `Nat []) (.const `Nat []) .default
  let c := (Context.empty (← sigs)).underBinder {name := `x} (product `a) .default
  let c := c.underBinder {name := `y} (product name) .default
  let tree : Formula (Library.atScope c.scope) .empty [{name := `y}, {name := `x}] :=
    .binary .eq (.var ⟨1, by decide⟩) (.var ⟨0, by decide⟩)
  let result ← elaborateFormula c ⟨tree, none⟩ none
  return result.getAppArgs[0]?.any (·.identical (product (Γ := []) `a))

#guard readsAtCost (productEquality `a) 18
#guard readsAtCost (productEquality `b) 18

private def directEquality (xType yType : Term [])
    (expectedArgs : Array (Term [{name := `y}, {name := `x}])) : FormulaRead Bool := do
  let c := (Context.empty (← sigs)).underBinder {name := `x} xType .default
  let c := c.underBinder {name := `y} (yType.weaken {name := `x}) .default
  let tree : Formula (Library.atScope c.scope) .empty [{name := `y}, {name := `x}] :=
    .binary .eq (.var ⟨1, by decide⟩) (.var ⟨0, by decide⟩)
  let result ← elaborateFormula c ⟨tree, none⟩ none
  return result == (Term.const `Eq [.one]).apps expectedArgs

-- Both offers survive, so the left operand still needs its cast to the elected carrier.
private def realComplexEquality : FormulaRead Bool :=
  directEquality (.const `Real []) (.const `Complex [])
    #[.const `Complex [], .app (.const `Complex.ofReal []) (.var 1), .var 0]

#guard readsAtCost realComplexEquality 34

-- Even a single range offer requires both five-node interface comparisons.
private def singletonRangeEquality : FormulaRead Bool :=
  let idx {Γ : Binders} : Term Γ := index31 (.sort .zero)
  directEquality idx idx #[idx, .var 1, .var 0]

#guard readsAtCost singletonRangeEquality 41

#guard costs (Term.sameOperand (Γ := []) (lengthAt (maxTree 12 (.succ .zero)))
  (lengthAt (rightSpine 12 (.succ .zero) (.succ .zero)))) (lengthCost 12)
-- Equal depth down to the final leaf. Its mismatch skips the last term argument, Nat.
#guard costs (do return !(← Term.sameOperand (Γ := []) (lengthAt (maxTree 12 (.succ .zero)))
  (lengthAt (rightSpine 12 (.succ .zero) (.succ (.param `v)))))) (lengthCost 12 - 1)

private def writtenTree : Nat → Written ν
  | 0 => .atom `x
  | k+1 => let w := writtenTree k; .app w w

private def annotated (k : Nat) (name : Name) : Term Γ :=
  .app (.const name []) (.const `Nat []) (some (writtenTree k))

-- Only the written key is read. In offer identity the same key is followed by both term children.
#guard costs (Term.sameOperand (Γ := []) (annotated 8 `first) (annotated 8 `second)) (2^9)
#guard costs (Term.identicalWork (annotated (Γ := []) 8 `first) (annotated (Γ := []) 8 `first)) (2^9 + 2)
#guard costs (do
  let offers ← offerCarriers (Γ := []) #[annotated 8 `first] #[annotated 8 `first]
  return offers.size == 1) (2^9 + 2)

-- Binder metadata cannot skip the written key below it or change the first spelling retained.
#guard costs (do
  let product (b : Binder) : Term [] := .forallE b (.const `Nat []) (annotated 8 `f) .default
  let first := product {name := `a}
  let other := product {name := `b, visible := false, role := .proofLocal, rangeFamily := true}
  let offers ← offerCarriers #[first] #[other]
  return offers.size == 1 && offers[0]?.any (·.identical first)) (2^9 + 4)

-- Deduplication must spend the reading's own allowance
-- on the shared Written tree before election can take its interface shortcut.
private def sharedOffers : FormulaRead (Option (Term [])) := do
  let offers ← offerCarriers #[] #[annotated 20 `f, annotated 20 `f]
  (Context.empty {}).electCarrier offers

#guard FormulaRead.result sharedOffers matches .error (.noVerdict "notation search budget exhausted")

private def deepLevel := (List.range 1024).foldl (fun l _ => Level.succ l) .zero
private def deepNat : Term [] := (List.range 1024).foldl
  (fun n _ => Term.app (.const `Nat.succ []) n) (.lit (.natVal 0))
private def deepKey : Written (Var []) := (List.range 1024).foldl
  (fun key _ => Written.app (.atom `f) key) (.atom `x)

#guard ((Term.sameOperand (Γ := []) (.sort deepLevel) (.sort deepLevel)).run' Search.defaultFuel).isNone
#guard let a : Term [] := .app (.const `f []) (.const `x []) (some deepKey)
       ((a.sameOperand a).run' Search.defaultFuel).isNone
#guard (((Context.empty {}).natValueWork? deepNat).run' Search.defaultFuel).isNone

private def localNumbers :=
  let n : Binder := {name := `n}
  let m : Binder := {name := `m}
  let nat : Term [] := .const `Nat []
  let c := (Context.empty {}).underBinder n nat .default (some (.lit (.natVal 2), false))
  c.underBinder m (.const `Nat []) .default (some (.app (.const `Nat.succ []) (.var 0), false))

-- m+n: three Nat visits, two telescope entries and three visits in their equations. Both
-- variables use the same prefix. A miss before the right summand never forces the prefix.
#guard costs (do
  let sum : Term [{name := `m}, {name := `n}] := (Term.const `Nat.add []).apps #[.var 0, .var 1]
  return (← localNumbers.natValueWork? sum) == some 5) 8
#guard costs (do
  let sum : Term [{name := `m}, {name := `n}] := (Term.const `Nat.add []).apps #[.const `unknown [], .var 0]
  return (← localNumbers.natValueWork? sum).isNone) 2

#guard costs (do
  let c := Context.empty {}
  let r ← c.rangeRepresentative (leftIndex 8) (rightIndex 8)
  return r.identical (leftIndex (Γ := []) 8)) (lengthCost 8 + 8)
#guard costs (do
  let product (domain : Term []) := Term.forallE {name := `i} domain (.const `Nat []) .default
  (Context.empty {}).identifies (product (leftIndex 8)) (product (rightIndex 8))) (lengthCost 8 + 15)

-- On an erasure-order tie the secondary comparison reads the binder flag at its root.
#guard costs ((Term.lam (Γ := []) {name := `x} (.const `Nat []) (.const `Nat []) .default).electionLt
  (.lam {name := `x} (.const `Nat []) (.const `Nat []) .implicit)) 4

-- A written free reference keeps its position from the outside when a binder is added.
private def atRef (i : Var Γ) : Term Γ := .app (.const `f []) (.const `Nat []) (some (.ref i))
#guard let old := atRef (Γ := [{name := `x}]) 0
       let retained := atRef (Γ := [{name := `y}, {name := `x}]) 1
       let fresh := atRef (Γ := [{name := `y}, {name := `x}]) 0
       costs (old.identicalWork retained) 4 && costs ((!·) <$> old.identicalWork fresh) 2

-- Exercise the charged evaluator against the pure range signature's equations. Include misses
-- in both summands and repeated references to a definition that depends on the previous entry.
#guard Id.run do
  let terms : List (Term [{name := `m}, {name := `n}]) :=
    [.var 0, .var 1, .lit (.natVal 0), .lit (.natVal 4), .const `unknown []]
  let sums := terms.flatMap fun a => terms.map fun b => (Term.const `Nat.add []).apps #[a, b]
  let inputs := terms ++ sums ++ sums.map (Term.app (.const `Nat.succ []) ·)
  return inputs.all fun e => (localNumbers.natValueWork? e).run' Search.defaultFuel == some (localNumbers.natValue? e)

-- Both keyed spellings survive collection. Keeping the first interface-equal offer preserves
-- the written scalar carrier; folding their normalized representatives would instead elect Real.
#guard costs (do
  let scalar (key : Name) : Term [] :=
    .app (.const `Corpus.Axler.RealOrComplex.carrier []) (.const `Corpus.Axler.RealOrComplex.real []) (some (.atom key))
  let offers ← offerCarriers #[scalar `s] #[scalar `t]
  let some elected ← (Context.empty {}).electCarrier offers | return false
  return offers.size == 2 && elected.identical (scalar `s)) (2 + 3)

-- An Index head may carry levels. Recognizing its two arguments costs no traversal of its spine.
#guard costs (do
  let range : Term [] := (Term.const rangeIndexName [.param `u]).apps #[.lit (.natVal 0), .lit (.natVal 3)]
  (Context.empty {}).sameRange range range) 2
#guard ((Context.empty {}).sameRange ((leftIndex 12).app (.lit (.natVal 0))) (rightIndex 12)).run 0 == some (false, 0)

/-- Check the native reader's closed equality, including its captured telescope.
The first request has x : (fun (_ : Type) => T) D and y : T, where T : Sort (imax v (u+1))
and D shares a large product tree. Lean's level normalizer can change Eq's universe to one
the kernel rejects. Reconstructing Eq here would miss the error. -/
def main (args : List String) : IO Unit := do
  let [plainPath, mixedPath] := args | throw (IO.userError "expected the plain and mixed Init exports")
  let plain ← IO.ofExcept <| readSignatures (← IO.FS.readBinFile plainPath)
  let mixed ← IO.ofExcept <| readSignatures (← IO.FS.readBinFile mixedPath)
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Init}] {}
  let input ← IO.getStdin
  -- Each pair differs only in y's unused binder. The mixed case adds a β-redex in
  -- z's type, so the offers cannot all agree by interface equality.
  let pairs := [("x = y (868 bytes)", plain), ("x = y (922 bytes)", plain), ("x + y = z (1185 bytes)", mixed)]
  let twins := pairs.flatMap fun (label, sigs) =>
    [(s!"{label}, different names", sigs), (s!"{label}, same name", sigs)]
  for (label, signatures) in ("x = y (typed imax)", plain) :: twins do
    let line ← input.getLine
    let answer ← IO.ofExcept (Json.parse line)
    unless (← IO.ofExcept (answer.getObjValAs? String "status")) == "read" do
      throw (IO.userError s!"{label}: expected a reading, got {line}")
    let nodes ← IO.ofExcept (answer.getObjValAs? (Array Json) "nodes")
    let terms ← IO.ofExcept (readNodes signatures nodes line.utf8ByteSize).evaluate
    let closed ← IO.ofExcept (lookupIndex terms (← IO.ofExcept (field answer "closed")))
    match Kernel.check env {} closed with
    | .ok _ => IO.println s!"The kernel checked {label}."
    | .error (.appTypeMismatch ..) => throw (IO.userError "kernel appTypeMismatch in the reader's equality")
    | .error _ => throw (IO.userError "the kernel rejected the reader's equality")
  unless (← input.getLine).isEmpty do throw (IO.userError "extra equality response")
