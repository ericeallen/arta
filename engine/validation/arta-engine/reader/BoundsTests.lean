import ArtaReader.Parser
import ArtaReader.RowSource
import ArtaReader.Meet
import CheckedInput

/-! Each control is a growth curve or a bound on one site,
red before its fix. Heartbeats, the runtime's count of small allocations, are the instrument
wherever the work allocates, since no timing noise can move them. Where the work is comparisons
or byte copies, which allocate nothing per step, the instrument is wall time: the least of five
interleaved runs at two sizes, with the threshold between what linear and quadratic growth give. -/

open Lean ArtaReader ArtaReader.Canonical

/-! ## Row 43: stable deduplication and the costs of ambiguous readings and insertions -/

#guard (List.range 256).all fun seed =>
  let xs := (List.range (seed % 33)).map fun j => (seed / (j + 1) + j * j) % 7
  xs.eraseDupsHashed == xs.eraseDups

#guard (List.range 12).all fun fuel => (List.range 15).all fun n =>
  (Search.spend n).run fuel == ((List.range n).forM fun _ => Search.step).run fuel

private def testRow (owner : Name) (band : Band) (pieces : List Piece) : BookRow :=
  let pat := Pattern.pieces pieces
  ⟨owner, pat, .fixed band, .priorField 0 (List.finRange pat.arity)⟩

-- Both paint rows are admitted. Either one can own "once" in a nested application.
-- The article/copula and binary/postfix dagger tables fail admission before parsing.
private def paintTrial (text : String) (word : Option String := none) : FormulaRead Unit := do
  let f := Piece.field .term
  let paint := [.literal "paint" .word, f]
  let rows := [testRow `Book.paint .application paint,
    testRow `Book.paintOnce .application (paint ++ [.literal "once" .word])] ++
    word.toList.map fun w => testRow `Book.predicate .relation [f, .literal "is" .word, .literal w .word]
  let t ← rows.foldlM (fun t r => t.declare r default [] []) BookTable.empty
  discard <| parseReading {} [{name := `x}] text t

private def ambiguityAt (text : String) (fuel : Nat) (word : Option String := none) : Bool :=
  let trial := paintTrial text word
  (FormulaRead.result trial (fuel - 1) matches .error (.noVerdict "notation search budget exhausted")) &&
    match FormulaRead.result trial fuel with
    | .error (.refused reason) => reason.startsWith "ambiguous complete readings"
    | _ => false

-- Both the initial index and the indexes of still-ambiguous repairs share the
-- allowance with admission. A repair also pays for its inserted spelling.
#guard ambiguityAt "paint paint x once ∧ paint paint x once" 1746
#guard ambiguityAt "∀ b, paint paint x once" 1290
#guard ambiguityAt "∀ b c d e, paint paint x once" 1329
#guard ambiguityAt "∀ b₁₁₁₁₁₁₁₁₁₁, paint paint x once" 1453
#guard ambiguityAt "paint paint 12345678901234567890 once" 1300

-- Equal-length compounds differ by one component on every token walk.
#guard ambiguityAt "paint paint (x is cherry-pink) once" 1999 (some "cherry-pink")
#guard ambiguityAt "paint paint (x is red-hot-wet) once" 2009 (some "red-hot-wet")

-- A prefix row forces the insertion check. Adding names to the one binder
-- changes neither the four operand intervals nor the 3^4 - 1 successful rivals.
private def packed (n : Nat) : FormulaRead Unit := do
  let pack := testRow `Book.packing .application [.literal "pack" .word, .field .term]
  let t ← BookTable.empty.declare pack default [] []
  let names := (List.range n).map fun i =>
    "x" ++ (toString i).map (fun c => Char.ofNat (0x2080 + c.toNat - '0'.toNat))
  discard <| parse {} [{name := `P}] s!"∀ {String.intercalate " " names}, (pack P)" t

-- Admission adds 549 to the 988 units before paying for the spellings
-- and signatures. Each of the 80 rivals pays for every name in the group.
private def packedAt (n fuel : Nat) : Bool :=
  (FormulaRead.result (packed n) (fuel - 1) matches .error (.noVerdict "notation search budget exhausted")) &&
    (FormulaRead.result (packed n) fuel).isOk

#guard packedAt 1 2102
#guard packedAt 32 20897

/-- Forces `x` before the caller's next action: a call to an opaque function, so the compiler
cannot move the computation of `x` past the clock read that follows it. -/
@[noinline] private def force (x : α) : IO α := pure x

/-- The least of five interleaved wall times of `act small` and `act large`, in nanoseconds. -/
private def interleaved (act : Nat → Nat → Nat) (expected : Nat → Nat) (small large : Nat) : IO (Nat × Nat) := do
  let mut best := (0, 0)
  for round in [:5] do
    let mut times := #[]
    for n in [small, large] do
      let start ← IO.monoNanosNow
      let actual ← force (act n start)
      times := times.push ((← IO.monoNanosNow) - start)
      unless actual == expected n do throw <| IO.userError s!"input {n} yielded {actual}, expected {expected n}"
    best := if round == 0 then (times[0]!, times[1]!) else (min best.1 times[0]!, min best.2 times[1]!)
  return best

/-- Fails unless four times the input took at most eight times as long: linear gives four,
quadratic sixteen. -/
private def linearIn (what : String) (act : Nat → Nat → Nat) (expected : Nat → Nat) (small : Nat) : IO Unit := do
  let (a, b) ← interleaved act expected small (4 * small)
  IO.println s!"{what}: {small} at {a / 1000} µs; {4 * small} at {b / 1000} µs"
  unless b ≤ 8 * a do
    throw <| IO.userError s!"{what}: {4 * small} took {b / 1000000} ms, more than 8 times {a / 1000000} ms at {small}"

/-! ## Row 90: `Formula.parenthesized` appends each byte once -/

private abbrev Chain := Formula (Library.atScope {}) .empty []

private def leftChain (n : Nat) : Chain :=
  (List.range n).foldl (fun acc _ => .binary .add acc (.numeral 1)) (.numeral 0)

private def rightChain (n : Nat) : Chain :=
  (List.range n).foldl (fun acc _ => .binary .add (.numeral 1) acc) (.numeral 0)

/-- Takes the time it is measured from, so the rendering cannot be computed before it. -/
@[noinline] private def rendered (chain : Nat → Chain) (n : Nat) (_after : Nat) : Nat :=
  (chain n).parenthesized.utf8ByteSize

#guard (leftChain 2).parenthesized == "((0 + 1) + 1)"
#guard (rightChain 2).parenthesized == "(1 + (1 + 0))"

#eval linearIn "left-deep rendering" (rendered leftChain) (6 * · + 1) 16384
#eval linearIn "right-deep rendering" (rendered rightChain) (6 * · + 1) 16384

/- The pre-change renderer is the byte-for-byte reference on generated formulas and patterns. -/
namespace ArtaReader

private def Endpoint.referencePrint : Endpoint Γ → String
  | .coordinate i => (Γ.get i.val).name.toString
  | .numeral n => toString n
  | .add a b => s!"({a.referencePrint} + {b.referencePrint})"
  | .sub a b => s!"({a.referencePrint} - {b.referencePrint})"
  | .mul a b => s!"({a.referencePrint} ⋅ {b.referencePrint})"

private def Pattern.referenceRender (pattern : Pattern) (f : Fin pattern.arity → String) (binder : String := "") : String := Id.run do
  let args := (List.finRange pattern.arity).map f
  match pattern with
  | .big symbol .collection => return s!"({symbol}[{binder} ← {args[0]!}] {args[1]!})"
  | .big symbol .interval => return s!"({symbol}[{binder} ← {args[0]!}:{args[1]!}] {args[2]!})"
  | .pieces ps =>
    let mut text := ""
    let mut ordinal := 0
    let mut previous := TokenRole.word
    for p in ps do
      let (s, role) := match p with
        | .field _ => (args[ordinal]?.getD "", TokenRole.word)
        | .literal s r => (s, r)
      if !text.isEmpty && previous != .opening && role != .closing && role != .separator &&
          role != .trailing && role != .superscript then text := text ++ " "
      text := text ++ s
      if p.isField then ordinal := ordinal+1
      previous := role
    if ps.head?.any (fun | .literal _ .opening => true | _ => false) && previous == .closing then return text
    return "(" ++ text ++ ")"

mutual
private def Formula.referenceText : Formula lib table Γ → String
  | .var i => (Γ.get i.val).name.getString!
  | .finVal i => s!"{(Γ.get i.val).name.getString!}.val"
  | .global _ spelling => spelling.spelling
  | .typeStar _ => "Type*"
  | .numeral n => toString n
  | .ellipsis pre a b => "(" ++ String.intercalate " + " (pre.referenceText ++ [a.referenceText]) ++
      " + ⋯ + " ++ b.referenceText ++ ")"
  | .arrow a b => s!"({a.referenceText} → {b.referenceText})"
  | .compound spelling _ _ => "(" ++ spelling ++ ")"
  | .range a b => "{" ++ (a.endpoint.toOption.map Endpoint.referencePrint).getD a.referenceText ++ ", …, " ++ (b.endpoint.toOption.map Endpoint.referencePrint).getD b.referenceText ++ "}"
  | .select ref a => s!"({(Γ.get ref.val.val).name} {a.referenceText})"
  | .explicitList items => "[" ++ String.intercalate ", " items.referenceText ++ "]"
  | .segmentList pieces => "(the list " ++ String.intercalate ", " pieces.referenceText ++ ")"
  | .conjunctionList a rest => "(the following hold: " ++ String.intercalate "; " (a.referenceText :: rest.referenceText) ++ ")"
  | .pair a b => s!"({a.referenceText}, {b.referenceText})"
  | .bounded op n a b body => "(" ++ op.token ++ "_{" ++ n.spelling ++ "=" ++
      (a.endpoint.toOption.map Endpoint.referencePrint).getD a.referenceText ++ "}^{" ++ (b.endpoint.toOption.map Endpoint.referencePrint).getD b.referenceText ++ "} " ++ body.referenceText ++ ")"
  | .app f a => s!"({f.referenceText} {a.referenceText})"
  | .binary op a b => s!"({a.referenceText} {op.token} {b.referenceText})"
  | .generator _ _ sym k _ f n b =>
    let header := String.intercalate ":" ((List.finRange k.count).map fun j => (f j).referenceText)
    s!"({sym}[{n} ← {header}] {b.referenceText})"
  | .book i _ _ f => (table.rows.get i).pattern.referenceRender (fun j => (f j).referenceText)
  | .call f a n args => f.referenceText ++ "(" ++ String.intercalate ", "
      (a.referenceText :: (List.finRange n).map fun j => (args j).referenceText) ++ ")"
  | .unary .square a => s!"({a.referenceText}²)"
  | .unary .inverse a => s!"({a.referenceText}⁻¹)"
  | .unary .norm a => s!"‖{a.referenceText}‖"
  | .unary .constructor a => s!"⟨{a.referenceText}⟩"
  | .unary .sqrt a => s!"(√ {a.referenceText})"
  | .unary .negative a => s!"(-{a.referenceText})"
  | .unary .negation a => s!"(¬ {a.referenceText})"
  | .ascribe a b => s!"({a.referenceText} : {b.referenceText})"
  | .bind k n ns t source b => binding k (n :: ns) ((if source == .membership then " ∈ " else " : ") ++ t.referenceText) b.referenceText
  | .bindInferred k n ns b => binding k (n :: ns) "" b.referenceText
  | .big op n b => s!"({op.token} {n}, {b.referenceText})"
  | .bigOver op n kind d b => s!"({op.token} {n} {kind.token} {d.referenceText}, {b.referenceText})"
where
  binding (k : Binding) (ns : List Ident) (dom body : String) : String :=
    let left := match k with | .all => "∀" | .exists_ => "∃" | .lambda => "fun"
    let sep := if k == .lambda then " ↦" else ","
    s!"({left} {String.intercalate " " (ns.map ArtaEngine.Core.Ident.spelling)}{dom}{sep} {body})"


private def Entries.referenceText : Entries lib table Γ → List String
  | .nil => []
  | .cons x xs => x.referenceText :: xs.referenceText

private def Segments.referenceText : Segments lib table Γ → List String
  | .last pre a b => pre.referenceText ++ [a.referenceText, "…", b.referenceText]
  | .cons pre a b rest => pre.referenceText ++ [a.referenceText, "…", b.referenceText] ++ rest.referenceText
end

end ArtaReader

private def renderParity : FormulaRead Bool := do
  let Γ : Binders := [{name := `v, rangeFamily := true}, {name := `x}]
  let v : DataRef Γ := ⟨0, by decide⟩
  let family : ListRef Γ := ⟨v, by decide⟩
  let name ← Lexicon.check .binder "i"
  let another ← Lexicon.check .binder "j"
  let nat := (← parseReading {} Γ "ℕ" .empty).formula
  for n in [:5] do
    let x : Formula (Library.atScope {}) .empty Γ := .numeral n
    let variable_ := Formula.var (lib := Library.atScope {}) (table := .empty) v
    let arithmetic := Formula.binary .add variable_ (.ascribe x nat)
    let pre : Entries _ _ Γ := (List.range n).foldr (fun i rest => .cons (.numeral i) rest) .nil
    let segment := Segments.last pre x arithmetic
    let forms := [variable_, .finVal v, nat, .typeStar n, x, .range arithmetic (.app x x),
      .ellipsis pre arithmetic x, .select family x, .explicitList pre, .segmentList segment,
      .segmentList (.cons pre x arithmetic segment), .conjunctionList x pre, .pair x x, .arrow x (.numeral n),
      .compound "a₁v₁" x x, .bounded .sum name arithmetic x (.numeral n), .app variable_ x,
      .ascribe x nat, .call variable_ x n (fun i => .numeral i.val), .big .product name (.numeral n),
      .bigOver .sum name .members x (.numeral n), .bigOver .product name .typed nat (.numeral n)]
    let binders := [Binding.all, .exists_, .lambda].flatMap fun kind =>
      [Formula.bindInferred kind name [another] (.numeral n),
       .bind kind name [] nat (.typed false) (.numeral n), .bind kind name [another] x .membership (.numeral n)]
    let unary := [UnaryOp.norm, .sqrt, .negation, .constructor, .negative, .square, .inverse].map (Formula.unary · x)
    let binary := hostInfix.map (Formula.binary · arithmetic x)
    unless (forms ++ binders ++ unary ++ binary).all (fun f => f.parenthesized == f.referenceText) do return false
  -- Get the scoped references and arities of book formulas from the parser.
  for (pat, group, text) in [
      (Pattern.pieces [.field .term, .literal "◇" .binary, .field .term], Group.fixed .addition, "x ◇ x"),
      (.big "⊕" .collection, .fixed .generator, "⊕[i ← x] i"),
      (.big "⊕" .interval, .fixed .generator, "⊕[i ← x:x] i")] do
    let row : BookRow := ⟨`Book.exampleOp, pat, group, .priorField 0 (List.finRange pat.arity)⟩
    let table ← BookTable.empty.declare row default [] []
    let f := (← parseReading {} Γ text table).formula
    unless f.parenthesized == f.referenceText do return false
  return true

#guard (FormulaRead.result renderParity).toOption == some true

#guard Id.run do
  let roles := [TokenRole.word, .superscript, .opening, .closing, .separator, .leading, .binary, .trailing]
  for a in roles do
    for b in roles do
      for literal in ["", "α"] do
        for operand in ["", "λx"] do
          let p := Pattern.pieces [.literal literal a, .field .term, .literal literal b]
          let rendered := p.renderInto "prefix" (fun _ out => out ++ operand)
          unless rendered == "prefix" ++ p.referenceRender (fun _ => operand) do return false
  return true

/-! ## Row 91: `RowSource.attachments` reads each line once -/

private def anchors (n : Nat) : String :=
  String.join <| (List.range n).map fun i => s!"at [\"Book\"] [\"d{i}\"] \{\nterm x\n}\n"

private def continued (n : Nat) : String :=
  "at [\"Book\"] [\"d\"] {\nterm x\n" ++ String.join (List.replicate n (String.ofList (List.replicate 200 'y') ++ "\n")) ++ "}\n"

@[noinline] private def attached (source : Nat → String) (n : Nat) (_after : Nat) : Nat :=
  match RowSource.attachments (source n) with
  | .ok groups => groups.length + (groups.map (·.lines.length)).sum
  | .error _ => 0

#guard (RowSource.attachments (anchors 2)).toOption.map (·.length) == some 2
#guard (RowSource.attachments (continued 2)).toOption.map (·.map (·.lines.length)) == some [1]

#eval linearIn "attachment anchors" (attached anchors) (2 * ·) 2048
/- A pin, not a red-first control: continuation lines were already linear at 69d06270d (4, 11, 46 and
176 ms for 1,024 to 65,536 lines), because the item being extended is uniquely held and so appended in
place. The second half of row 91 did not reproduce. -/
#eval linearIn "attachment continuation lines" (attached continued) (fun _ => 2) 4096

/-- The manifest is generated from its ordered groups. Reusing a declaration in another
chapter is valid. The reader diagnoses the first repeated complete anchor. -/
private def attachmentModel (n : Nat) (repeatAt : Option Nat) : Bool := Id.run do
  let keys := (List.range n).map fun i => (s!"Chapter{i % 3}", s!"decl{i / 3}")
  let all := keys ++ (repeatAt.bind (keys[·]?)).toList
  let input := String.join <| all.map fun (c, d) =>
    s!"at [\"{c}\"] [\"{d}\"] \{\nterm x\nmore\nterm y\n}\n"
  match RowSource.attachments input, repeatAt.bind (keys[·]?) with
  | .ok groups, none =>
    return groups.map (fun g => (g.anchor.chapter, g.anchor.declaration, g.lines)) ==
      keys.map (fun (c, d) => (Name.mkSimple c, Name.mkSimple d, ["term x more", "term y"]))
  | .error why, some (_, d) => return why == s!"duplicate anchor {d}"
  | _, _ => return false

#guard (List.range 16).all fun n => (none :: (List.range n).map some).all (attachmentModel n)

/-! ## Row 102: Meet's unification and pair scan are charged -/

private def gSigs : Signatures :=
  let type := Expr.sort (.succ .zero)
  let nat := Expr.const `Nat []
  let closed := fun e => (Search.evaluate (ClosedExpr.fromWire e)).toOption.get!
  ({} : Signatures).insert `g {type := closed (.forallE `a type (.forallE `b type type .default) .default), levels := []}
    |>.insert `a {type := closed type, levels := []}
    |>.insert `Nat {type := closed type, levels := []}
    |>.insert `Fin {type := closed (.forallE `n nat type .default), levels := []}

/-- `n + 1` variables of type `Type`, `x₀` oldest; `g : Type → Type → Type`, `a : Type`, `Nat` and
`Fin` are in scope. -/
private def typeVars : Nat → Read ((Γ : Binders) × Context Γ)
  | 0 => return ⟨_, ← (Context.empty gSigs).bind `x0 (.sort (.succ .zero))⟩
  | n + 1 => do
    let ⟨_, c⟩ ← typeVars n
    return ⟨_, ← c.bind (Name.mkSimple s!"x{n + 1}") (.sort (.succ .zero))⟩

@[noinline] private def oldestDefined (c : Context Γ) (i : Var Γ) (_after : Nat) :=
  c.isDefined i

#eval show IO Unit from do
  let .ok ⟨Γ, c⟩ := typeVars 199 | throw <| IO.userError "bad telescope"
  if h : 199 < Γ.length then
    let before ← IO.getNumHeartbeats
    let defined ← force (oldestDefined c ⟨199, h⟩ before)
    let used := (← IO.getNumHeartbeats) - before
    IO.println s!"Oldest definedness: {used} heartbeats"
    unless !defined && used ≤ 500 do throw <| IO.userError "definedness weakened the declaration"
  else throw <| IO.userError "short telescope"

/-- `xᵢ` among `n + 1` variables, where `x₀` is the oldest. -/
private def xvar {Γ : Binders} (i : Nat) : Term Γ :=
  if h : Γ.length - 1 - i < Γ.length then .var ⟨Γ.length - 1 - i, h⟩ else .sort .zero

private def gApp (x : Term Γ) : Term Γ := .app (.app (.const `g []) x) x

private def head (c : Context Γ) (cls : Name) (inputs : List (Term Γ)) : Check (Meet.Head Γ) := do
  return ⟨c, ← (Key.prepare c {} [] cls [] inputs >>= KeyPlan.unchanged).mapError .refused, []⟩

/-- Robinson's doubling pair: unifying `x₀ … xₙ₋₁ x₁ … xₙ` with `x₀ … xₙ₋₁ (g x₀ x₀) … (g xₙ₋₁ xₙ₋₁)`
binds `xₖ` to a tree of size 2^k. Takes the time it is measured from, so it runs after that. -/
@[noinline] private def overlapOf (n : Nat) (_after : Nat) : Check Meet.Intersection := do
  let ⟨_, left⟩ ← (typeVars n).mapError .refused
  let ⟨_, right⟩ ← (typeVars n).mapError .refused
  let a ← head left `C ((List.range n).map xvar ++ (List.range n).map (xvar ·.succ))
  let b ← head right `C ((List.range n).map xvar ++ (List.range n).map (gApp ∘ xvar))
  Meet.intersection a b

private def kindName : Meet.Intersection → String
  | .disjoint => "disjoint"
  | .equivalent => "equivalent"
  | .leftInstance => "leftInstance"
  | .rightInstance => "rightInstance"
  | .meet _ => "meet"

private def describe : Check Meet.Intersection → String
  | .ok (.meet _) => "a meet"
  | .ok other => kindName other
  | .error (.refused why) => s!"refused: {why}"
  | .error (.noVerdict why) => s!"no verdict: {why}"

-- A repeated reference to the oldest parameter must not weaken its type
-- through 200 entries for every occurrence. Measure only intersection.
@[noinline] private def repeatedHead (h : Meet.Head Γ) (fuel : Nat) (_after : Nat) :=
  Meet.intersection h h fuel

#eval show IO Unit from do
  let .ok ⟨_, c⟩ := typeVars 199 | throw <| IO.userError "bad telescope"
  let .ok h := head c `C (List.replicate 50 (xvar 0)) | throw <| IO.userError "bad head"
  let before ← IO.getNumHeartbeats
  let result ← force (repeatedHead h 4650 before)
  let used := (← IO.getNumHeartbeats) - before
  IO.println s!"Repeated oldest parameter: {describe result}, {used} heartbeats"
  unless result.toOption == some .equivalent && used ≤ 50000 do
    throw <| IO.userError "repeated parameter lookup exceeded its bound"
  -- The tree work costs 4,250, plus one pass over each 200-entry telescope.
  unless describe (repeatedHead h 4649 before) == "no verdict: instance-head overlap check exhausted its allowance" do
    throw <| IO.userError "telescope entries did not spend the overlap allowance"

-- The term binder shifts both free indices, but is not itself a telescope entry.
private def underHeadBinder (older : Bool) : String := describe do
  let ty := Term.sort (.succ .zero)
  let c := (Context.empty gSigs).underBinder {name := `d} ty .default (some (.const `a [], false))
  let c := c.underBinder {name := `x} (.sort (.succ .zero)) .default
  let h ← head c `C [.forallE {name := `i} (.const `Nat []) (.var (if older then 2 else 1)) .default]
  Meet.intersection h h

#guard underHeadBinder true == "no verdict: instance head refers to a telescope definition"
#guard underHeadBinder false == "equivalent"

#guard describe (overlapOf 2 0) == "a meet"

#eval show IO Unit from do
  let before ← IO.getNumHeartbeats
  let result ← force (overlapOf 17 before)
  let used := (← IO.getNumHeartbeats) - before
  IO.println s!"Meet control used {used} heartbeats"
  match result with
  | .error (.noVerdict "instance-head overlap check exhausted its allowance") =>
    unless used ≤ 4486426 do
      throw <| IO.userError s!"the doubling pair at 17 took {used} heartbeats before its allowance ran out"
  | other =>
    throw <| IO.userError s!"the doubling pair at 17 did not exhaust its allowance: {describe other} after {used} heartbeats"

/-- A balanced tree of `g` applications over `a`, with `2^d - 1` applications. -/
private def gTree : Nat → Term Γ
  | 0 => .const `a []
  | d + 1 => .app (.app (.const `g []) (gTree d)) (gTree d)

/-- Unifying `x … x` (`k` copies) with `T y … y`, where `T` is `gTree d`, puts `T` at each `x`, so the
next round walks `k` copies of `T`: work in the product of the two heads' sizes. -/
@[noinline] private def spreadOf (k d : Nat) (_after : Nat) : Check Meet.Intersection := do
  let ⟨_, left⟩ ← (typeVars 0).mapError .refused
  let ⟨_, right⟩ ← (typeVars 0).mapError .refused
  let a ← head left `C (List.replicate k (xvar 0))
  let b ← head right `C (gTree d :: List.replicate (k - 1) (xvar 0))
  Meet.intersection a b

#eval show IO Unit from do
  let before ← IO.getNumHeartbeats
  let result ← force (spreadOf 1024 10 before)
  let used := (← IO.getNumHeartbeats) - before
  IO.println s!"Meet control used {used} heartbeats"
  match result with
  | .error (.noVerdict "instance-head overlap check exhausted its allowance") =>
    unless used ≤ 7513388 do
      throw <| IO.userError s!"1,024 copies of a 1,023-application tree took {used} heartbeats before its allowance ran out"
  | other =>
    throw <| IO.userError s!"1,024 copies of a 1,023-application tree did not exhaust the allowance: {describe other} after {used} heartbeats"

/-! The small heads pin the five classifications, the order of the overlap list and the first
error from the pair scan at 69d06270d. -/

private def one (cls : Name) (inputs : {Γ : Binders} → Context Γ → List (Term Γ)) : Check Meet.Declaration := do
  let ⟨_, c⟩ ← (typeVars 0).mapError .refused
  return ⟨cls, _, ← head c cls (inputs c)⟩

private def A : Term Γ := .const `a []
private def dependent : Term Γ := .forallE {name := `i} (.const `Nat []) (.app (.const `Fin []) (.var 0)) .default
private def letHead : Term Γ := .letE {name := `t} (.sort (.succ .zero)) (.const `a []) (.var 0) false

private def classify (xs ys : {Γ : Binders} → Context Γ → List (Term Γ)) : String :=
  describe do
    let l ← one `C xs
    let r ← one `C ys
    Meet.intersection l.head r.head

#guard classify (fun _ => [A, xvar 0]) (fun _ => [xvar 0, gApp A]) == "a meet"
#guard classify (fun _ => [A, gApp A]) (fun _ => [xvar 0, gApp A]) == "leftInstance"
#guard classify (fun _ => [A, xvar 0]) (fun _ => [A, gApp A]) == "rightInstance"
#guard classify (fun _ => [xvar 0, xvar 0]) (fun _ => [A, gApp A]) == "disjoint"
#guard classify (fun _ => [xvar 0, A]) (fun _ => [xvar 0, A]) == "equivalent"

private def scan (heads : List (Name × ({Γ : Binders} → Context Γ → List (Term Γ)))) : String :=
  match heads.zipIdx.mapM (fun ((cls, inputs), i) => do
    let d ← one cls inputs
    return {d with owner := Name.mkSimple s!"d{i}"}) >>= (Meet.overlaps ·) with
  | .ok found => String.intercalate ", " (found.map fun o => s!"{o.left}/{o.right} {kindName o.kind}")
  | .error (.refused why) => s!"refused: {why}"
  | .error (.noVerdict why) => s!"no verdict: {why}"

-- A lone head is never paired, so its tree is not built.
#guard scan [(`C, fun _ => [letHead])] == ""
-- Heads of different classes are disjoint, but a dependent family stops the scan.
#guard scan [(`C, fun _ => [A]), (`D, fun _ => [dependent])] ==
  "no verdict: dependent coordinate-family overlap requires the shared instance matcher"
-- The first pair reaches the dependent family before the third head's local definition.
#guard scan [(`C, fun _ => [A]), (`D, fun _ => [dependent]), (`E, fun _ => [letHead])] ==
  "no verdict: dependent coordinate-family overlap requires the shared instance matcher"
#guard scan [(`C, fun _ => [A]), (`D, fun _ => [letHead]), (`E, fun _ => [dependent])] ==
  "no verdict: instance head contains a local definition"
#guard scan [(`C, fun _ => [A, xvar 0]), (`D, fun _ => [A]), (`C, fun _ => [xvar 0, gApp A])] == "d0/d2 meet"

#guard scan ([`A, `B, `A, `A, `B].map (fun cls => (cls, fun _ => [A]))) ==
  "d0/d2 equivalent, d0/d3 equivalent, d1/d4 equivalent, d2/d3 equivalent"

#guard (Meet.overlaps [] 0).toOption.map List.length == some 0

#guard describe (do
  let a ← one `C (fun _ => [A])
  Meet.intersection a.head a.head 1) == "no verdict: instance-head overlap check exhausted its allowance"

/-- One declaration per class, so no two can overlap. -/
private def singletons (n : Nat) : Check (List Meet.Declaration) := do
  let ⟨_, c⟩ ← (typeVars 0).mapError .refused
  (List.range n).mapM fun i => do
    let cls := Name.mkSimple s!"C{i}"
    return ⟨cls, _, ← head c cls [xvar 0]⟩

@[noinline] private def scanned (n : Nat) (_after : Nat) : Nat :=
  match singletons n >>= Meet.overlaps with
  | .ok found => found.length
  | .error _ => n + 1

#eval show IO Unit from do
  let count := fun (n : Nat) => do
    let before ← IO.getNumHeartbeats
    let found ← force (scanned n before)
    unless found == 0 do throw <| IO.userError s!"{n} one-declaration classes: overlap scan answered {found}"
    return (← IO.getNumHeartbeats) - before
  discard <| count 4
  let small ← count 64
  let large ← count 256
  IO.println s!"Singleton classes: {small} heartbeats at 64, {large} at 256"
  unless large ≤ 6 * small do
    throw <| IO.userError s!"256 declarations took {large} heartbeats, more than 6 times {small} at 64"

/-! ## Row 99: the driver bounds the headings before it looks for the kernel -/

/-- What `ReaderInput.check` says about `headings`. Here `IO.appDir` holds no `arta-kernel`,
so a run that gets past decoding fails when it looks for one. -/
private def checkedHeadings (headings : String) : IO String :=
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "headings.json") headings
    IO.FS.writeFile (dir / "challenge.ndjson") ""
    try
      match ← ReaderInput.check (dir / "headings.json") (dir / "challenge.ndjson") (dir / "proof") none none with
      | .noVerdict why => return s!"no verdict: {why}"
      | .refused why => return s!"refused: {why}"
      | .checked _ => return "checked"
    catch e => return s!"error: {e}"

#eval show IO Unit from do
  let deep := String.join (List.replicate 20 "[") ++ String.join (List.replicate 20 "]")
  let long := "[" ++ String.ofList (List.replicate 300 '7') ++ "]"
  let expected := "error: headings exceed the input limits: nesting over 16, a numeral over 256 digits, or an exponent magnitude over 256"
  for (what, text) in [("20 nested arrays", deep), ("a 300-digit numeral", long), ("exponent 257", "[1e257]")] do
    let said ← checkedHeadings text
    unless said == expected do throw <| IO.userError s!"headings with {what}: expected {expected}, got {said}"
  for text in ["[]", String.join (List.replicate 16 "[") ++ String.join (List.replicate 16 "]"),
      "[" ++ String.ofList (List.replicate 256 '7') ++ "]", "[1e256]"] do
    let said ← checkedHeadings text
    unless said.startsWith "error" && said.contains "arta-kernel" do
      throw <| IO.userError s!"well-formed headings should reach the kernel lookup, got {said}"
  for text in ["{", "{}"] do
    let .error expected := Json.parse text >>= Json.getArr? | throw <| IO.userError "bad headings fixture"
    unless (← checkedHeadings text) == s!"error: {expected}" do
      throw <| IO.userError s!"headings syntax or array diagnostic changed for {text}"
