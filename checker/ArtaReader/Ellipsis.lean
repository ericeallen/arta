import ArtaReader.WordFormulas
import Lean.Elab.Tactic.Omega

/-!
# Finite families and sums written with ellipses

The syntax retains the written endpoints. Elaboration abstracts one natural-number index
variable, checks any leading terms with a closed normalization vocabulary, and constructs
ordinary `Fin` families. No new representation or sentence rule is introduced.
-/

namespace Arta.Ellipsis

open Lean Meta Elab Term

declare_syntax_cat arta_ellipsis_segment

/-- One inclusive segment, with optional checked leading terms. Its last item ends before what is
said of the list (`StopSlot.listItem`). -/
syntax (name := segment) (atomic(term ","))+ "…" "," Arta.listItemTerm :
  arta_ellipsis_segment

/-- A finite family; successive segments are concatenated in written order. The list ends at the
first comma that begins a sentence's next clause (`listComma`). -/
syntax (name := family) &"the" &"list" sepBy1(arta_ellipsis_segment, ", ", Arta.listComma) :
  arta_word_formula

/-- An inclusive finite sum. Addition within an endpoint is parenthesized. -/
syntax:65 (name := sum) term:65 " + " "⋯" " + " term:66 : term

/-- Internal syntax only: a natural position, checked against an expected `Fin` bound. -/
declare_syntax_cat arta_ellipsis_internal
syntax (name := indexTerm) &"index" term : arta_ellipsis_internal

private partial def unparen (s : Syntax) : Syntax :=
  if s.isOfKind ``Lean.Parser.Term.paren then unparen s[1] else s

/-- Source positions do not affect the comparison; parentheses merely group. -/
private partial def same (a b : Syntax) : Bool :=
  let a := unparen a
  let b := unparen b
  match a, b with
  | .ident _ _ x _, .ident _ _ y _ => x == y
  | .atom _ x, .atom _ y => x == y
  | .node _ k xs, .node _ l ys =>
    k == l && xs.size == ys.size && (xs.zip ys).all (fun (x, y) => same x y)
  | .missing, .missing => true
  | _, _ => false

private abbrev Path := List Nat

/-- All minimal differences. Different constructors count as one differing subterm. -/
private partial def differences (a b : Syntax) (path : Path := []) : Array (Path × Syntax × Syntax) :=
  let a := unparen a
  let b := unparen b
  if same a b then #[] else
  if a.getNumArgs > 0 && a.getKind != `num &&
      a.getKind == b.getKind && a.getNumArgs == b.getNumArgs then
    (Array.range a.getNumArgs).flatMap fun i => differences a[i] b[i] (path ++ [i])
  else #[(path, a, b)]

/-- First-order anti-unification shares a variable precisely for equal ordered pairs. -/
private def differenceClasses (diffs : Array (Path × Syntax × Syntax)) :
    Array (Array Path × Syntax × Syntax) :=
  diffs.foldl (init := #[]) fun classes (path, a, b) =>
    match classes.findIdx? (fun (_, x, y) => same a x && same b y) with
    | some i => classes.modify i fun (paths, x, y) => (paths.push path, x, y)
    | none => classes.push (#[path], a, b)

private partial def replaceAt (s : Syntax) (path : Path) (replacement : Syntax) : Syntax :=
  let s := unparen s
  match path with
  | [] => replacement
  | i :: rest => s.setArg i (replaceAt s[i] rest replacement)

private def replacePaths (s : Syntax) (paths : Array Path) (replacement : Syntax) : Syntax :=
  paths.foldl (fun term path => replaceAt term path replacement) s

private partial def names (s : Syntax) : Array Name :=
  let s := unparen s
  if s.isIdent then #[s.getId] else s.getArgs.flatMap names

private partial def hasNumeral (s : Syntax) : Bool :=
  s.getKind == `num || s.getArgs.any hasNumeral

private def natural (s : Syntax) : TermElabM Expr := do
  -- Only synthesize this index's obligations. A surrounding sum's `Fintype`
  -- instance may depend on the family whose domain we are still constructing.
  let value ← try withSynthesize <| elabTermEnsuringType s (mkConst ``Nat)
    catch ex => throwErrorAt s "ellipsis index must be a natural number ({ex.toMessageData})"
  let value ← instantiateMVars value
  if value.hasExprMVar then throwErrorAt s "the ellipsis index is not determined"
  return value

private def natural? (s : Syntax) : TermElabM Bool := do
  let saved ← saveState
  let yes ← try withoutErrToSorry do let _ ← natural s; pure true catch _ => pure false
  saved.restore
  return yes

/-- Maximal proper natural subterms mentioning a bound name absent from the leading terms. -/
private partial def boundPositions (s : Syntax) (fresh : Array Name) (path : Path := []) :
    TermElabM (Array Path) := do
  let s := unparen s
  if !path.isEmpty && ((names s).any fresh.contains || (fresh.isEmpty && hasNumeral s)) && (← natural? s) then return #[path]
  let mut positions := #[]
  for i in [:s.getNumArgs] do
    positions := positions ++ (← boundPositions s[i] fresh (path ++ [i]))
  return positions

private partial def atPath (s : Syntax) : Path → Syntax
  | [] => unparen s
  | i :: rest => atPath (unparen s)[i] rest

/-- This is the complete algebraic normalization vocabulary; the ambient simp set is unused. -/
def leadingFacts : Array Name :=
  #[`pow_zero, `pow_one, `one_mul, `mul_one, `zero_add, `add_zero, `one_smul,
    `Function.iterate_zero_apply, `Function.iterate_one_apply]

private def normalized (e hypothesis : Expr) : TermElabM Expr := do
  let mut facts : SimpTheorems := {}
  for name in leadingFacts do
    if (← getEnv).contains name then facts ← facts.addConst name
  facts ← facts.add (.fvar hypothesis.fvarId!) #[] hypothesis
  let ctx ← Simp.mkContext (simpTheorems := #[facts]) (congrTheorems := {})
  return (← Meta.simp e ctx).1.expr

private def checkLeading (written general : Syntax) (elementType? : Option Expr)
    (position length : Expr) : TermElabM Unit := withoutErrToSorry do
  let condition ← mkAppM ``LT.lt #[position, length]
  withLocalDeclD (← mkFreshUserName `inRange) condition fun hypothesis => do
    let expected ← withSynthesize <| elabTerm general elementType?
    let actual ← withSynthesize <| elabTermEnsuringType written (← inferType expected)
    if ← isDefEq (← normalized (← instantiateMVars actual) hypothesis)
        (← normalized (← instantiateMVars expected) hypothesis) then return
    -- The conditional check is vacuous outside the list. Pass only this condition
    -- to arithmetic: an ambient equality (or even False) cannot justify a term.
    let vacuous ← withoutModifyingState do
      try
        let goal ← mkFreshExprMVar (mkConst ``False)
        Lean.Elab.Tactic.Omega.omega [hypothesis] goal.mvarId!
        pure true
      catch _ => pure false
    unless vacuous do
      throwErrorAt written "ellipsis leading term `{written}` does not equal the general term \
        {← instantiateMVars expected} under {condition} by the fixed normalization"

/-- The integer reading has a closed grammar. In particular, an opaque natural
function is not silently cast when it could hide truncated subtraction. -/
private partial def integerEndpoint (s : Syntax) : TermElabM Expr := do
  let s := unparen s
  match s with
  | `(($a : $_)) =>
    let _ ← natural s
    integerEndpoint a
  | `($a + $b) => mkAppM ``HAdd.hAdd #[← integerEndpoint a, ← integerEndpoint b]
  | `($a - $b) => mkAppM ``HSub.hSub #[← integerEndpoint a, ← integerEndpoint b]
  | `($a * $b) | `($a ⋅ $b) => mkAppM ``HMul.hMul #[← integerEndpoint a, ← integerEndpoint b]
  | _ =>
    if s.isIdent || s.getKind == `num then
      mkAppM ``Int.ofNat #[← natural s]
    else
      throwErrorAt s "ellipsis endpoint `{s}` cannot be read at ℤ: use natural names, \
        numerals, parentheses, +, - or multiplication"

/-- `Int.toNat` is max with zero. Simplification preserves convenient natural
sizes such as m for 0, …, m - 1, including when no expected type supplies m. -/
private def rangeLength (first last : Expr) : TermElabM Expr := do
  let finish ← mkAppM ``HAdd.hAdd #[last, mkIntLit 1]
  let length ← mkAppM ``Int.toNat #[← mkAppM ``HSub.hSub #[finish, first]]
  let mut facts : SimpTheorems := {}
  for name in #[``Int.sub_add_cancel, ``Int.sub_zero, ``Int.add_zero,
      ``Int.zero_add, ``Int.toNat_sub, ``Int.ofNat_eq_natCast,
      ``Int.natCast_zero, ``Int.natCast_one, ``Int.toNat_natCast, ``Int.toNat_natCast_add_one] do
    facts ← facts.addConst name
  let ctx ← Simp.mkContext (simpTheorems := #[facts]) (congrTheorems := {})
  return (← Meta.simp length ctx).1.expr

private def arithmetic (p : Expr) (ref : Syntax) : TermElabM Expr := withoutErrToSorry do
  -- A surrounding binder may still be synthesizing an `OfNat` instance in its
  -- bound. Arithmetic reflection must see that instance before producing a proof.
  for v in ← getMVars p do discard <| Meta.synthPending v
  let p ← tryPostponeIfHasMVars (some p) "ellipsis range is not yet determined"
  try
    let proof ← withSynthesize <| elabTermEnsuringType (← `(by omega)) p
    return ← instantiateMVars proof
  catch ex => throwErrorAt ref "ellipsis range requires {p}; state the bound explicitly ({ex.toMessageData})"

@[term_elab indexTerm] def elabIndex : TermElab := fun stx expected? => do
  let value ← natural stx[1]
  if let some expected := expected? then
    let expected ← whnf expected
    if expected.isAppOfArity ``Fin 1 then
      let bound := expected.appArg!
      let proof ← arithmetic (← mkAppM ``LT.lt #[value, bound]) stx[1]
      return ← mkAppM ``Fin.mk #[value, proof]
  ensureHasType expected? value

private def indexed (s : Syntax) : Syntax := mkNode ``indexTerm #[mkAtom "index", s]

private def reduceNumeral (e : Expr) : MetaM Expr := do
  return (← getNatValue? (← whnf e)).map mkNatLit |>.getD e

private structure Reading where
  template : Syntax
  paths : Array Path
  first : Expr
  length : Expr

/-- Locate the unique index first, then check the leading values; never use their equality
to choose among competing positions. -/
private def readSegment (leading : Array Syntax) (last : Syntax)
    (elementType? : Option Expr) : TermElabM Reading := do
  let first := leading.back!
  let diffs := differenceClasses (differences first last)
  if diffs.isEmpty then
    throwErrorAt first "cannot read ellipsis from `{first}` to `{last}`: \
      0 differing pairs; write an explicit singleton instead"
  if diffs.size > 1 then
    let changed := MessageData.joinSep
      (diffs.toList.map fun (_, a, b) => m!"`{a}` versus `{b}`") "; "
    throwErrorAt first "cannot read ellipsis from `{first}` to `{last}`: \
      {diffs.size} differing pairs (exactly one is required). Differences: {changed}"
  let direct ← if diffs.size == 1 then
      let (paths, low, high) := diffs[0]!
      let wholeIndex := (unparen low).getKind == `num ||
        ((unparen low).isIdent && (unparen high).isIdent)
      if (leading.size == 1 || !(paths.contains []) || wholeIndex) &&
          (← natural? low) && (← natural? high) then pure (some (paths, low, high))
      else pure none
    else pure none
  let (paths, start, startInt, finishInt) ← match direct with
    | some (paths, low, high) => do
      let lowInt ← integerEndpoint low
      let highInt ← integerEndpoint high
      let low ← natural low
      let preceding := mkNatLit (leading.size - 1)
      if leading.size > 1 then
        let _ ← arithmetic (← mkAppM ``LE.le #[preceding, low]) first
      pure (paths, ← reduceNumeral (← mkAppM ``HSub.hSub #[low, preceding]),
        ← mkAppM ``HSub.hSub #[lowInt, ← mkAppM ``Int.ofNat #[preceding]], highInt)
    | none => do
      let seen := leading.flatMap names
      let fresh := (names last).filter (!seen.contains ·)
      let candidates ← boundPositions last fresh
      unless candidates.size == 1 do
        let changed := MessageData.joinSep
          (diffs.toList.map fun (_, a, b) => m!"`{a}` versus `{b}`") "; "
        throwErrorAt first "cannot read ellipsis from `{first}` to `{last}`: \
          {diffs.size} differing pairs; {candidates.size} possible bound-index positions \
          for checked leading terms (exactly one is required). Differences: {changed}"
      let path := candidates[0]!
      pure (#[path], mkNatLit 0, mkIntLit 0, ← integerEndpoint (atPath last path))
  let length ← rangeLength startInt finishInt
  -- A syntactically changed function name is not an index. A natural-valued whole
  -- endpoint is permitted only by the direct single-difference rule.
  for h : i in [:leading.size] do
    let value ← reduceNumeral (← mkAppM ``HAdd.hAdd #[start, mkNatLit i])
    let general := replacePaths last paths (indexed (← Term.exprToSyntax value))
    -- In matching endpoint structure, mark the written indices too. Otherwise
    -- a Fin numeral could wrap modulo its bound (or demand NeZero for an empty
    -- family) before the conditional range hypothesis can check it.
    let written := leading[i]
    let written ← if (differences written last).all (fun (path, _, _) => paths.contains path) then
        paths.foldlM (init := written) fun term path => do
          pure (replaceAt term path (indexed (atPath term path)))
      else pure written
    checkLeading written general elementType? (mkNatLit i) length
  return { template := last, paths, first := start, length }

private def elabSegment (leading : Array Syntax) (last : Syntax)
    (expected? : Option Expr := none) (elementType? : Option Expr := none) : TermElabM Expr := do
  let mut element? := elementType?
  let mut expectedSize? := none
  if let some expected := expected? then
    let expected ← whnf expected
    if let .forallE _ domain body _ := expected then
      let domain ← whnf domain
      if domain.isAppOfArity ``Fin 1 && !body.hasLooseBVars then
        expectedSize? := some domain.appArg!
        element? := some body
  let reading ← readSegment leading last element?
  let length := reading.length
  let size := expectedSize?.getD length
  unless ← isDefEq size length do
    let _ ← arithmetic (← mkEq size length) last
  withLocalDeclD (← mkFreshUserName `i) (mkApp (mkConst ``Fin) size) fun i => do
    let offset ← mkAppM ``Fin.val #[i]
    let offset ← if ← isDefEq reading.first (mkNatLit 0) then pure offset
      else mkAppM ``HAdd.hAdd #[reading.first, offset]
    let bodySyntax := replacePaths reading.template reading.paths (indexed (← Term.exprToSyntax offset))
    let body ← withSynthesize <| elabTerm bodySyntax element?
    mkLambdaFVars #[i] (← instantiateMVars body)

@[term_elab family] def elabFamily : TermElab := fun stx expected? => withoutErrToSorry do
  let segments := stx[2].getSepArgs
  let elementType? ← match expected? with
    | none => pure none
    | some expected => do
      let expected ← whnf expected
      if let .forallE _ _ body _ := expected then
        if !body.hasLooseBVars then pure (some body) else pure none
      else pure none
  let values ← segments.mapM fun s => elabSegment (s[0].getArgs.map (·[0])) s[3]
    (if segments.size == 1 then expected? else none) elementType?
  let mut result := values[0]!
  for value in values[1:] do
    unless (← getEnv).contains `Fin.append do
      throwErrorAt stx "concatenated lists need `import ArtaReader.Almanac.FiniteFamilies`"
    result ← mkAppM `Fin.append #[result, value]
  ensureHasType expected? result

private partial def sumLeading (s : Syntax) : Array Syntax :=
  match s with
  | `($a + $b) => sumLeading a.raw ++ #[b.raw]
  | _ => #[s]

@[term_elab sum] def elabSum : TermElab := fun stx expected? => withoutErrToSorry do
  let family ← elabSegment (sumLeading stx[0]) stx[4] (elementType? := expected?)
  let type ← inferType family
  let domain := type.bindingDomain!
  unless (← getEnv).contains `Finset.sum do
    throwErrorAt stx "ellipsis sums need `import ArtaReader.Almanac.FiniteFamilies`"
  let univ ← mkAppOptM `Finset.univ #[some domain, none]
  let result ← mkAppM `Finset.sum #[univ, family]
  if let some expected := expected? then
    unless ← isDefEq (← inferType result) expected do throwError "ellipsis sum has type {← inferType result}, expected {expected}"
  return result

end Arta.Ellipsis
