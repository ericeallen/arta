import ArtaReader.Certify.Certify

/-! What the certificate's filling costs on terms that share their subterms. A formula over nested
instances is a small graph whose tree is exponentially larger, so a pass that walks the tree exceeds
any limit. Budgets are in heartbeats, as `maxHeartbeats` counts them (a thousand small allocations
each), so they do not depend on the machine's speed.

The reference definitions below are the plain reading of two reports. The compiled ones must give
the same result, since a slot's `difference?` is printed. -/
open Lean hiding Term
open Elab Command
open ArtaSemantics (Term Skeleton)
open Arta.Certify.Slots (differenceText)

namespace Arta.Certify.SharedTermControls

/-- `act ()`, and the heartbeats it took. -/
private def spent {α : Type} (act : Unit → α) : IO (α × Nat) := do
  let before ← IO.getNumHeartbeats
  let value ← IO.lazyPure act
  return (value, ((← IO.getNumHeartbeats) - before) / 1000)

private def within {α : Type} (label : String) (budget : Nat) (act : Unit → α)
    (holds : α → Bool) : CommandElabM Unit := do
  let (value, used) ← spent act
  unless holds value do logError s!"{label}: wrong result"
  unless used ≤ budget do logError s!"{label}: {used} heartbeats, over its budget of {budget}"

/-! ## Terms -/

/-- `n` doublings of `leaf`: `n` objects more than `leaf`, and 2 ^ n times its tree. -/
private def doubled (leaf : Term) (n : Nat) : Term :=
  n.fold (fun _ _ t => .app t t) leaf

private def constant (name : Name) : Term := .ref (.const name)

/-- Twenty doublings: 21 objects, 2 ^ 21 - 1 nodes as a tree. -/
private def depth : Nat := 20

/-- The heartbeats each pass below may take on a term of `depth` doublings. Walking the tree takes
more than 1000. -/
private def budget : Nat := 20

/-- The heartbeats the text of one difference may take: what it shows of each side, whatever the
side's size. -/
private def textBudget : Nat := 100

run_cmd do
  within "folding no values" budget
    (fun _ => (doubled (constant `a) depth).foldValues []) (· == doubled (constant `a) depth)

run_cmd do
  within "folding a value that occurs" budget
    (fun _ => (doubled (constant `a) depth).foldValues [(7, constant `a), (3, constant `b)])
    (· == doubled (.ref (.fvar 7)) depth)

run_cmd do
  within "folding a value that does not occur" budget
    (fun _ => (doubled (constant `a) depth).foldValues [(7, constant `b)])
    (· == doubled (constant `a) depth)

run_cmd do
  within "the first difference of folded terms, equal" budget
    (fun _ => Slots.firstDifference ((doubled (constant `a) depth).foldValues [])
      ((doubled (constant `a) depth).foldValues [])) (·.isNone)

run_cmd do
  within "the first difference of folded terms, at their leaves" budget
    (fun _ => Slots.firstDifference ((doubled (constant `a) depth).foldValues [])
      ((doubled (constant `b) depth).foldValues [])) (· == some (constant `a, constant `b))

run_cmd do
  within "the text of a large difference" textBudget
    (fun _ => differenceText (.lam `x .sort (doubled (constant `a) 12),
      .lam `y .sort (doubled (constant `a) 12)))
    fun text => "ArtaSemantics.Term.lam `x (ArtaSemantics.Term.sort) (ArtaSemantics.Term.app".isPrefixOf text

run_cmd do
  within "whether a proof's claim refers to a constant" budget
    (fun _ => (Skeleton.closes (doubled (constant `a) depth) .sort .omitted).uses {} (.const `b)) (!·)

run_cmd do
  within "whether a term mentions a definition" budget
    (fun _ => (doubled (constant `a) depth).mentionsAny [] [`b]) (!·)

run_cmd do
  within "the hash a table of terms keys by" budget
    (fun _ => hash (doubled (constant `a) depth)) fun _ => true

/-- Reads `t` back as a kernel term of type `type` within `budget`. -/
private def readsBack (label : String) (budget : Nat) (t : Term) (type : Expr) :
    CommandElabM Unit := Command.liftTermElabM do
  let before ← IO.getNumHeartbeats
  let e ← Discharge.termIn {} {} t
  let used := ((← IO.getNumHeartbeats) - before) / 1000
  unless ← Meta.isDefEq (← Meta.inferType e) type do throwError "{label}: read back as another term"
  unless used ≤ budget do throwError "{label}: {used} heartbeats, over its budget of {budget}"

/-- Pairs of pairs of `Nat`, `n` deep: a type of 2 ^ n leaves. -/
private def pairsOf (n : Nat) : Term :=
  (List.range n).foldl (fun t _ => .app (.app (constant ``Prod) t) t) (constant ``Nat)

private def pairs : Term := pairsOf 18

run_cmd readsBack "a shared term" 100 pairs (.sort 1)

private def marked.{u} (_ : Type) (_ : Sort u) : Nat := 0

/- One function, applied to one large argument, at two universe levels, as `⨆ i ∈ s, f i` applies
`iSup`: its copies share their argument, not their levels. -/
private def markedAtTwoLevels (pairs : Term) : Term :=
  .app (.app (constant ``Nat.add) (.app (.app (constant ``marked) pairs) (constant ``True)))
    (.app (.app (constant ``marked) pairs) (constant ``Nat))

run_cmd readsBack "a function at two levels" 100 (markedAtTwoLevels pairs) (mkConst ``Nat)

private def countProps (l : List Prop) : Nat := l.length
private def countTypes (l : List Type) : Nat := l.length

/- A term whose equal subterms need different universe levels: `([] : List Prop)` and
`([] : List Type)` erase alike, and no one choice of levels checks at both. It is still read. -/
private def emptyAtTwoLevels : Term :=
  let empty : Term := .app (constant ``List.nil) .sort
  .app (.app (constant ``Nat.add) (.app (constant ``countProps) empty))
    (.app (constant ``countTypes) empty)

run_cmd readsBack "equal subterms at two levels" 100 emptyAtTwoLevels (mkConst ``Nat)

/-! ## The reports are unchanged -/

/-- Where two terms first differ, by its definition: no cost is saved. -/
private partial def referenceDifference (a b : Term) : Option (Term × Term) :=
  if a == b then none else
  let inner : List (Term × Term) := match a, b with
    | .app f x, .app g y => [(f, g), (x, y)]
    | .lam n t u, .lam m t' u' | .pi n t u, .pi m t' u' =>
      if n == m then [(t, t'), (u, u')] else []
    | .letE n t v u, .letE m t' v' u' => if n == m then [(t, t'), (v, v'), (u, u')] else []
    | .proj s i e, .proj s' i' e' => if s == s' && i == i' then [(e, e')] else []
    | _, _ => []
  match inner.findSome? fun (x, y) => referenceDifference x y with
  | some d => some d
  | none => some (a, b)

/-- The first 160 characters of a term's whole `repr`, on one line. -/
private def referenceCut (t : Term) : String :=
  let text := oneLineText (toString (repr t))
  if text.length > 160 then (text.take 160).toString ++ "…" else text

private def referenceText : Term × Term → String
  | (a, b) => s!"{referenceCut a} against {referenceCut b}"

/-- Names whose `repr` differs in shape: a plain one, one with spaces, a hygienic one. -/
private def names : Array Name :=
  #[`x, .str .anonymous "two  words", .anonymous,
    .num (.str (.str (.str .anonymous "x") "_@") "_hyg") 12]

/-- A term of at most `size` nodes, every constructor possible, from a seeded generator. -/
private def randomTerm : Nat → StateM StdGen Term
  | 0 => return .sort
  | size + 1 => do
    let pick (n : Nat) : StateM StdGen Nat := modifyGet fun g => randNat g 0 (n - 1)
    let name := names[← pick names.size]?.getD .anonymous
    match ← pick 14 with
    | 0 => return constant name
    | 1 => return .ref (.fvar (← pick 3))
    | 2 => return .bvar (← pick 3)
    | 3 => return .natLit (← pick 1000)
    | 4 => return .strLit "a  \"b\"\n\tc"
    | 5 => return .proj name (← pick 3) (← randomTerm size)
    | 6 => return .letE name (← randomTerm (size / 2)) (← randomTerm (size / 2)) (← randomTerm size)
    | 7 | 8 => return .lam name (← randomTerm (size / 2)) (← randomTerm size)
    | 9 | 10 => return .pi name (← randomTerm (size / 2)) (← randomTerm size)
    | _ => return .app (← randomTerm size) (← randomTerm (size / 2))

/-- `t` with a leaf or a binder's name changed at some places. -/
private partial def altered : Term → StateM StdGen Term
  | t => do
    let hit := (← modifyGet fun g => randNat g 0 11) == 0
    match t with
    | .app f a => return .app (← altered f) (← altered a)
    | .lam n t b => return .lam (if hit then `changed else n) (← altered t) (← altered b)
    | .pi n t b => return .pi (if hit then `changed else n) (← altered t) (← altered b)
    | .letE n t v b => return .letE n (← altered t) (← altered v) (← altered b)
    | .proj s i e => return .proj s (if hit then i + 1 else i) (← altered e)
    | leaf => return if hit then .bvar 9 else leaf

private partial def nodes : Term → Nat
  | .app a b | .lam _ a b | .pi _ a b => nodes a + nodes b + 1
  | .letE _ a b c => nodes a + nodes b + nodes c + 1
  | .proj _ _ e => nodes e + 1
  | _ => 1

run_cmd do
  let mut generator := mkStdGen 727
  let mut differing := 0
  let mut long := 0
  for i in [0:600] do
    let ((a, b), next) := (do
      let a ← randomTerm (i % 40)
      return (a, ← altered a) : StateM StdGen (Term × Term)).run generator
    generator := next
    if nodes a > 161 then long := long + 1
    unless differenceText (a, b) == referenceText (a, b) do
      throwError "the text of a difference changed: {differenceText (a, b)}\n{referenceText (a, b)}"
    let found := Slots.firstDifference a b
    unless found == referenceDifference a b do throwError "the first difference changed: {repr a}"
    if found.isSome then differing := differing + 1
  -- The sample reaches what it is meant to: terms that differ, and terms longer than the cut.
  unless differing ≥ 100 && long ≥ 5 do
    throwError "a weak sample: {differing} differing pairs, {long} long terms"

/-! ## A whole certificate

`twice` holds its argument's type, so eighteen of them are a type of 2 ^ 18 leaves in a term of a
few dozen objects. -/

private def twice {α : Type} (a : α) : α × α := (a, a)

elab "#certify_within " limit:num cmd:command : command => do
  elabCommand cmd
  let opts := (← getScope).opts
  modifyScope fun scope => { scope with opts := maxHeartbeats.set opts limit.getNat }
  try
    let reports ← Certificates.certifyCommand cmd
    unless reports.size == 1 && reports.all (·.stage == .checked) do
      logError m!"not certified within {limit.getNat} heartbeats: {reports.map (·.line)}"
  finally
    modifyScope fun scope => { scope with opts }

#certify_within 4000
Theorem shared_types
  Let n ∈ Nat
  Suppose twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice
    (twice (twice (twice (twice (twice (twice n))))))))))))))))) =
    twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice
    (twice (twice (twice (twice (twice (twice 0)))))))))))))))))
  Then twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice
    (twice (twice (twice (twice (twice (twice n))))))))))))))))) =
    twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice
    (twice (twice (twice (twice (twice (twice 0)))))))))))))))))
Proof
  Hence twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice
    (twice (twice (twice (twice (twice (twice n))))))))))))))))) =
    twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice
    (twice (twice (twice (twice (twice (twice 0)))))))))))))))))
    := ‹twice _ = twice _›

/-! ## Certificates pinned to 27e730e

Eight proofs, found by four reviews, in which a subterm of one erased term can take more than one
choice of universe levels, and only what the term around it, or its context, is compared with says
which. A reading that settles the subterm by itself first changes each of these outcomes. Each is
pinned to what 27e730e, which read the whole term as its tree, gives: the report, the witnesses of
the reasons and the claims. -/

/-- A certificate's outcome: its report, the witnesses of its reasons, and its conversion claims,
each the types of its context's entries and its two sides. -/
private structure Pinned where
  report : String
  reasons : List (List (List ArtaSemantics.ReasonWitness))
  conversions : List (List Term × Term × Term)
  deriving BEq

/-- The witnesses of a derivation's reasons, step by step. -/
private partial def reasonsOf : ArtaSemantics.Derivation → List (List (List ArtaSemantics.ReasonWitness))
  | .step _ _ reasons continuations => reasons :: continuations.flatMap reasonsOf

/-- The sides of a `conv` claim with the types of its context's entries; `none` for another claim. -/
private def conversionOf : ArtaSemantics.TrustedClaim → Option (List Term × Term × Term)
  | .conv Γ a b => some (Γ.map (·.type), a, b)
  | _ => none

private unsafe def evalPinnedImpl (stx : Syntax) : Elab.TermElabM Pinned :=
  Elab.Term.evalTerm Pinned (mkConst ``Pinned) stx

@[implemented_by evalPinnedImpl]
private opaque evalPinned (stx : Syntax) : Elab.TermElabM Pinned

/-- Certify the theorem of `cmd` within the default limit and require the pinned outcome. -/
elab "#certificate_is " expected:term " => " cmd:command : command => do
  elabCommand cmd
  let expected ← liftTermElabM (evalPinned expected)
  let some (id, block) := Validate.theoremBlockIn? (← getEnv) cmd | throwError "no theorem"
  let some name ← Validate.declarationName? id | throwError "no declaration"
  let some (.thmInfo info) := (← getEnv).find? name | throwError "no theorem {name}"
  withScope (fun scope => { scope with opts := maxHeartbeats.set scope.opts 200000 }) do
    let .ok assembled ← liftTermElabM <|
        Certificates.assemble name (Validate.statementSource (← getEnv) cmd id) block info.type info.value #[]
      | throwError m!"{name}: no certificate was assembled"
    let (verdict, candidate) ← liftTermElabM <| Certificates.verifyRefined assembled
    let some claims := ArtaSemantics.checkDerivation assembled.signature assembled.auxiliaries
        candidate.context candidate.goal candidate.text candidate.skeleton candidate.derivation
        (complete := true)
      | throwError m!"{name}: the checker refuses the candidate"
    let report := (verdict.line.dropPrefix s!"{name}: ").toString
    unless report == expected.report do
      logError m!"{name}: reported as\n{report}\nnot\n{expected.report}"
    unless reasonsOf candidate.derivation == expected.reasons do
      logError m!"{name}: the derivation's reasons changed"
    unless claims.map conversionOf == expected.conversions.map some do
      logError m!"{name}: the claims changed"

private def applied (f : Name) (arguments : List Term) : Term :=
  arguments.foldl .app (constant f)

private def family.{u} (_ : List (Sort u)) (_ : List Prop) : Sort u := PUnit.{u}
private def asType : Type := PUnit.{1}
private def agree : Prop := family ([] : List Type) ([] : List Prop) = asType
private abbrev LiftPair := (ULift.{0, 0} Nat = Nat) ∧ Nonempty (ULift.{3, 0} Nat)

/-- `family [] []`: the second list is one of propositions, and nothing in the term says of what
the first is. -/
private def familyTerm : Term :=
  let empty : Term := applied ``List.nil [.sort]
  applied ``family [empty, empty]

/-- `LiftPair`, unfolded: the first lift is of universe 0, and nothing in the term says of which
the second is. -/
private def liftPairTerm : Term :=
  let lift : Term := applied ``ULift [constant ``Nat]
  applied ``And [applied ``Eq [.sort, lift, constant ``Nat], applied ``Nonempty [lift]]

#certificate_is {
  report := "checked (1 steps, claims: 1 conv; 90 rows tried; validated)"
  reasons := [[[.definition .equation]]]
  conversions := [([], familyTerm, constant ``asType)] } =>
Theorem old_accepts
  family [] [] = asType
Proof
  By definition, family [] [] = asType, as desired
    := rfl

#certificate_is {
  report := "refused at claims: claim 1: (conv): no presentation transparency makes the \
    conversion hold; no alternative derivation within the remaining bounds (validated)"
  reasons := [[[.definition .truth]]]
  conversions := [([], .pi (.num (.str (.str (.str `a "_@") "_internal") "_hyg") 0) familyTerm
    familyTerm, constant ``True)] } =>
Theorem new_accepts
  (family [] [] : Prop) → (family [] [] : Prop)
Proof
  By definition, (family [] [] : Prop) → (family [] [] : Prop), as desired
    := fun h ↦ h

#certificate_is {
  report := "checked (1 steps, claims: 1 conv; 90 rows tried; validated)"
  reasons := [[[.definition .equation]]]
  conversions := [([constant ``agree], familyTerm, constant ``asType)] } =>
Theorem fallback
  Suppose agree
  Then family [] [] = asType
Proof
  By definition, family [] [] = asType, as desired
    := ‹agree›

#certificate_is {
  report := "checked (3 steps, claims: 1 conv; 49 rows tried; validated)"
  reasons := [[], [], [[.none]]]
  conversions := [([], constant ``LiftPair, liftPairTerm)] } =>
Theorem explicitClose
  ((ULift.{0, 0} Nat = Nat) ∧ Nonempty (ULift.{3, 0} Nat)) → Nonempty (ULift.{3, 0} Nat)
Proof
  Suppose LiftPair
  Hence Nonempty (ULift.{3, 0} Nat)
    := this.2

#certificate_is {
  report := "checked (2 steps, claims: 1 conv; 87 rows tried; validated)"
  reasons := [[], [[]]]
  conversions := [([], constant ``LiftPair, liftPairTerm)] } =>
Theorem implicitClose
  ((ULift.{0, 0} Nat = Nat) ∧ Nonempty (ULift.{3, 0} Nat)) → Nonempty (ULift.{3, 0} Nat)
Proof
  Suppose LiftPair
  The desired result follows
    := this.2

/- A type whose level does not matter, as `Phantom.{u}`'s does not, and functions that fix it. -/
private def Phantom.{u} : Type := (fun _ : Sort u => Nat) PUnit
private abbrev Two := Phantom.{2}
private def takesPhantom (_ : Phantom.{1}) : Nat := 0
private def observe.{u} (_ : Phantom.{u}) (_ : Phantom.{2}) (_ : Nat) : Type u := Sort u
private def expected : Type 2 := Sort 2

/-- `observe x x (takesPhantom x)`, `x` the context's first entry. -/
private def observed : Term :=
  let x : Term := .ref (.fvar 0)
  applied ``observe [x, x, applied ``takesPhantom [x]]

/- The type of `x` is `Phantom` at a level the context leaves open. The second argument of `observe`
fixes it at 2, and then `takesPhantom x` checks, since `Phantom`'s level does not matter. Checked
by itself first, `takesPhantom x` would fix it at 1, and `observe` at 1 too. -/
#certificate_is {
  report := "checked (2 steps, claims: 2 conv; 176 rows tried; validated)"
  reasons := [[], [[.definition .equation]]]
  conversions := [([], constant ``Two, constant ``Phantom),
    ([constant ``Phantom], observed, constant ``expected)] } =>
Theorem levelOrder
  ∀ x : Phantom.{2}, observe.{2} x x (takesPhantom x) = expected
Proof
  Let x : Two
  By definition, observe.{2} x x (takesPhantom x) = expected, as desired
    := rfl

namespace AtProp

/- `tag`'s level does not matter where a proof of a proposition is all that is asked of it. -/
def tag.{u} : Type := Nonempty (Sort u) → Nat
def tag1 := tag.{1}
def tag2 := tag.{2}
def U := Type
def propFirst (_ : Prop) (n : Nat) := n
def Mark (_ : Type) : Type := Nat
def y : Mark tag2 := Nat.zero

structure Box.{u} (A : Sort u) : Type (max 1 u) where
  val : U → A

abbrev Props := Prop
abbrev BoxA (A : Prop) := Box A
abbrev ToU (A : Prop) := A → U
abbrev GVal (A : Prop) (f : Box A) (g : A → U) := g (f.val tag1)
abbrev HType (A : Prop) (f : Box A) (g : A → U) := ∀ n : U, g (f.val n) → Mark n → Nat

private def fv (i : Nat) : Term := .ref (.fvar i)
private def hygienic : Name := .num (.str (.str (.str `a "_@") "_internal") "_hyg") 0
/-- `g (f.val n)`. -/
private def gOf (n : Term) : Term := .app (fv 2) (applied ``Box.val [fv 0, fv 1, n])
/-- The type of `h`. -/
private def hType : Term :=
  .pi `n (constant ``U) (.pi hygienic (gOf (.bvar 0))
    (.pi hygienic (applied ``Mark [.bvar 1]) (constant ``Nat)))
private def toU : Term := .pi hygienic (fv 0) (constant ``U)
private def boxA : Term := applied ``Box [fv 0]
/-- `h t x y`. -/
private def hAt (t : Term) : Term := .app (.app (.app (fv 4) t) (fv 3)) (constant ``y)
/-- `propFirst A (h tag x y)`, `tag`'s level erased. -/
private def lhs : Term := applied ``propFirst [fv 0, hAt (constant ``tag)]

/- Two books that are judged wrongly if `h tag x y` is read by itself and then shared: the first is
refused and the second accepted. `A`'s type reads as a sort whose level is left open until
`propFirst A` fixes it at `Prop`, and only then is `x` a proof whose type's level does not matter.
So `h tag x y` reads with `tag` at 2 from `y`, and checked by itself first it reads at 1 from
`x`. -/
#certificate_is {
  report := "checked (6 steps, claims: 2 conv; 280 rows tried; validated)"
  reasons := [[], [], [], [], [], [[.definition .equation]]]
  conversions := [([], constant ``Props, .sort),
    ([hType, gOf (constant ``tag1), toU, boxA, .sort], lhs, hAt (constant ``tag2))] } =>
Theorem atProp
  ∀ (A : Prop) (f : Box A) (g : A → U) (x : g (f.val tag1))
    (h : ∀ n : U, g (f.val n) → Mark n → Nat),
    propFirst A (h tag.{2} x y) = h tag2 x y
Proof
  Let A : Props
  Let f : Box A
  Let g : A → U
  Let x : g (f.val tag1)
  Let h : ∀ n : U, g (f.val n) → Mark n → Nat
  By definition, propFirst A (h tag.{2} x y) = h tag2 x y, as desired
    := rfl

#certificate_is {
  report := "refused at claims: claim 6: (conv): no presentation transparency makes the \
    conversion hold; no alternative derivation within the remaining bounds (validated)"
  reasons := [[], [], [], [], [], [[.definition .equation]]]
  conversions := [([], constant ``Props, .sort),
    ([.sort], applied ``BoxA [fv 0], boxA),
    ([boxA, .sort], applied ``ToU [fv 0], toU),
    ([toU, boxA, .sort], applied ``GVal [fv 0, fv 1, fv 2], gOf (constant ``tag1)),
    ([gOf (constant ``tag1), toU, boxA, .sort], applied ``HType [fv 0, fv 1, fv 2], hType),
    ([hType, gOf (constant ``tag1), toU, boxA, .sort], lhs, hAt (constant ``tag1))] } =>
Theorem atPropAccept
  ∀ (A : Prop) (f : Box A) (g : A → U) (x : g (f.val tag1))
    (h : ∀ n : U, g (f.val n) → Mark n → Nat),
    propFirst A (h tag.{1} x y) = h tag1 x y
Proof
  Let A : Props
  Let f : BoxA A
  Let g : ToU A
  Let x : GVal A f g
  Let h : HType A f g
  By definition, propFirst A (h tag.{1} x y) = h tag1 x y, as desired
    := rfl

end AtProp

/-! ## One reading

`Discharge.uneraseChecked` gives what `unerase`, `Meta.check` and `instantiateMVars` give, read here
by that definition, but for its sharing: the same term, the same types of the context's entries
afterwards, or the same error. The levels both leave open are named in the order they occur, since
each reading makes its own. -/

/-- `t` read in `scope` as its tree, every occurrence with levels of its own. -/
private def treeReading (scope : Discharge.Scope) (t : Term) : MetaM Expr := do
  let e ← Discharge.unerase scope.fvarOf t
  Meta.check e
  instantiateMVars e

/-- What a reading in `scope` gives: its term followed by the types of the scope's entries after
it, their open levels named in order, or its error's text. -/
private def outcomeOf (scope : Discharge.Scope) (read : MetaM Expr) :
    MetaM (Except String (Array Expr)) :=
  scope.run <| withoutModifyingState do
    try
      let e ← read
      let read := #[e] ++ (← scope.fvars.mapM fun x => do instantiateMVars (← Meta.inferType x))
      let opened := (read.foldl collectLevelMVars {}).result
      return .ok <| read.map (·.replaceLevel fun
        | .mvar id => (opened.idxOf? id).map fun i => .param (.num `u i)
        | _ => none)
    catch error => return .error (← error.toMessageData.toString)

/-- Require that the two readings of `t` in `scope` agree, and return the tree's term followed by
the types of the scope's entries after it. Every reading starts from the same `Meta` and `Core`
states. Restoring a state keeps Lean's caches, and its function information records whether an
argument was a proof when it was first asked. A reading taken after another in the same scope can
use that answer, and then it skips a comparison that would fix a level. -/
private def oneReading (label : String) (t : Term) (scope : Discharge.Scope := {}) :
    MetaM (Except String (Array Expr)) := do
  let startMeta ← getThe Meta.State
  let startCore ← getThe _root_.Lean.Core.State
  let reset : MetaM Unit := do
    modifyThe Meta.State fun _ => startMeta
    modifyThe _root_.Lean.Core.State fun _ => startCore
  let first ← outcomeOf scope (Discharge.uneraseChecked scope.fvarOf t)
  reset
  let tree ← outcomeOf scope (treeReading scope t)
  reset
  let shared ← outcomeOf scope (Discharge.uneraseChecked scope.fvarOf t)
  let same := match first, shared with
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false
  unless same do
    throwError m!"{label}: read with sharing in two ways, before and after the tree's reading"
  match tree, shared with
  | .ok a, .ok b => unless a == b do
      throwError m!"{label}: read with sharing as{indentExpr b[0]!}\nin the context \
        {b.toList.drop 1}\nnot as its tree{indentExpr a[0]!}\nin the context {a.toList.drop 1}"
  | .error a, .error b => unless a == b do
      throwError m!"{label}: refused with sharing as\n{b}\nnot as its tree is\n{a}"
  | .ok _, .error b => throwError m!"{label}: refused only with sharing: {b}"
  | .error a, .ok _ => throwError m!"{label}: refused only as its tree: {a}"
  return tree

/- The level of `phantom`'s type does not matter, so `takesPhantom phantom` checks at any, and by
itself it is read at 1. As the value of a `let` of type `AtTwo`, it is compared with that type
first, and so is read at 2. -/
private def phantom.{u} : Phantom.{u} := (0 : Nat)
private inductive Marked (n : Nat) : Type where
  | mark : Marked n
private def AtTwo : Type := Marked (takesPhantom (phantom.{2} : Nat))

private def phantomLet : Term :=
  .letE `x (constant ``AtTwo)
    (applied ``Marked.mark [applied ``takesPhantom [constant ``phantom]]) (.bvar 0)

/- `Type (max u v)` must be `Type 1`, which says neither level; the lists then say 6 and 0.
`Meta.check` postpones the first constraint and never returns to it, so it accepts the term. -/
private def atMax.{u, v} (_ : Type (max u v)) (_ : List (Sort u)) (_ : List (Sort v)) : Prop := True
private def oneUp : Type 1 := Type
private def atSix : List (Sort 6) := []
private def atZero : List (Sort 0) := []

private def undecidedTerm : Term :=
  applied ``atMax [constant ``oneUp, constant ``atSix, constant ``atZero]

/-- Reads `t` with sharing in `scope` within `budget`, its result unchecked. -/
private def sharedReadingWithin (label : String) (budget : Nat) (t : Term)
    (scope : Discharge.Scope := {}) : MetaM Unit := do
  let before ← IO.getNumHeartbeats
  let outcome ← withoutModifyingState <| scope.run <|
    withTheReader Core.Context ({ · with maxHeartbeats := (budget + 1) * 1000 }) <|
      withCurrHeartbeats <| tryCatchRuntimeEx (do
          discard <| Discharge.uneraseChecked scope.fvarOf t
          return none)
        fun error => return some (← error.toMessageData.toString)
  let used := ((← IO.getNumHeartbeats) - before) / 1000
  if let some error := outcome then throwError "{label}: {error}"
  unless used ≤ budget do throwError "{label}: {used} heartbeats, over its budget of {budget}"

/- A subterm whose check postpones a constraint is not settled: shared, `atMax`'s levels would be
taken as 6 and 0, the whole reading would then fail its check and be read again as its tree. -/
run_cmd liftTermElabM do
  sharedReadingWithin "a shared term beside a constraint left undecided" 100
    (applied ``And [applied ``Nonempty [pairs], undecidedTerm])

/- `List Nat` is not a `Type`'s element, and the error that says so names the argument. Lean names it
"the last" argument when the two arguments are one expression, as a shared reading makes them. -/
private def wants (_ : Type) (_ : Nat) : Nat := 0

private def wantsTwice : Term :=
  let listOfNat := applied ``List [constant ``Nat]
  applied ``wants [listOfNat, listOfNat]

run_cmd liftTermElabM do
  let empty : Term := applied ``List.nil [.sort]
  let sample : List (String × Term × Bool) := [
    ("a shared term", pairsOf 6, true),
    ("a function at two levels", markedAtTwoLevels (pairsOf 6), true),
    ("equal subterms at two levels", emptyAtTwoLevels, true),
    ("`family [] []`", familyTerm, false),
    ("its implication", .pi `h familyTerm familyTerm, false),
    ("its equation", applied ``Eq [.sort, familyTerm, constant ``asType], true),
    ("`LiftPair` unfolded", liftPairTerm, false),
    ("a definition compared with its value", applied ``Eq [.sort, constant ``agree, familyTerm], true),
    ("a term that does not check", applied ``And [familyTerm, applied ``Nat.succ [empty]], true),
    ("a `let` whose type settles its value", phantomLet, true),
    ("a constraint left undecided", undecidedTerm, true),
    ("an argument equal to a later one, refused", wantsTwice, true)]
  for (label, t, settles) in sample do
    let reading ← oneReading label t
    unless (match reading with | .ok e => !e[0]!.hasLevelParam | .error _ => true) == settles do
      throwError "{label}: expected the tree reading to settle every level: {settles}"

set_option pp.universes true in
run_cmd liftTermElabM do
  let scope ← Discharge.scopeOf {}
    [{ id := 0, name := `x, type := constant ``Phantom, kind := .bound }]
  -- The context's entry has a level the context leaves open, which the term settles.
  let open? ← scope.run do
    return (← instantiateMVars (← Meta.inferType scope.fvars[0]!)).hasLevelMVar
  unless open? do throwError "the context settles its own level"
  discard <| oneReading "a subterm that settles a level of its context" observed scope

/- `atProp`'s formula in its scope, `f` a function into `A`: by itself, `h tag x y` reads `tag` at 1. -/
set_option pp.universes true in
run_cmd liftTermElabM do
  let gOf (n : Term) : Term := .app (.ref (.fvar 2)) (.app (.ref (.fvar 1)) n)
  let hType : Term := .pi `n (constant ``AtProp.U)
    (.pi `a (gOf (.bvar 0)) (.pi `m (applied ``AtProp.Mark [.bvar 1]) (constant ``Nat)))
  let scope ← Discharge.scopeOf {} [
    { id := 0, name := `A, type := .sort, kind := .bound },
    { id := 1, name := `f, type := .pi `n (constant ``AtProp.U) (.ref (.fvar 0)), kind := .bound },
    { id := 2, name := `g, type := .pi `a (.ref (.fvar 0)) (constant ``AtProp.U), kind := .bound },
    { id := 3, name := `x, type := gOf (constant ``AtProp.tag1), kind := .bound },
    { id := 4, name := `h, type := hType, kind := .bound }].reverse
  let piece : Term := .app (.app (.app (.ref (.fvar 4)) (constant ``AtProp.tag)) (.ref (.fvar 3)))
    (constant ``AtProp.y)
  discard <| oneReading "a subterm read before its context's sort is known"
    (applied ``AtProp.propFirst [.ref (.fvar 0), piece]) scope

/-! A subterm is read once for all its occurrences only in a settled scope: one where a check reads nothing undecided, in
no type of an entry, in no value, and in no constraint that an entry's own check postponed. -/

run_cmd liftTermElabM do
  let entry (type : Term) (value? : Option Term := none) : List ArtaSemantics.Entry :=
    [{ id := 0, name := `x, type, kind := .bound, metadata := { value? } }]
  for (label, entries, settled) in [
      ("no entry", [], true),
      ("a type at no level", entry (constant ``Nat), true),
      ("a type with a level open", entry (constant ``Phantom), false),
      ("a value at no level", entry .sort (applied ``Nonempty [constant ``Nat]), true),
      ("a value with a level open", entry .sort (applied ``Nonempty [familyTerm]), false)] do
    let found ← withoutModifyingState do
      (← Discharge.scopeOf {} entries).run Discharge.scopeSettled
    unless found == settled do throwError "{label}: the scope is said to be settled: {found}"
  -- That the greater of two levels is 1 says neither, so the check puts it off.
  let postponed ← withoutModifyingState do
    unless ← Meta.isLevelDefEq (mkLevelMax' (← Meta.mkFreshLevelMVar) (← Meta.mkFreshLevelMVar)) Level.one do
      throwError "a constraint on two open levels is refused"
    Discharge.scopeSettled
  if postponed then throwError "a scope is said to be settled beside a constraint that is not"

/-- A term built from `pool`, whose members occur in it many times over. -/
private def composed (pool : Array Term) : StateM StdGen Term := do
  let pick (n : Nat) : StateM StdGen Nat := modifyGet fun g => randNat g 0 (n - 1)
  let one : StateM StdGen Term := return pool[← pick pool.size]?.getD .sort
  match ← pick 15 with
  | 0 => return applied ``ULift [← one]
  | 1 => return applied ``List [← one]
  | 2 => return applied ``List.nil [← one]
  | 3 => return applied ``Nonempty [← one]
  | 4 | 5 => return applied ``Prod [← one, ← one]
  | 6 => return applied ``And [← one, ← one]
  | 7 => return applied ``Eq [← one, ← one, ← one]
  | 8 | 9 => return applied ``family [← one, ← one]
  | 10 => return .pi `x (← one) (← one)
  | 11 => return .lam `x (← one) (← one)
  | 12 => return .letE `x (← one) (← one) (← one)
  | 13 => return applied ``marked [← one, ← one]
  | _ => return .app (← one) (← one)

run_cmd liftTermElabM do
  let mut generator := mkStdGen 732
  let mut settled := 0
  let mut opened := 0
  let mut refused := 0
  for i in [0:150] do
    let mut pool : Array Term := #[.sort, constant ``Nat, constant ``True, constant ``asType, .bvar 0,
      applied ``List.nil [.sort], familyTerm, constant ``phantom, constant ``Phantom]
    for _ in [0:12] do
      let (t, next) := (composed pool).run generator
      generator := next
      match ← oneReading s!"sample {i}" (.lam `x (constant ``Nat) t) with
      | .ok e =>
        -- Only what checks is built on, so that the larger terms check too.
        pool := pool.push t
        if e[0]!.hasLevelParam then opened := opened + 1 else settled := settled + 1
      | .error _ => refused := refused + 1
  -- The sample reaches each of the three outcomes.
  unless settled ≥ 30 && opened ≥ 30 && refused ≥ 30 do
    throwError "a weak sample: {settled} settled, {opened} with a level open, {refused} refused"

/-! ### In a context that leaves levels open

A context's entry can have a type whose level the context leaves open, and a term read in it can
settle that level, as `observed` does. Each sample here is a context of some of these entries,
the later ones' types mentioning the first, and terms over them, which the readings must agree on
in the term and in the types of the entries afterwards. -/

/-- A sort, a `Phantom`, an element of the sort, a list of them, and another `Phantom`, each type at
a level left open: the first entry, earliest first. -/
private def openEntries : Array ArtaSemantics.Entry := #[
  { id := 0, name := `T, type := .sort, kind := .bound },
  { id := 1, name := `p, type := constant ``Phantom, kind := .bound },
  { id := 2, name := `a, type := .ref (.fvar 0), kind := .bound },
  { id := 3, name := `xs, type := applied ``List [.ref (.fvar 0)], kind := .bound },
  { id := 4, name := `q, type := constant ``Phantom, kind := .bound }]

/-- A term built from `pool`, as `composed` builds one, or by a function that fixes the level of a
`Phantom`, with arguments from `pool`. -/
private def composedOver (pool : Array Term) : StateM StdGen Term := do
  let pick (n : Nat) : StateM StdGen Nat := modifyGet fun g => randNat g 0 (n - 1)
  let one : StateM StdGen Term := return pool[← pick pool.size]?.getD .sort
  match ← pick 4 with
  | 0 => return applied ``takesPhantom [← one]
  | 1 => return applied ``observe [← one, ← one, ← one]
  | _ => composed pool

run_cmd liftTermElabM do
  let mut generator := mkStdGen 737
  let mut settled : Nat := 0
  let mut opened : Nat := 0
  let mut refused : Nat := 0
  let mut settledOutside : Nat := 0
  for i in [0:150] do
    -- Some of the entries, earliest first, those of a type over `T` only with `T`.
    let (keep, next) := (openEntries.mapM fun _ => modifyGet fun g => randNat g 0 2 :
      StateM StdGen (Array Nat)).run generator
    generator := next
    let entries : Array ArtaSemantics.Entry := (openEntries.zip keep).filterMap fun (entry, k) =>
      if k == 0 || (entry.id ∈ [2, 3] && keep[0]! == 0) then none else some entry
    let scope ← Discharge.scopeOf {} entries.toList.reverse
    let opening := (← scope.run <| scope.fvars.filterM fun x => do
      return (← instantiateMVars (← Meta.inferType x)).hasLevelMVar).size
    let mut pool : Array Term := #[.sort, constant ``Nat, constant ``phantom, .bvar 0,
      applied ``List.nil [.sort], familyTerm] ++ entries.map fun entry => Term.ref (.fvar entry.id)
    for _ in [0:12] do
      let (t, next) := (composedOver pool).run generator
      generator := next
      match ← oneReading s!"sample {i} in a context of {entries.size}" (.lam `x (constant ``Nat) t)
          scope with
      | .ok e =>
        pool := pool.push t
        if e[0]!.hasLevelParam then opened := opened + 1 else settled := settled + 1
        if (e.toList.drop 1).countP (fun type : Expr => type.hasLevelParam) < opening then
          settledOutside := settledOutside + 1
      | .error _ => refused := refused + 1
  -- The sample reaches each outcome, and terms that settle a level of their context.
  unless settled ≥ 30 && opened ≥ 30 && refused ≥ 30 && settledOutside ≥ 30 do
    throwError "a weak sample: {settled} settled, {opened} with a level open, {refused} refused, \
      {settledOutside} settling a level of the context"

end Arta.Certify.SharedTermControls
