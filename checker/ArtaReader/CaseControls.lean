import ArtaReader.ControlTexts

/-!
# No case that the text leaves out

A proof can hold more than its text gives: a case without its mark, or a whole proof beside the part that the text
gives. The kernel takes such a proof, and nothing in it says that a part is missing. Each check finds that by itself
(`Accounted`).

1. A proof with a case that the text leaves out is refused by the validator and by the certificate, each for that
   (`#without_case`).
2. Neither check accepts one that holds something else between an opening and where its text goes on (`#leaves_out`): a
   second part beside the text's, a proof that does not use the text's, one that makes another statement of what the
   text's proves, by an equation, a hypothesis, a theorem or a value, or by applying it to an argument, or a fact that the
   proof adds, as one that a fact in scope proves of another. A mark in what a step states does not show either check where
   the text goes on. Where a check sees a case there, it refuses the text (`saying`). Of any other step it cannot tell
   whether the text leaves it out, and it gives no verdict (`no_verdict`).
3. A text is accepted in which Lean closes a case by itself, or in which there is nothing to prove in one, for each form
   that allows it.
4. So is one whose types speak of a statement and a proof of it: the proof is no case.
5. So is one that gives a reason of its own for a substitution, or one reason for several, wherever Lean's tactics put it.
   There is no verdict on a proof that has another fact from that reason, by whatever name.
6. So is one that asks how a list or a pair was derived. Lean's `cases` substitutes by what follows of the first part
   before it binds what follows of the second. There is no verdict on a proof that adds a fact between them.
7. So is one that supposes something without loss of generality in a case, also where Lean's tactics leave a variable
   there that the text does not have.
8. So is one that uses induction by a principle that it cites.
9. So is one whose cases have a later variable, or a fact, of their own: the proof is applied to those outside.

Each proof that a text does not give is made of the reader's own proof of a text, which both checks accept.
-/

namespace Arta.CaseControls

open Lean Elab Command Meta WitnessControls

-- A text here is elaborated by its control, so what is linted after the command sees no proof of it.
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option arta.names "off"

/-! ## What the texts speak of -/

/-- What needs no fact, and uses one. No computation finds it. -/
theorem zero_mul_of {p : Prop} (_ : p) (n : ℕ) : 0 * n = 0 := Nat.zero_mul n

theorem sum_zero_mul_of {p : Prop} (_ : p) (f : ℕ → ℕ) : ∑ i ∈ Finset.range 3, 0 * f i = 0 := by simp

theorem of_same {r p q : Prop} (_ : r) (h : p ↔ q) (hq : q) : p := h.mpr hq

theorem of_veiled {r p q : Prop} (_ : r) (h : Veiled (p ↔ q)) (hq : q) : p := by
  rw [Veiled] at h
  exact h.mpr hq

/-- What says of two statements that they are the same, for one number alone. -/
def SameAt : ℕ → Prop → Prop → Prop
  | 0, p, q => p ↔ q
  | _ + 1, _, _ => True

theorem of_same_at {r p q : Prop} {k : ℕ} (_ : r) (hk : k = 0) (h : SameAt k p q) (hq : q) : p := by
  subst hk
  exact h.mpr hq

theorem of_implied {r p q : Prop} (_ : r) (h : q → p) (hq : q) : p := h hq

theorem of_implied_twice {r p q : Prop} (_ : r) (h : q → q → p) (hq : q) : p := h hq hq

theorem of_every {r : Prop} {p : ℕ → Prop} (_ : r) (h : ∀ x, p x) (m : ℕ) : p m := h m

theorem of_implied_zero {r q : Prop} {m : ℕ} (p : ℕ → Prop) (_ : r) (h : q → m = 0) (hq : q) (hp : p 0) : p m := by
  rwa [h hq]

/-- Another name for the statements. -/
abbrev Statement := Prop

/-- What says that two statements are the same, by an equation in the type that has the other name. -/
abbrev Agree (p q : Prop) : Prop := @Eq Statement p q

/-- The same, by an equation of which only the first statement is in that type. -/
abbrev AgreeAcross (p q : Prop) : Prop := @HEq Statement p Prop q

theorem of_agreed {r p q : Prop} (_ : r) (h : Agree p q) (hq : q) : p := Eq.mpr h hq

theorem of_agreeing {r p q : Prop} (_ : r) (h : Agree q p) (hq : q) : p := Eq.mp h hq

theorem of_agreed_across {r p q : Prop} (_ : r) (h : AgreeAcross p q) (hq : q) : p := Eq.mpr (eq_of_heq h) hq

theorem if_implied {r c q : Prop} [Decidable c] (_ : r) (h : q → c) (hq : q) : if c then q else False := by
  split
  · exact hq
  · exact absurd (h hq) ‹¬ c›

theorem if_computed {r q : Prop} {m : ℕ} (_ : r) (hq : q) : if m + 0 = m then q else False := by
  split
  · exact hq
  · exact absurd rfl ‹¬ m + 0 = m›

theorem if_so {c q : Prop} [Decidable c] (hc : c) (hq : q) : if c then q else False := by
  split
  · exact hq
  · exact absurd hc ‹¬ c›

theorem one_pos_of {p : Prop} (_ : p) : 0 < 1 := Nat.one_pos

theorem succ_pos_of {p : Prop} (_ : p) (n : ℕ) : 0 < n + 1 := Nat.succ_pos n

theorem is_zero_of (n : ℕ) (h : n ≤ 0) : n = 0 := Nat.eq_zero_of_le_zero h

/-- Three equations, of which a text uses two. -/
theorem are_zero_of (f : ℕ → ℕ) (n : ℕ) (h : f 1 + n ≤ 0) : f 1 = 0 ∧ n = 0 ∧ f 1 + n = 0 :=
  ⟨is_zero_of _ (Nat.le_trans (Nat.le_add_right _ _) h), is_zero_of _ (Nat.le_trans (Nat.le_add_left _ _) h), is_zero_of _ h⟩

theorem both_zero_of (m n : ℕ) (h : m + n ≤ 0) : m = 0 ∧ n = 0 := Nat.add_eq_zero_iff.mp (is_zero_of _ h)

/-- What relates a statement to itself. -/
inductive Same : Prop → Prop → Prop
  | refl (p : Prop) (h : p) : Same p p

/-- What a rule derives of one statement alone. -/
inductive Only (q : Prop) : Prop → Prop
  | self : Only q q

/-- A value that there is for one statement alone. -/
inductive Token (q : Prop) : Prop → Type
  | self : Token q q

/-- What makes one statement of another, by a value that holds that they are the same. -/
theorem of_held {motive : Prop → Prop} {p q : Prop} (same : PLift (p = q)) (h : motive q) : motive p := same.down ▸ h

/-- What only hands a proof on, which the checks do not know of it. -/
theorem of_itself {p : Prop} (h : p) : p := h

theorem of_whatever {r p q : Prop} (_ : r) (h : ∀ motive : Prop → Prop, motive q → motive p) (hq : q) : p :=
  h (fun statement => statement) hq

/-- An induction on a number, by a principle that a text can cite. -/
theorem by_steps {motive : ℕ → Prop} (first : motive 0) (next : ∀ n, motive n → motive (n + 1)) (n : ℕ) : motive n :=
  Nat.rec first next n

/-- What rules derive of a list, by its first members. -/
inductive Ascending : List ℕ → Prop
  | nil : Ascending []
  | single (a : ℕ) : Ascending [a]
  | cons (a b : ℕ) (l : List ℕ) (hab : a ≤ b) (h : Ascending (b :: l)) : Ascending (a :: b :: l)

/-- What rules derive of two pairs. -/
inductive Moves : ℕ × ℕ → ℕ × ℕ → Prop
  | right (a b : ℕ) : Moves (a + 1, b) (a, b + 1)
  | left (a b : ℕ) : Moves (a, b + 1) (a + 1, b)

/-- What a well-founded recursion computes, so that only an equation of the definition unfolds it. -/
def halvings : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n = 0 then 1 else halvings ((n + 1) / 2) + 1
decreasing_by omega

/-- That equation, which Lean makes where it is first used: here, for a control undoes what it makes. -/
theorem halvings_succ (n : ℕ) : halvings (n + 1) = if n = 0 then 1 else halvings ((n + 1) / 2) + 1 := halvings.eq_2 n

/-- What a condition computes that says of two numbers the same. -/
def alike (m n : ℕ) : ℕ := if m = 0 ↔ n = 0 then m else n

mutual
/-- One of two notions, derived by itself and by the other. -/
inductive Grown : ℕ → Prop
  | zero : Grown 0
  | step (n : ℕ) (h : Grown n) (side : Side n) : Grown (n + 1)
/-- The other. -/
inductive Side : ℕ → Prop
  | mk (n : ℕ) (h : Grown n) : Side n
end

/-! ## Proofs with a part that the text does not give -/

/-- `e` with each rule that marks a proof written out: a proof that no text gives. -/
def plain (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun e => do
    let .const rule levels := e.getAppFn | return .continue
    unless (`Arta.Rule).isPrefixOf rule do return .continue
    let value ← Core.instantiateValueLevelParams (allowOpaque := true) (← getConstInfo rule) levels
    return .visit (value.beta e.getAppArgs))

/-- `proof` with `change` made of each application of `rule`, outermost. -/
def changing (rule : Name) (change : Expr → MetaM Expr) (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOf rule do return .continue
    return .done (← change e))

/-- `proof` with `change` made of the last argument of each application of `rule`: of what an opening opens, or of a
case's own proof. -/
def within (rule : Name) (change : Expr → MetaM Expr) : Expr → MetaM Expr :=
  changing rule fun e => return mkApp e.appFn! (← change e.appArg!)

/-- `proof` where the cases of these numbers have no mark, nor any rule by which a text gives them. -/
def unmarking (numbers : Array Nat) : Expr → MetaM Expr :=
  changing ``Rule.case fun e => if (e.getArg! 0).nat?.any numbers.contains then plain e.appArg! else return e

/-- What the mark `e` proves, where a mark says instead that the case cannot be, and holds a proof of it. -/
def omitting (e : Expr) : MetaM Expr := do
  let omitted ← mkAppM ``Rule.omitted #[← plain e.appArg!]
  if e.isAppOf ``Rule.reduced then return mkApp e.appFn! omitted else mkAppM ``Rule.reduced #[omitted]

/-- What `e` proves, from it on one side of an excluded middle and from a proof of its own on the other. -/
def halved (e : Expr) : MetaM Expr := do
  let q ← mkEq (mkNatLit 0) (mkNatLit 0)
  mkAppM ``Or.elim #[mkApp (mkConst ``Classical.em) q, .lam `h q e .default, .lam `h (mkNot q) (← plain e) .default]

/-- Two sides, of which the second is no proof but a value that has one. -/
theorem by_either {a b p : Prop} (h : a ∨ b) (first : a → p) (second : PLift (b → p)) : p := h.elim first second.down

/-- The same, where a value has the proof of its own. -/
def halvedInAValue (e : Expr) : MetaM Expr := do
  let q ← mkEq (mkNatLit 0) (mkNatLit 0)
  let second ← mkAppM ``PLift.up #[.lam `h (mkNot q) (← plain e) .default]
  mkAppM ``by_either #[mkApp (mkConst ``Classical.em) q, .lam `h q e .default, second]

/-- What `e` proves, from a proof of its own. It has `e` where False is supposed, and does not use it. -/
def discarded (e : Expr) : MetaM Expr := do
  let unused ← mkArrow (mkConst ``False) (← inferType e)
  return mkApp (.lam `unused unused (← plain e) .default) (.lam `absurd (mkConst ``False) e .default)

/-- The same, by an eliminator that has `e` among its data. -/
def discardedInData (e : Expr) : MetaM Expr := do
  let unused ← mkArrow (mkConst ``False) (← inferType e)
  let pair ← mkAppM ``And.intro #[.lam `absurd (mkConst ``False) e .default, mkConst ``True.intro]
  let rest := Expr.lam `unused unused (.lam `trivial (mkConst ``True) (← plain e) .default) .default
  mkAppOptM ``And.casesOn
    #[unused, mkConst ``True, some (.lam `both (← inferType pair) (← inferType e) .default), pair, rest]

/-- The same, where `e` claims `3 = 4` wherever it claimed `3 = 3`. -/
def claimingFalse (e : Expr) : MetaM Expr := do
  let (truth, falsity) := (← mkEq (toExpr 3) (toExpr 3), ← mkEq (toExpr 3) (toExpr 4))
  let unused ← mkArrow (mkConst ``False) (← inferType e)
  let claims ← withLocalDeclD `absurd (mkConst ``False) fun absurd => do
    mkLambdaFVars #[absurd] <| ← Core.transform e (pre := fun x => do
      if x == truth then return .done falsity
      unless x.isAppOfArity ``Rule.note 4 && x.getArg! 0 == truth do return .continue
      let proof := mkApp2 (mkConst ``False.elim [0]) falsity absurd
      return .continue (some (mkAppN x.getAppFn (x.getAppArgs.set! 2 proof))))
  return mkApp (.lam `unused unused (← plain e) .default) claims

/-- What `e` proves, from it where that is supposed to be false. -/
def byItsNegation (e : Expr) : MetaM Expr := do
  mkAppM ``Classical.byContradiction #[.lam `h (mkNot (← inferType e)) (.app (.bvar 0) e) .default]

/-- What `e` proves, cast from what `marked` proves by an equation of the two statements that holds a proof of each. -/
def castFrom (e marked there : Expr) : MetaM Expr := do
  let back := Expr.lam `given (← inferType marked) (← plain e) .default
  mkEqMPR (← mkPropExt (← mkAppM ``Iff.intro #[.lam `given (← inferType e) there .default, back])) marked

/-- What the mark `e` proves, cast from it where the false `0 = 1` is supposed. -/
def castFromSupposing (e : Expr) : MetaM Expr := do
  let absurd ← mkEq (mkNatLit 0) (mkNatLit 1)
  castFrom e (.lam `absurd absurd e .default) (.lam `absurd absurd (.bvar 1) .default)

/-- The latest fact in scope. -/
def latestFact : MetaM Expr := do
  let facts ← (← getLCtx).foldlM (init := #[]) fun facts d => do
    return if !d.isImplementationDetail && (← isProp d.type) then facts.push d.toExpr else facts
  let some fact := facts.back? | throwError "no fact is in scope"
  return fact

/-- The mark `e` of what `proof` proves in the place of its own, as `Then statement, as desired := proof` has it. -/
def marking (e proof : Expr) : MetaM Expr := do
  let statement ← inferType proof
  let closing := mkAppN (mkConst ``Rule.closes) #[statement, statement, ← mkEqRefl statement, proof]
  return mkAppN e.getAppFn (e.getAppArgs.pop.pop ++ #[statement, closing])

/-- What the mark `e` proves, cast from what the latest fact in scope says, which `e` marks in its place. -/
def castFromFact (e : Expr) : MetaM Expr := do
  let fact ← latestFact
  castFrom e (← marking e fact) fact

/-- What has that name in scope. -/
def named (name : Name) : MetaM Expr := do
  let some found := (← getLCtx).findFromUserName? name | throwError "nothing has the name {name}"
  return found.toExpr

/-- What the mark `e` proves, as `making` makes it of a proof of what the fact `side` states, which `e` marks in its
place. -/
def madeOf (side : Name) (making : (goal fact proof : Expr) → MetaM Expr) (e : Expr) : MetaM Expr := do
  let fact ← named side
  let proof ← mkAppM ``of_same #[← latestFact, ← mkAppOptM ``Iff.refl #[← inferType fact], fact]
  making (← inferType e) fact (← marking e proof)

/-- The same, by an equation, which is what `same` makes of what `e` proves and of that fact. -/
def castTo (side : Name) (same : (goal fact : Expr) → MetaM Expr) : Expr → MetaM Expr :=
  madeOf side fun goal fact proof => do mkEqMPR (← same goal fact) proof

/-- What the mark `e` proves, by an equivalence that is `taken` from the fact `h`, from its other side, which `e` marks
in its place and the fact `side` states. -/
def castAlong (h side : Name) (e : Expr) (taken : Expr → MetaM Expr := pure) : MetaM Expr :=
  castTo side (fun _ _ => do mkPropExt (← taken (← named h))) e

/-- That the goal and what `fact` states are one statement, for the kernel finds that the fact `h` says so. -/
def asUnfolded (h goal fact : Expr) : MetaM Expr := return mkApp3 (mkConst ``propext) goal (← inferType fact) h

/-- What the fact `h` says once the number that the equation `same` has on its left is the other one there. -/
def rewritten (h same : Expr) : MetaM Expr := do
  let some (type, k, _) := (← inferType same).eq? | throwError "{same} is no equation"
  mkEqMP (← mkCongrArg (.lam `k type ((← inferType h).abstract #[k]) .default) same) h

/-- That the goal and what `fact` states are one statement, for both are true, the goal by a proof `made` of the fact. -/
def asBothHold (made : Expr → MetaM Expr) (_goal fact : Expr) : MetaM Expr := do
  mkEqTrans (← mkAppM ``eq_true #[← made fact]) (← mkEqSymm (← mkAppM ``eq_true #[fact]))

/-- The statement that is asked for. -/
def itself : Expr := .lam `statement (.sort .zero) (.bvar 0) .default

/-- The goal, of a `proof` of what `fact` states, by a result that has in a value that they are the same. -/
def byAResult (same : (goal fact : Expr) → MetaM Expr) (goal fact proof : Expr) : MetaM Expr := do
  mkAppOptM ``of_held #[some itself, none, none, some (← mkAppM ``PLift.up #[← same goal fact]), some proof]

/-- The same, by the fact `h`, which says of what the fact states that the goal has all that it has. -/
def byAFact (h : Name) (_goal _fact proof : Expr) : MetaM Expr := return mkApp2 (← named h) itself proof

/-- The same, by taking `held` apart, which there is only for the statement that is its type's parameter: a proof of `Only`,
or a value of `Token`. -/
def byTakingApart (eliminator : Name) (held goal proof : Expr) : MetaM Expr := do
  let motive ← withLocalDeclD `statement (.sort .zero) fun x => do
    withLocalDeclD `held (mkApp (← inferType held).appFn! x) fun held => mkLambdaFVars #[x, held] x
  mkAppOptM eliminator #[none, some motive, some goal, some held, some proof]

/-- A value of `Token` for the goal, by an equation of it and of what `fact` states. -/
def tokenBy (same : (goal fact : Expr) → MetaM Expr) (goal fact : Expr) : MetaM Expr := do
  let other ← inferType fact
  mkEqMPR (← mkCongrArg (mkApp (mkConst ``Token) other) (← same goal fact)) (mkApp (mkConst ``Token.self) other)

/-- What the mark `e` proves, from what the fact `whole` states, which `e` marks in its place. The proof applies that to what has
the name `argument`, once `handing` has handed it on. -/
def applying (whole argument : Name) (handing : Expr → MetaM Expr) : Expr → MetaM Expr :=
  madeOf whole fun _ _ proof => return mkApp (← handing proof) (← named argument)

/-- `proof` where each mark of `rule` that ends a function says of every value what it says of the function's last variable. -/
def ofEveryValue (rule : Name) (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isLambda do return .continue
    lambdaTelescope e fun xs mark => do
      unless mark.isAppOf rule do return .continue
      let ofEvery ← mkLambdaFVars #[xs.back!] (← plain mark)
      return .done (← mkLambdaFVars xs.pop (← marking mark ofEvery)))

/-- The analysis `e` of whether a statement holds, where each case ends at that what it proved follows from the fact `known`. -/
def casesImplying (known e : Expr) : MetaM Expr := do
  let (decided, cases) := (e.getArg! 1, e.getArg! 3)
  let sides ← #[cases.getArg! 4, cases.getArg! 5].mapM fun side => lambdaBoundedTelescope side 1 fun xs mark => do
    let some ending := mark.find? (·.isAppOf ``Rule.reduced) | throwError "the case ends at no mark:{indentExpr mark}"
    let implying ← marking ending (.lam `known (← inferType known) (← plain mark) .default)
    mkLambdaFVars xs (mkAppN mark.getAppFn #[mark.getArg! 0, implying.appFn!.appArg!, implying])
  mkAppM ``Rule.disjunctionCases #[decided, ← mkAppM ``Or.elim (#[decided] ++ sides)]

/-- What `proof` proves, carried along the equation of `value` and itself, of which the `motive` says it. -/
def carried (value motive proof : Expr) : MetaM Expr := do
  mkAppOptM ``Eq.ndrec #[none, value, motive, proof, value, ← mkEqRefl value]

/-- What `proof` proves, by a result that only hands it on. -/
def handedOn (proof : Expr) : MetaM Expr := mkAppM ``id #[proof]

/-- What proves the goal once it has an equation of what `fact` states and the goal, by a `proof` of the first. -/
def awaitingTheEquation (goal fact proof : Expr) : MetaM Expr := do
  mkAppOptM ``Eq.ndrec #[none, some (← inferType fact), some itself, some proof, some goal]

/-- The goal, of a `proof` of what `fact` states, along the equation of the two that `equation` makes of the fact `both`. -/
def castByAPart (equation : Expr → MetaM Expr) (goal fact proof : Expr) : MetaM Expr := do
  return mkApp4 (mkConst ``Eq.mp [.zero]) (← inferType fact) goal (← equation (← named `both)) proof

/-- What `e` applies, with a note for Lean on it. -/
def noted (e : Expr) : Expr := mkAppN (.mdata {} e.getAppFn) e.getAppArgs

/-- The mark `proof`, which states what it did after a `let` that it does not use. That `let` has the mark of a loss of generality. -/
def mentioningALoss (proof : Expr) : Expr :=
  let unused := mkApp3 (mkConst ``Rule.withoutLoss) (mkConst ``True) (mkConst ``True) (mkConst ``True.intro)
  mkApp2 proof.getAppFn (.letE `unused (mkConst ``True) unused (proof.getArg! 0) false) proof.appArg!

/-- What the mark `e` proves, by the fact `h`, that `q → q → p`, which `e` marks in its place, as `mentioning` has it. That is what the proof
has of a split by q where q holds, and it applies the split to the fact `hq`. -/
def bySplitting (mentioning : Expr → Expr) : Expr → MetaM Expr :=
  madeOf `h fun _ _ proof => do
    let (h, hq) := (← named `h, ← named `hq)
    let (q, rest) := (← inferType hq, mkApp h hq)
    let otherwise := Expr.lam `other (mkNot q) rest .default
    return mkApp5 (mkConst ``Classical.byCases) q (← inferType rest) (mentioning proof) otherwise hq

/-- The same, where the split says that `q → q → p` on both sides, and the proof applies it twice. -/
def bySplittingForBoth (mentioning : Expr → Expr) : Expr → MetaM Expr :=
  madeOf `h fun _ _ proof => do
    let (h, hq) := (← named `h, ← named `hq)
    let q ← inferType hq
    let sides := #[.lam `holds q (mentioning proof) .default, .lam `other (mkNot q) h .default]
    return mkAppN (mkConst ``Classical.byCases) (#[q, ← inferType h] ++ sides ++ #[hq, hq])

/-- That the goal, an `if`, is its first branch, for a proof `made` of the fact decides the condition. -/
def asDecided (made : Expr → MetaM Expr) (goal fact : Expr) : MetaM Expr := do
  let goal := goal.consumeMData
  unless goal.isAppOfArity ``ite 5 do throwError "the goal is no `if`"
  mkAppOptM ``if_pos #[goal.getArg! 1, goal.getArg! 2, ← made fact, goal.getArg! 0, goal.getArg! 3, goal.getArg! 4]

/-- What `e` proves, where the proof adds the fact that `3 ≤ 7`. -/
def addingAFact (e : Expr) : MetaM Expr := do
  return mkApp (.lam `added (← inferType (mkConst ``three_le_seven)) e .default) (mkConst ``three_le_seven)

/-- The same, where a `let` has the fact, and a proof that only names it is handed on. -/
def addingInALet (e : Expr) : MetaM Expr := do
  let type ← inferType (mkConst ``three_le_seven)
  return mkApp (.lam `added type e .default) (.letE `known type (mkConst ``three_le_seven) (.bvar 0) false)

/-- The proof that `rest` makes of `value`, which it has under a name of its own, by a `let` or by a function. -/
def naming (value : Expr) (rest : Expr → MetaM Expr) (byFunction := false) : MetaM Expr := do
  let type ← inferType value
  withLetDecl `named type value fun x => do
    let body := (← rest x).abstract #[x]
    return if byFunction then .app (.lam `named type body .default) value else .letE `named type value body false

/-- The substitution `e` by a reason that also says that `3 ≤ 7`, where what the proof goes on to has that from the
reason. How it has it, `taking` says, which gives `rest` a proof of it. -/
def byAReasonForMore (e : Expr) (taking : (reason : Expr) → (rest : Expr → MetaM Expr) → MetaM Expr :=
    fun reason rest => do rest (← mkAppM ``And.right #[reason])) : MetaM Expr := do
  let args := e.getAppArgs
  let reason ← mkAppM ``And.intro #[args[3]!, mkConst ``three_le_seven]
  let rest ← withLocalDeclD `reason (← inferType reason) fun h => do
    mkLambdaFVars #[h] (← taking h fun more =>
      return args[5]!.replace fun x => if x.isConstOf ``three_le_seven then some more else none)
  return mkAppN e.getAppFn ((args.set! 3 (← mkAppM ``And.left #[reason])).set! 5 (.app rest reason))

/-- The proof that `rest` makes of the second part of `reason`, which it has from a pair of values, one with the reason. -/
def takingAPairApart (reason : Expr) (rest : Expr → MetaM Expr) : MetaM Expr := do
  let holding ← mkAppM ``PLift.up #[reason]
  let pair ← mkAppM ``Prod.mk #[holding, mkNatLit 0]
  withLocalDeclD `first (← inferType holding) fun first => withLocalDeclD `second (mkConst ``Nat) fun second => do
    let proof ← rest (← mkAppM ``And.right #[← mkAppM ``PLift.down #[first]])
    let motive := Expr.lam `pair (← inferType pair) (← inferType proof) .default
    mkAppOptM ``Prod.casesOn #[none, none, motive, pair, ← mkLambdaFVars #[first, second] proof]

/-- What the mark `e` proves after the first of two substitutions by one reason, where the proof names that reason again
first. -/
def namingTheReason (e : Expr) : MetaM Expr := do
  let next := e.appArg!.consumeMData
  unless next.isAppOfArity ``Rule.substitution 6 do return e
  let some reason := (Accounted.takenFrom (next.getArg! 3)).back? | throwError "the second equation is no part of a fact"
  naming reason fun again => return e.replaceFVar reason again

/-- The proof `e`, which compares `⟨n, hn⟩` with a rule's own `⟨m, hm⟩` by `Subtype.mk.noConfusion`, where the fact `h`
equates n and m, and no equation of the case. -/
def comparedBy (h : Name) (e : Expr) : MetaM Expr := do
  let args := e.getAppArgs
  let some (_, mine, own) := (← inferType args[7]!).eq? | throwError "the proof compares no two values"
  return mkAppN e.getAppFn (args.set! 7 (← mkAppOptM ``Subtype.ext #[none, none, mine, own, ← named h]))

/-- The same proof, where what goes on from the comparison has hm for a fact of its own. -/
def goingOnByTheRulesProof (e : Expr) : MetaM Expr := do
  let args := e.getAppArgs
  let rest ← lambdaBoundedTelescope args[8]! 1 fun same rest => do
    mkLambdaFVars same (.app (.lam `added (← inferType args[6]!) rest .default) args[6]!)
  return mkAppN e.getAppFn (args.set! 8 rest)

/-- The proof `e`, which adds the fact that `3 ≤ 7` wherever it binds what follows of the tail of a list. -/
def addingBeforeTails (e : Expr) : MetaM Expr :=
  Core.transform e (post := fun
    | e@(.lam name ..) => do
      if name.eraseMacroScopes != `tail_eq then return .done e
      return .done (.app (.lam `added (← inferType (mkConst ``three_le_seven)) (e.liftLooseBVars 0 1) .default)
        (mkConst ``three_le_seven))
    | e => return .done e)

/-! ## Reading a text with such a proof -/

/-- What the certificate says of the proof of `info` by itself, before it asks what the validator says. -/
def extracted (info : TheoremVal) : CommandElabM (List Objection) := liftTermElabM do
  try discard <| Certify.extract info.type info.value; return []
  catch error =>
    return [{ message := ← error.toMessageData.toString, unanswered? := Unanswered.ofMessage? error.toMessageData }]

/-- What `edit?` makes of the proof of the text `made`, which both checks take, is not taken as that of `text`: the
validator and the certificate each say what is `said`, and, if `asksExtraction`, so does the certificate by itself, which does
not have the text. Without an `edit?` it is the proof as it stands. -/
def refusesFor (what : StrLit) (said : TSyntax ``said) (edit? : Option (Expr → MetaM Expr)) (made text : Syntax)
    (asksExtraction := true) : CommandElabM Unit := do
  match ← proved made with
  | .error errors => verdict what s!"the reader says {errors}"
  | .ok info =>
    let own ← objectionsTo made info
    unless own.1.isEmpty && own.2.isEmpty do return ← verdict what s!"with its own proof the text is met by {own}"
    let value ← (edit?.elim (pure info.value) fun edit => liftTermElabM (edit info.value))
    if edit?.isSome && value.equal info.value then return ← verdict what "there is nothing to edit"
    let info := { info with value }
    let (validator, certificate) ← objectionsTo text info
    let alone ← if asksExtraction then pure [("the certificate by itself", ← extracted info)] else pure []
    let found := [("the validator", validator), ("the certificate", certificate)] ++ alone
    verdict what <| found.findSome? fun (check, found) =>
      if found.any (·.saysSo said) then none else some s!"{check} does not say so: {found}"

/-- `text` without its cases of these numbers. -/
partial def withoutCases (numbers : Array Nat) : Syntax → Syntax
  | .node info kind args =>
    let args := args.map (withoutCases numbers)
    if kind != ``Lean.Parser.Tactic.tacticSeq1Indented then .node info kind args else
    let sentences := args[0]!.getSepArgs
    let cases := sentences.filter (·.isOfKind ``Arta.caseSentence)
    let left := sentences.filter fun s => !(cases.idxOf? s).any numbers.contains
    .node info kind #[mkNullNode (mkSepArray left mkNullNode)]
  | leaf => leaf

/-- A text without its cases of these numbers, the last ones, is refused with the proof that it has with them, in which they
have no mark. -/
elab "#without_case " numbers:num,+ ppSpace what:str said:said text:command : command => do
  let numbers := numbers.getElems.map (·.getNat)
  refusesFor what said (unmarking numbers) text (withoutCases numbers text)

/-- What is made of a proof, and what is said of it. -/
syntax madeProof := ppLine str said ppSpace term:max

/-- What each of the `edits` makes of the proof of the text `made` is not taken as that of `text`. -/
def refusesEach (edits : Array (TSyntax ``madeProof)) (made text : Syntax) : CommandElabM Unit := do
  for edit in edits do
    let `(madeProof| $what:str $said:said $change:term) := edit | throwUnsupportedSyntax
    refusesFor what said (← liftTermElabM (editOf change)) made text

/-- The text is not taken with what each edit makes of its own proof. -/
elab "#leaves_out " edits:madeProof+ text:command : command => refusesEach edits text text

/-- The second text is not taken with what each edit makes of the first one's own proof. -/
elab "#leaves_out " edits:madeProof+ made:command "#read_as " text:command : command => refusesEach edits made text

/-- What is made of a proof. -/
syntax editedWith := " with " term:max

/-- The second text is not taken with the first one's own proof, or with what the edit makes of that. The certificate asks
this of the walk alone. -/
elab "#walk_reads " what:str said:said edit?:(editedWith)? made:command "#read_as " text:command : command => do
  let edit? ← edit?.mapM fun
    | `(editedWith| with $change:term) => liftTermElabM (editOf change)
    | _ => throwUnsupportedSyntax
  refusesFor what said edit? made text (asksExtraction := false)

/-! ## 1. A case that the text leaves out -/

#without_case 1 "a number"
    saying "the proof has a case for rule succ, but the text gives none"
Theorem t
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We consider the cases of n
  Case 0
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case m + 1
    Then 0 ⋅ (m + 1) = 0, as desired
      := Nat.zero_mul _

#without_case 1 "an expression"
    saying "the proof has a case for rule succ, but the text gives none"
Theorem t
  Let m, n ∈ ℕ
  Then 0 ⋅ (m + n) = 0
Proof
  We consider the cases of m + n
  Case 0
    Then 0 ⋅ (m + n) = 0, as desired
      := Nat.zero_mul _
  Case k + 1
    Then 0 ⋅ (m + n) = 0, as desired
      := Nat.zero_mul _

#without_case 1 "a derivation"
    saying "the proof has a case for rule Arta.WitnessControls.Ev.step, but the text gives none"
Theorem t
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then 0 ⋅ n = 0
Proof
  We consider how hn was derived
  Case zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case step m h
    Then 0 ⋅ (m + 2) = 0, as desired
      := Nat.zero_mul _

#without_case 0, 1 "every rule of a derivation"
    saying "the proof has a case for rule Arta.WitnessControls.Ev.zero, but the text gives none"
Theorem t
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then 0 ⋅ n = 0
Proof
  We consider how hn was derived
  Case zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case step m h
    Then 0 ⋅ (m + 2) = 0, as desired
      := Nat.zero_mul _

#leaves_out
  "the one rule that can make a derivation"
    saying "the proof has a case for rule Arta.WitnessControls.Ev.step, but the text gives none"
    (unmarking #[1])
Theorem t
  Let n ∈ ℕ
  Suppose Ev (n + 2), and call this hn
  Then 0 ⋅ n = 0
Proof
  We consider how hn was derived
  Case step m h
    Then 0 ⋅ n = 0, as desired
      := Nat.zero_mul n
#read_as
Theorem t
  Let n ∈ ℕ
  Suppose Ev (n + 2), and call this hn
  Then 0 ⋅ n = 0
Proof
  We consider how hn was derived

#without_case 1 "the step of an induction"
    saying "the proof has a case for rule succ, but the text gives none"
Theorem t
  Let n ∈ ℕ
  Then 0 + n = n
Proof
  We use induction on n
  Case 0
    Then 0 + 0 = 0, as desired
      := rfl
  Case m + 1
    Then 0 + (m + 1) = m + 1, as desired
      := by rw [← Nat.add_assoc, ih]

#leaves_out
  "the beginning of an induction" saying "the proof has a case for rule zero, but the text gives none"
    (unmarking #[0])
Theorem t
  Let n ∈ ℕ
  Then 0 + n = n
Proof
  We use induction on n
  Case 0
    Then 0 + 0 = 0, as desired
      := rfl
  Case m + 1
    Then 0 + (m + 1) = m + 1, as desired
      := by rw [← Nat.add_assoc, ih]
#read_as
Theorem t
  Let n ∈ ℕ
  Then 0 + n = n
Proof
  We use induction on n
  Case m + 1
    Then 0 + (m + 1) = m + 1, as desired
      := by rw [← Nat.add_assoc, ih]

#without_case 1 "the step of an induction by a principle"
    saying "the proof has a case for rule succ, but the text gives none"
Theorem t
  Let m, n ∈ ℕ
  Suppose m ≤ n, and call this hmn
  Then 0 + n = n
Proof
  We use induction on n and hmn using Nat.le_induction
  Case base
    Then 0 + m = m, as desired
      := Nat.zero_add m
  Case succ i hi
    Then 0 + (i + 1) = i + 1, as desired
      := by rw [← Nat.add_assoc, ih]

#leaves_out
  "the one rule of an induction at a given index"
    saying "the proof has a case for rule Arta.WitnessControls.Ev.step, but the text gives none"
    (unmarking #[1])
Theorem t
  Let n ∈ ℕ
  Suppose Ev (n + 2), and call this hn
  Then 0 ⋅ n = 0
Proof
  We use induction on hn
  Case step m h
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ihh n
#read_as
Theorem t
  Let n ∈ ℕ
  Suppose Ev (n + 2), and call this hn
  Then 0 ⋅ n = 0
Proof
  We use induction on hn

#without_case 1 "a branch of a computation"
    saying "the proof has a case for branch case2 of Arta.WitnessControls.pick's definition, but the text gives none"
Theorem t
  Let m, n ∈ ℕ
  Then pick m n ≤ m + n
Proof
  We consider how pick m n was computed
  Case 0, n
    Then n ≤ 0 + n, as desired
      := by omega
  Case m + 1, n
    Then m + n ≤ m + 1 + n, as desired
      := by omega

#without_case 2 "a rule of a simultaneous induction"
    saying "the proof has a case for rule Arta.WitnessControls.OddBy.step, but the text gives none"
Theorem t
  Let n ∈ ℕ
  Suppose EvenBy n, and call this hn
  Then 0 ⋅ n = 0
Proof
  We prove the following simultaneously, by induction on hn:
    (a) ∀ n (h : EvenBy n), 0 ⋅ n = 0
    (b) ∀ n (h : OddBy n), 0 ⋅ n = 0
  Case EvenBy.zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case EvenBy.step m h
    Then 0 ⋅ (m + 1) = 0, as desired
      := zero_mul_of ‹0 ⋅ m = 0› _
  Case OddBy.step m h
    Then 0 ⋅ (m + 1) = 0, as desired
      := zero_mul_of ‹0 ⋅ m = 0› _

#without_case 1 "a side of a disjunction"
    saying "the proof has a case for n = 1, but the text gives none"
Theorem t
  Let n ∈ ℕ
  Suppose n = 0 ∨ n = 1, and call this h
  Then 0 ⋅ n = 0
Proof
  We consider the cases of h
  Case n = 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n = 0› n
  Case n = 1
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n = 1› n

#without_case 1 "the negation of a proposition"
    saying "the proof has a case for ¬n = 0, but the text gives none"
Theorem t
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n = 0› n
  Case n ≠ 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n ≠ 0› n

#without_case 1 "the negation of a proposition, after an unfolding"
    saying "the proof has a case for ¬n = 0, but the text gives none"
Theorem t
  Let n ∈ ℕ
  Then 0 < cut n
Proof
  Unfolding cut, we consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then 0 < 1, as desired
      := one_pos_of ‹n = 0›
  Case n ≠ 0
    Then 0 < n, as desired
      := Nat.pos_of_ne_zero ‹n ≠ 0›

#leaves_out
  "the negation of a proposition, which the proof says cannot be"
    saying "the proof has a case for ¬n = 0, but the text gives none"
    (changing ``Rule.case fun e => do
      if (e.getArg! 0).nat? == some 1 then return mkApp e.appFn! (← omitting e) else return e)
Theorem t
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n = 0› n
  Case n ≠ 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n ≠ 0› n
#read_as
Theorem t
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n = 0› n

/-! ## 2. What a proof holds beside its text -/

#leaves_out
  "beside a substitution" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.substituted halved)
  "beside a substitution, in a value" no_verdict "the proof has the part"
    (changing ``Rule.substituted halvedInAValue)
  "a substitution that the proof does not use" no_verdict "the proof has the part"
    (changing ``Rule.substituted discarded)
  "a substitution that the proof does not use, among data" no_verdict "the proof has the part"
    (changing ``Rule.substituted discardedInData)
  "a substitution where the goal is supposed to be false" no_verdict "the proof has the part"
    (changing ``Rule.substituted byItsNegation)
  "a substitution where a false equation is supposed" no_verdict "the proof goes on by the fact"
    (changing ``Rule.substituted castFromSupposing)
  "a fact that the proof adds after a substitution" no_verdict "the proof goes on by the fact"
    (changing ``Rule.substituted addingAFact)
  "a fact that the proof adds in a `let`" no_verdict "the proof goes on by the fact"
    (changing ``Rule.substituted addingInALet)
Theorem t
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Then 0 ⋅ n = 0
Proof
  Substituting m + 1 for n
  Then 0 ⋅ (m + 1) = 0, as desired
    := Nat.zero_mul _

#leaves_out
  "beside an unfolding" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.unfolded halved)
  "an unfolding that the proof does not use" no_verdict "the proof has the part"
    (changing ``Rule.unfolded discarded)
  "a fact that the proof adds before the cases of an unfolding" no_verdict "the proof goes on by the fact"
    (within ``Rule.unfolding addingAFact)
  "beside what a case leaves of an `if`" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.reduced halved)
  "a fact that the proof adds in a case of a proposition" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced addingAFact)
  "nothing, where another result hands on the proof of a case" no_verdict "the proof has the part"
    (changing ``Rule.reduced fun e => mkAppM ``of_itself #[e])
Theorem t
  Let n ∈ ℕ
  Then 0 < cut n
Proof
  Unfolding cut, we consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then 0 < 1, as desired
      := one_pos_of ‹n = 0›
  Case n ≠ 0
    Then 0 < n, as desired
      := Nat.pos_of_ne_zero ‹n ≠ 0›

#leaves_out
  "beside the analysis of a number" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (within ``Rule.casesOf halved)
  "the analysis of a number that the proof does not use" no_verdict "the proof has the part"
    (within ``Rule.casesOf discarded)
  "the analysis of a number that the proof does not use, among data"
    no_verdict "the proof has the part"
    (within ``Rule.casesOf discardedInData)
  "a fact that the proof adds before the cases of a number" no_verdict "the proof goes on by the fact"
    (within ``Rule.casesOf addingAFact)
  "beside each case of a number" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.case halved)
Theorem t
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We consider the cases of n
  Case 0
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case m + 1
    Then 0 ⋅ (m + 1) = 0, as desired
      := Nat.zero_mul _

#leaves_out
  "a derivation that the proof does not take apart" no_verdict "the proof has the part"
    (within ``Rule.inversion fun e => do mkAppM ``Nat.zero_mul #[(← inferType e).getAppArgs[1]!.appArg!])
Theorem t
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then 0 ⋅ n = 0
Proof
  We consider how hn was derived
  Case zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case step m h
    Then 0 ⋅ (m + 2) = 0, as desired
      := Nat.zero_mul _
#read_as
Theorem t
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then 0 ⋅ n = 0
Proof
  We consider how hn was derived

#leaves_out
  "beside the analysis of a derivation" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (within ``Rule.inversion halved)
  "beside each rule of a derivation" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.case halved)
  "each rule of a derivation, and proofs that do not use them" no_verdict "the proof has the part"
    (changing ``Rule.case discarded)
  "in each rule of a derivation, beside what its text gives"
    saying "the proof has a case for ¬0 = 0, but the text gives none"
    (within ``Rule.case halved)
Theorem t
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then 0 ⋅ n = 0
Proof
  We consider how hn was derived
  Case zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case step m h
    Then 0 ⋅ (m + 2) = 0, as desired
      := Nat.zero_mul _

#leaves_out
  "beside an induction" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (within ``Rule.structural halved)
  "beside each case of an induction" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.case halved)
Theorem t
  Let n ∈ ℕ
  Then 0 + n = n
Proof
  We use induction on n
  Case 0
    Then 0 + 0 = 0, as desired
      := rfl
  Case m + 1
    Then 0 + (m + 1) = m + 1, as desired
      := by rw [← Nat.add_assoc, ih]

#leaves_out
  "beside an induction at a given index" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.unified halved)
Theorem t
  Let n ∈ ℕ
  Suppose Ev (n + 2), and call this hn
  Then 0 ⋅ n = 0
Proof
  We use induction on hn
  Case step m h
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ihh n

#leaves_out
  "beside each branch of a computation" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.case halved)
Theorem t
  Let m, n ∈ ℕ
  Then pick m n ≤ m + n
Proof
  We consider how pick m n was computed
  Case 0, n
    Then n ≤ 0 + n, as desired
      := by omega
  Case m + 1, n
    Then m + n ≤ m + 1 + n, as desired
      := by omega

#leaves_out
  "beside a simultaneous induction" saying "but the text gives none"
    (within ``Rule.simultaneous halved)
  "beside each rule of a simultaneous induction" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.case halved)
Theorem t
  Let n ∈ ℕ
  Suppose EvenBy n, and call this hn
  Then 0 ⋅ n = 0
Proof
  We prove the following simultaneously, by induction on hn:
    (a) ∀ n (h : EvenBy n), 0 ⋅ n = 0
    (b) ∀ n (h : OddBy n), 0 ⋅ n = 0
  Case EvenBy.zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case EvenBy.step m h
    Then 0 ⋅ (m + 1) = 0, as desired
      := zero_mul_of ‹0 ⋅ m = 0› _
  Case OddBy.step m h
    Then 0 ⋅ (m + 1) = 0, as desired
      := zero_mul_of ‹0 ⋅ m = 0› _

#leaves_out
  "beside each side of a disjunction" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.case halved)
  "each side of a disjunction, and proofs that do not use them"
    no_verdict "the proof has the part"
    (changing ``Rule.case discarded)
Theorem t
  Let n ∈ ℕ
  Suppose n = 0 ∨ n = 1, and call this h
  Then 0 ⋅ n = 0
Proof
  We consider the cases of h
  Case n = 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n = 0› n
  Case n = 1
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n = 1› n

#leaves_out
  "beside a strong induction" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.induction halved)
  "a strong induction that the proof does not use" no_verdict "the proof has the part"
    (changing ``Rule.induction discarded)
  "beside the step of a strong induction" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.inductionStep halved)
Theorem t
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We use strong induction on n
  Then 0 ⋅ n = 0, as desired
    := zero_mul_of ih n

#leaves_out
  "beside a strong induction on an expression" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.induction halved)
Theorem t
  Let m, n ∈ ℕ
  Then 0 ⋅ (m + n) = 0
Proof
  We use strong induction on k = m + n
  Then 0 ⋅ (m + n) = 0, as desired
    := zero_mul_of ih (m + n)

#leaves_out
  "beside a supposition without loss of generality" saying "the proof has a case for ¬0 = 0, but the text gives none"
    (changing ``Rule.withoutLoss halved)
  "a supposition without loss of generality that the proof does not use"
    no_verdict "the proof has the part"
    (changing ``Rule.withoutLoss discarded)
Theorem t
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  Without loss of generality, suppose 0 < n
    := Nat.zero_mul n
  Then 0 ⋅ n = 0, as desired
    := zero_mul_of ‹0 < n› n

#leaves_out
  "a fact that a case restates by a proof of its own" no_verdict "a case of the proof restates the fact"
    (within ``Rule.restated halved)
Theorem t
  Let n ∈ ℕ
  Suppose (if n = 0 then 5 else n) ≤ 7, and call this small
  Then 0 ⋅ n = 0
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of small n
  Case n ≠ 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of small n

/-! ## 3. A text of something else than what the proof proves -/

#leaves_out
  "a false claim" no_verdict "the proof has the part"
    (changing ``Rule.substituted claimingFalse)
Theorem t
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Then n ⋅ 0 = 0
Proof
  Substituting m + 1 for n
  Then 3 = 3
    := rfl
  Hence (m + 1) ⋅ 0 = 0, as desired
    := mul_zero_of this _
#read_as
Theorem t
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Then n ⋅ 0 = 0
Proof
  Substituting m + 1 for n
  Then 3 = 4
    := rfl
  Hence (m + 1) ⋅ 0 = 0, as desired
    := mul_zero_of this _

#leaves_out
  "each side of a disjunction, for what it supposes" no_verdict "the proof goes on by the fact"
    (changing ``Rule.case castFromFact)
Theorem t
  Let n ∈ ℕ
  Suppose n = 0 ∨ n = 1, and call this h
  Then 0 ⋅ n = 0
Proof
  We consider the cases of h
  Case n = 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n = 0› n
  Case n = 1
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n = 1› n
#read_as
Theorem t
  Let n ∈ ℕ
  Suppose n = 0 ∨ n = 1, and call this h
  Then 0 ⋅ n = 0
Proof
  We consider the cases of h
  Case n = 0
    Then n = 0, as desired
      := this
  Case n = 1
    Then n = 1, as desired
      := this

#leaves_out
  "each case of a proposition, for what it supposes" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced castFromFact)
Theorem t
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n = 0› n
  Case n ≠ 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹n ≠ 0› n
#read_as
Theorem t
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then n = 0, as desired
      := this
  Case n ≠ 0
    Then n ≠ 0, as desired
      := this

#leaves_out
  "the step of a strong induction, for its hypothesis" no_verdict "the proof goes on by the fact"
    (changing ``Rule.inductionStep castFromFact)
Theorem t
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We use strong induction on n
  Then 0 ⋅ n = 0, as desired
    := zero_mul_of ih n
#read_as
Theorem t
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We use strong induction on n
  Then ∀ m, m < n → 0 ⋅ m = 0, as desired
    := ih

#leaves_out
  "each case of a proposition, for what a hypothesis says to be the same"
    no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castAlong `h `hq))
  "the same, where the proof says the hypothesis again" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castAlong `h `hq · fun h => mkAppM ``id #[h]))
  "the same, where the proof says that the hypothesis is true" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castAlong `h `hq · fun h => do mkAppM ``of_eq_true #[← mkAppM ``eq_true #[h]]))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose p ↔ q, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p, as desired
      := of_same ‹n = 0› h hq
  Case n ≠ 0
    Then p, as desired
      := of_same ‹n ≠ 0› h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose p ↔ q, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q, as desired
      := of_same ‹n = 0› Iff.rfl hq
  Case n ≠ 0
    Then q, as desired
      := of_same ‹n ≠ 0› Iff.rfl hq

#leaves_out
  "each case of a proposition, for what a part of a hypothesis says to be the same"
    no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castAlong `h `hq · fun h => mkAppM ``And.right #[h]))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose 3 ≤ 7 ∧ (p ↔ q), and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p, as desired
      := of_same ‹n = 0› h.2 hq
  Case n ≠ 0
    Then p, as desired
      := of_same ‹n ≠ 0› h.2 hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose 3 ≤ 7 ∧ (p ↔ q), and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q, as desired
      := of_same ‹n = 0› Iff.rfl hq
  Case n ≠ 0
    Then q, as desired
      := of_same ‹n ≠ 0› Iff.rfl hq

#leaves_out
  "each case of a proposition, for what a notion says to be the same" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castTo `hq fun goal fact => do asUnfolded (← named `h) goal fact))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose Veiled (p ↔ q), and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p, as desired
      := of_veiled ‹n = 0› h hq
  Case n ≠ 0
    Then p, as desired
      := of_veiled ‹n ≠ 0› h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose Veiled (p ↔ q), and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q, as desired
      := of_same ‹n = 0› Iff.rfl hq
  Case n ≠ 0
    Then q, as desired
      := of_same ‹n ≠ 0› Iff.rfl hq

#leaves_out
  "each case of a proposition, for what a notion says to be the same at a number" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castTo `hq fun goal fact => do asUnfolded (← rewritten (← named `h) (← named `hk)) goal fact))
Theorem t
  Let p, q ∈ Prop
  Let k, n ∈ ℕ
  Suppose k = 0, and call this hk
  Suppose SameAt k p q, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p, as desired
      := of_same_at ‹n = 0› hk h hq
  Case n ≠ 0
    Then p, as desired
      := of_same_at ‹n ≠ 0› hk h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let k, n ∈ ℕ
  Suppose k = 0, and call this hk
  Suppose SameAt k p q, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q, as desired
      := of_same ‹n = 0› Iff.rfl hq
  Case n ≠ 0
    Then q, as desired
      := of_same ‹n ≠ 0› Iff.rfl hq

#leaves_out
  "each case of a proposition, for what a hypothesis makes of another" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castTo `hq (asBothHold fun hq => return mkApp (← named `h) hq)))
  "each case of a proposition, for another hypothesis" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castTo `hq (asBothHold fun _ => named `hp)))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose q → p, and call this h
  Suppose p, and call this hp
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p, as desired
      := of_implied ‹n = 0› h hq
  Case n ≠ 0
    Then p, as desired
      := of_implied ‹n ≠ 0› h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose q → p, and call this h
  Suppose p, and call this hp
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q, as desired
      := of_same ‹n = 0› Iff.rfl hq
  Case n ≠ 0
    Then q, as desired
      := of_same ‹n ≠ 0› Iff.rfl hq

#leaves_out
  "each case of a proposition, for an `if` that what a hypothesis makes of another decides"
    no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castTo `hq (asDecided fun hq => return mkApp (← named `h) hq)))
  "each case of a proposition, for an `if` that a hypothesis decides at one value"
    no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castTo `hq (asDecided fun _ => return mkApp (← named `every) (← named `m))))
Theorem t
  Let q ∈ Prop
  Let j, m, n ∈ ℕ
  Suppose q → j ≤ m, and call this h
  Suppose ∀ k : ℕ, j ≤ k, and call this every
  Suppose q, and call this hq
  Then if j ≤ m then q else False
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then if j ≤ m then q else False, as desired
      := if_implied ‹n = 0› h hq
  Case n ≠ 0
    Then if j ≤ m then q else False, as desired
      := if_implied ‹n ≠ 0› h hq
#read_as
Theorem t
  Let q ∈ Prop
  Let j, m, n ∈ ℕ
  Suppose q → j ≤ m, and call this h
  Suppose ∀ k : ℕ, j ≤ k, and call this every
  Suppose q, and call this hq
  Then if j ≤ m then q else False
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q, as desired
      := of_same ‹n = 0› Iff.rfl hq
  Case n ≠ 0
    Then q, as desired
      := of_same ‹n ≠ 0› Iff.rfl hq

#leaves_out
  "each case of a proposition, for an `if` that a computation decides" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castTo `hq (asDecided fun _ => do mkEqRefl (← named `m))))
Theorem t
  Let q ∈ Prop
  Let m, n ∈ ℕ
  Suppose q, and call this hq
  Then if m + 0 = m then q else False
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then if m + 0 = m then q else False, as desired
      := if_computed ‹n = 0› hq
  Case n ≠ 0
    Then if m + 0 = m then q else False, as desired
      := if_computed ‹n ≠ 0› hq
#read_as
Theorem t
  Let q ∈ Prop
  Let m, n ∈ ℕ
  Suppose q, and call this hq
  Then if m + 0 = m then q else False
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q, as desired
      := of_same ‹n = 0› Iff.rfl hq
  Case n ≠ 0
    Then q, as desired
      := of_same ‹n ≠ 0› Iff.rfl hq

#leaves_out
  "each case of a proposition, by a result that has an equation in a value" no_verdict "the proof has the part"
    (changing ``Rule.reduced (madeOf `hq (byAResult (asBothHold fun _ => named `hp))))
  "the same, by a hypothesis" no_verdict "the proof has the part"
    (changing ``Rule.reduced (madeOf `hq (byAFact `h)))
  "the same, by taking a hypothesis apart" no_verdict "the proof has the part"
    (changing ``Rule.reduced (madeOf `hq fun goal _ proof => do byTakingApart ``Only.casesOn (← named `only) goal proof))
  "the same, by taking a value apart" no_verdict "the proof has the part"
    (changing ``Rule.reduced (madeOf `hq fun goal fact proof => do
      byTakingApart ``Token.casesOn (← tokenBy (asBothHold fun _ => named `hp) goal fact) goal proof))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose ∀ motive : Prop → Prop, motive q → motive p, and call this h
  Suppose Only q p, and call this only
  Suppose p, and call this hp
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p, as desired
      := of_whatever ‹n = 0› h hq
  Case n ≠ 0
    Then p, as desired
      := of_whatever ‹n ≠ 0› h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose ∀ motive : Prop → Prop, motive q → motive p, and call this h
  Suppose Only q p, and call this only
  Suppose p, and call this hp
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q, as desired
      := of_same ‹n = 0› Iff.rfl hq
  Case n ≠ 0
    Then q, as desired
      := of_same ‹n ≠ 0› Iff.rfl hq

#leaves_out
  "a substitution, for what is supposed" no_verdict "the proof goes on by the fact"
    (changing ``Rule.substituted castFromFact)
Theorem t
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Suppose 5 < m
  Then 0 ⋅ n = 0
Proof
  Substituting m + 1 for n
  Then 0 ⋅ (m + 1) = 0, as desired
    := Nat.zero_mul _
#read_as
Theorem t
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Suppose 5 < m
  Then 0 ⋅ n = 0
Proof
  Substituting m + 1 for n
  Then 5 < m, as desired
    := ‹5 < m›

#leaves_out
  "a derivation of something else" no_verdict "the proof takes apart another value than"
    (analyzing `hn)
Theorem t
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Suppose Ev (n + 2), and call this hm
  Then 0 ⋅ n = 0
Proof
  We consider how hm was derived
  Case step m h
    Then 0 ⋅ n = 0, as desired
      := Nat.zero_mul n
#read_as
Theorem t
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Suppose Ev (n + 2), and call this hm
  Then 0 ⋅ n = 0
Proof
  We consider how hn was derived
  Case step m h
    Then 0 ⋅ (m + 2) = 0, as desired
      := Nat.zero_mul _

/-! ## 4. A case that needs no text -/

#accepts "a derivation that one rule can make"
Theorem t
  Let n ∈ ℕ
  Suppose Ev (n + 2), and call this hn
  Then 0 ⋅ n = 0
Proof
  We consider how hn was derived
  Case step m h
    Then 0 ⋅ n = 0, as desired
      := Nat.zero_mul n

#accepts "a derivation that no rule can make"
Theorem t
  Let n ∈ ℕ
  Suppose Ev 1, and call this h
  Then 0 ⋅ n = 0
Proof
  We consider how h was derived

#accepts "an induction at a given index, which one rule can make"
Theorem t
  Let n ∈ ℕ
  Suppose Ev (n + 2), and call this hn
  Then 0 ⋅ n = 0
Proof
  We use induction on hn
  Case step m h
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ihh n

#accepts "an induction by a principle that the text cites"
Theorem t
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We use induction on n using by_steps
  Case first
    Then 0 ⋅ 0 = 0, as desired
      := Nat.zero_mul 0
  Case next m
    Then 0 ⋅ (m + 1) = 0, as desired
      := zero_mul_of ih (m + 1)

#accepts "a value of a given kind"
Theorem t
  Let n ∈ ℕ
  Let t ∈ Tree true
  Then 0 ⋅ n = 0
Proof
  We consider the cases of t
  Case node j l
    Then 0 ⋅ n = 0, as desired
      := Nat.zero_mul n

#accepts "an expression of a given kind"
Theorem t
  Let t : ℕ → Tree true
  Let n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We consider the cases of t n
  Case node j l
    Then 0 ⋅ n = 0, as desired
      := Nat.zero_mul n

#accepts "a type of which a simultaneous induction claims nothing"
Theorem t
  Let n ∈ ℕ
  Suppose Grown n, and call this hn
  Then 0 ⋅ n = 0
Proof
  We prove the following simultaneously, by induction on hn:
    (a) ∀ n (h : Grown n), 0 ⋅ n = 0
  Case Grown.zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case Grown.step m h k
    Then 0 ⋅ (m + 1) = 0, as desired
      := zero_mul_of ‹0 ⋅ m = 0› _

#accepts "a number that is supposed not to be 0"
Theorem t
  Let n ∈ ℕ
  Suppose n ≠ 0
  Then 0 ⋅ n = 0
Proof
  We consider the cases of n
  Case m + 1
    Then 0 ⋅ (m + 1) = 0, as desired
      := Nat.zero_mul _

#accepts "a branch of a computation that a hypothesis rules out"
Theorem t
  Let m, n ∈ ℕ
  Suppose m ≠ 0
  Then pick m n ≤ m + n
Proof
  We consider how pick m n was computed
  Case m + 1, n
    Then m + n ≤ m + 1 + n, as desired
      := by omega

#accepts "a case of a proposition that a hypothesis rules out"
Theorem t
  Let n ∈ ℕ
  Suppose n ≠ 0
  Then 0 ⋅ n = 0
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n ≠ 0
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of this n

#accepts "a case of a proposition that closes once its `if` is reduced"
Theorem t
  Let n ∈ ℕ
  Then if n = 0 then n = n else 0 < n
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n ≠ 0
    Then 0 < n, as desired
      := Nat.pos_of_ne_zero ‹n ≠ 0›

#accepts "a case of a proposition that closes after an unfolding"
Theorem t
  Let n ∈ ℕ
  Then if n = 0 then cut n = 1 else 0 < cut n
Proof
  Unfolding cut, we consider the cases n = 0 and n ≠ 0
  Case n ≠ 0
    Then 0 < n, as desired
      := Nat.pos_of_ne_zero ‹n ≠ 0›

#accepts "a case of a proposition that closes by an equation of a definition"
Theorem t
  Let n ∈ ℕ
  Then if n = 0 then halvings (n + 1) = 1 else 0 < halvings (n + 1)
Proof
  Unfolding halvings, we consider the cases n = 0 and n ≠ 0
  Case n ≠ 0
    Then 0 < halvings ((n + 1) / 2) + 1, as desired
      := succ_pos_of ‹n ≠ 0› _

#accepts "an `if` in a sum, that each case decides"
Theorem t
  Let n ∈ ℕ
  Then ∑ i ∈ Finset.range 3, 0 ⋅ (if n = 0 then i else n) = 0
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then ∑ i ∈ Finset.range 3, 0 ⋅ i = 0, as desired
      := sum_zero_mul_of ‹n = 0› _
  Case n ≠ 0
    Then ∑ i ∈ Finset.range 3, 0 ⋅ n = 0, as desired
      := sum_zero_mul_of ‹n ≠ 0› _

#accepts "an `if` under an implication, that each case decides"
Theorem t
  Let n ∈ ℕ
  Then ∀ m, m ≤ (if n = 0 then 1 else n) → 0 ⋅ m = 0
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then ∀ m, m ≤ 1 → 0 ⋅ m = 0, as desired
      := fun m _ ↦ zero_mul_of ‹n = 0› m
  Case n ≠ 0
    Then ∀ m, m ≤ n → 0 ⋅ m = 0, as desired
      := fun m _ ↦ zero_mul_of ‹n ≠ 0› m

#accepts "what a condition computes in a branch"
Theorem t
  Let n ∈ ℕ
  Then capped n ≤ 7
Proof
  We consider how capped n was computed
  Case 0
    Then 0 ≤ 7, as desired
      := Nat.zero_le 7
  Case m + 1, where m ≤ 7
    Then m ≤ 7, as desired
      := this
  Case m + 1, where ¬ m ≤ 7
    Then 0 ≤ 7, as desired
      := Nat.zero_le 7

/-! ## 5. A type that speaks of a statement and a proof of it

The proof is an argument of the type's eliminator, and what it proves is another one, the statement. But it is no case of
the analysis, and no step of the proof. The same holds of a proof in a value that Lean's `cases` compares with a rule's own.
No formula of a text names a proof, so these statements are written in Lean. -/

#accepts "the cases of a value, for a proof in scope"
theorem t (p : Prop) (hp : p) (x : Mark p hp) (n : ℕ) : 0 * n = 0 := by
  We consider the cases of x
  Case red
    Then 0 ⋅ n = 0, as desired
      := Nat.zero_mul n
  Case blue
    Then 0 ⋅ n = 0, as desired
      := Nat.zero_mul n

#accepts "the cases of a value, for a proof that a library has"
theorem t (x : Mark (3 ≤ 7) three_le_seven) (n : ℕ) : 0 * n = 0 := by
  We consider the cases of x
  Case red
    Then 0 ⋅ n = 0, as desired
      := Nat.zero_mul n
  Case blue
    Then 0 ⋅ n = 0, as desired
      := Nat.zero_mul n

#accepts "the cases of a value, for a proof of what a number is"
theorem t (x : Small 3 three_le_seven) (n : ℕ) : 0 * n = 0 := by
  We consider the cases of x
  Case red
    Then 0 ⋅ n = 0, as desired
      := Nat.zero_mul n
  Case blue
    Then 0 ⋅ n = 0, as desired
      := Nat.zero_mul n

#accepts "how it was derived, for a proof in scope"
theorem t (p : Prop) (hp : p) (n : ℕ) (h : Marked p hp n) : 0 * n = 0 := by
  We consider how h was derived
  Case zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case step m k
    Then 0 ⋅ (m + 1) = 0, as desired
      := Nat.zero_mul _

#accepts "an induction, for a proof that a library has"
theorem t (n : ℕ) (h : Marked (3 ≤ 7) three_le_seven n) : 0 * n = 0 := by
  We use induction on h
  Case zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case step m k
    Then 0 ⋅ (m + 1) = 0, as desired
      := zero_mul_of ihk _

#accepts "how it was derived, of a proof in scope"
theorem t (p : Prop) (hp : p) (n : ℕ) (h : MarkedBy p hp n) : 0 * n = 0 := by
  We consider how h was derived
  Case zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case step m k
    Then 0 ⋅ (m + 1) = 0, as desired
      := Nat.zero_mul _

#accepts "how it was derived, of a proof that a library has"
theorem t (n : ℕ) (h : MarkedBy (3 ≤ 7) three_le_seven n) : 0 * n = 0 := by
  We consider how h was derived
  Case zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl
  Case step m k
    Then 0 ⋅ (m + 1) = 0, as desired
      := Nat.zero_mul _

#accepts "how it was derived, of a number with a proof, where the rule has a proof of its own"
theorem t (n : ℕ) (hn : n ≤ 7) (h : Least ⟨n, hn⟩) : 0 * n = 0 := by
  We consider how h was derived
  Case zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl

#leaves_out
  "the same, where a fact equates the numbers, and not the case" no_verdict "the proof goes on by the fact"
    (changing ``Subtype.mk.noConfusion (comparedBy `hz))
  "the same, where the proof goes on by the rule's own proof" no_verdict "the proof goes on by the fact"
    (changing ``Subtype.mk.noConfusion goingOnByTheRulesProof)
theorem t (n : ℕ) (hn : n ≤ 7) (hz : n = 0) (h : Least ⟨n, hn⟩) : 0 * n = 0 := by
  We consider how h was derived
  Case zero
    Then 0 ⋅ 0 = 0, as desired
      := rfl

/-! ## 6. The reason that a text gives -/

#accepts "a variable replaced by a cited result"
Theorem t
  Let n ∈ ℕ
  Suppose n ≤ 0
  Then n + n = 0
Proof
  Substituting 0 for n
    := is_zero_of n ‹n ≤ 0›
  Then 0 + 0 = 0, as desired
    := rfl

#accepts "a variable replaced by a part of a fact"
Theorem t
  Let m, n ∈ ℕ
  Suppose m = 0 ∧ 0 = n
  Then m = n
Proof
  Substituting 0 for m
  Substituting 0 for n
  Then 0 = 0, as desired
    := rfl

#accepts "an expression replaced in a fact too, by a cited result"
Theorem t
  Let f : ℕ → ℕ
  Suppose f 1 + f 2 ≤ 0
  Suppose f 1 + f 2 + 3 = 3
  Then f 1 + f 2 + 3 = 3
Proof
  Substituting 0 for (f 1 + f 2)
    := is_zero_of _ ‹f 1 + f 2 ≤ 0›
  Then 0 + 3 = 3, as desired
    := ‹0 + 3 = 3›

#accepts "a statement replaced by a fact"
Theorem t
  Let p, q : Prop
  Suppose p = q
  Suppose q
  Then p
Proof
  Substituting q for p
  Then q, as desired
    := ‹q›

#accepts "a statement that a rule makes of another"
Theorem t
  Let p, q : Prop
  Suppose Same p q, and call this h
  Then q
Proof
  We consider how h was derived
  Case refl
    Then p, as desired
      := ‹p›

#accepts "two variables replaced by one part of a fact"
Theorem t
  Let m, n ∈ ℕ
  Suppose (m = 0 ∧ 0 = n) ∧ 3 = 3
  Then m = n
Proof
  Substituting 0 for m and 0 for n
    := And.left ‹(m = 0 ∧ 0 = n) ∧ 3 = 3›
  Then 0 = 0, as desired
    := rfl

#accepts "two variables replaced by one that comes after them"
Theorem t
  Let k, m, n ∈ ℕ
  Suppose m = k
  Suppose k = n
  Then m = n
Proof
  Substituting k for m and k for n
    := ⟨‹m = k›, ‹k = n›⟩
  We consider the cases of k
  Case 0
    Then 0 = 0, as desired
      := rfl
  Case j + 1
    Then j + 1 = j + 1, as desired
      := rfl

#accepts "an expression and a variable replaced by a result that says more"
Theorem t
  Let f : ℕ → ℕ and n ∈ ℕ
  Suppose f 1 + n ≤ 0
  Then f 1 = n
Proof
  Substituting 0 for f 1 and 0 for n
    := are_zero_of f n ‹f 1 + n ≤ 0›
  Then 0 = 0, as desired
    := rfl

#accepts "an expression and a variable replaced by a part of a fact"
Theorem t
  Let f : ℕ → ℕ and n ∈ ℕ
  Suppose 3 ≤ 7 ∧ f 1 = 0 ∧ n = 0
  Then f 1 = n
Proof
  Substituting 0 for f 1 and 0 for n
    := ‹3 ≤ 7 ∧ f 1 = 0 ∧ n = 0›.2
  Then 0 = 0, as desired
    := rfl

#accepts "two substitutions by one reason, with another fact that has no name, before an unfolding"
Theorem t
  Let m, l, n ∈ ℕ
  Suppose m = 7 ∧ l = 0
  Suppose 0 < cut n
  Then 0 < cut n + l
Proof
  Substituting 7 for m and 0 for l
    := ‹m = 7 ∧ l = 0›
  Unfolding cut, we consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then 0 < 1 + 0, as desired
      := one_pos_of ‹n = 0›
  Case n ≠ 0
    Then 0 < n + 0, as desired
      := Nat.pos_of_ne_zero ‹n ≠ 0›

#leaves_out
  "what the reason for an equation says beside it" no_verdict "the proof goes on by the fact"
    (changing ``Rule.substitution byAReasonForMore)
  "the same, where a `let` names the reason again" no_verdict "the proof goes on by the fact"
    (changing ``Rule.substitution (byAReasonForMore · fun reason rest => do
      naming reason fun again => do rest (← mkAppM ``And.right #[again])))
  "the same, where a function has that part of the reason" no_verdict "the proof goes on by the fact"
    (changing ``Rule.substitution (byAReasonForMore · fun reason rest => do
      naming (← mkAppM ``And.right #[reason]) rest (byFunction := true)))
  "the same, where a value has the reason" no_verdict "the proof goes on by the fact"
    (changing ``Rule.substitution (byAReasonForMore · fun reason rest => do
      naming (← mkAppM ``PLift.up #[reason]) fun value => do
        rest (← mkAppM ``And.right #[← mkAppM ``PLift.down #[value]])))
  "the same, where a part of a value has the reason" no_verdict "the proof has the part"
    (changing ``Rule.substitution (byAReasonForMore · takingAPairApart))
Theorem t
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Then 0 ⋅ n = 0
Proof
  Substituting m + 1 for n
  Then 0 ⋅ (m + 1) = 0, as desired
    := zero_mul_of three_le_seven _

#leaves_out
  "an `if` that the reason for an equation decides beside it" no_verdict "the proof goes on by the fact"
    (changing ``Rule.substitution (byAReasonForMore · fun reason rest => do
      let more ← mkAppM ``And.right #[reason]
      changing ``Rule.substituted (castTo `hn (asDecided fun _ => return more)) (← rest more)))
Theorem t
  Let m, n ∈ ℕ
  Suppose 0 < n, and call this hn
  Suppose n = m + 1
  Then if 3 ≤ 7 then 0 < n else False
Proof
  Substituting m + 1 for n
  Then if 3 ≤ 7 then 0 < m + 1 else False, as desired
    := if_so three_le_seven hn
#read_as
Theorem t
  Let m, n ∈ ℕ
  Suppose 0 < n, and call this hn
  Suppose n = m + 1
  Then if 3 ≤ 7 then 0 < n else False
Proof
  Substituting m + 1 for n
  Then 0 < m + 1, as desired
    := of_same three_le_seven Iff.rfl hn

#leaves_out
  "what the reason for two equations says beside them" no_verdict "the proof goes on by the fact"
    (changing ``Rule.substitution byAReasonForMore)
Theorem t
  Let k, m, n ∈ ℕ
  Suppose n = m + 1 ∧ m = k + 1
  Then 0 ⋅ n = 0
Proof
  Substituting m + 1 for n and k + 1 for m
    := ‹n = m + 1 ∧ m = k + 1›
  Then 0 ⋅ (k + 1 + 1) = 0, as desired
    := zero_mul_of three_le_seven _

#walk_reads "what the reason of one sentence says beside its equation, in the next sentence"
    no_verdict "the proof goes on by the fact"
Theorem t
  Let m, n ∈ ℕ
  Suppose m + n ≤ 0
  Then m = n
Proof
  Substituting 0 for m and 0 for n
    := both_zero_of m n ‹m + n ≤ 0›
  Then 0 = 0, as desired
    := rfl
#read_as
Theorem t
  Let m, n ∈ ℕ
  Suppose m + n ≤ 0
  Then m = n
Proof
  Substituting 0 for m
    := (both_zero_of m n ‹m + n ≤ 0›).1
  Substituting 0 for n
  Then 0 = 0, as desired
    := rfl

#walk_reads "the same, where a `let` names the reason again"
    no_verdict "the proof goes on by the fact" with (changing ``Rule.substituted namingTheReason)
Theorem t
  Let m, n ∈ ℕ
  Suppose m + n ≤ 0
  Then m = n
Proof
  Substituting 0 for m and 0 for n
    := both_zero_of m n ‹m + n ≤ 0›
  Then 0 = 0, as desired
    := rfl
#read_as
Theorem t
  Let m, n ∈ ℕ
  Suppose m + n ≤ 0
  Then m = n
Proof
  Substituting 0 for m
    := (both_zero_of m n ‹m + n ≤ 0›).1
  Substituting 0 for n
  Then 0 = 0, as desired
    := rfl

/-! ## 7. What follows of the parts of a value -/

#accepts "how a list was derived, from its first two members"
Theorem t
  Let a, b ∈ ℕ and l ∈ List ℕ
  Suppose Ascending (a :: b :: l), and call this h
  Then a ≤ b
Proof
  We consider how h was derived
  Case cons j k m hjk hk
    Then a ≤ b, as desired
      := hjk

#accepts "how a pair was derived from another"
Theorem t
  Let a, b, c, d ∈ ℕ
  Suppose Moves (a, b) (c, d), and call this h
  Then a + b = c + d
Proof
  We consider how h was derived
  Case right j k
    Then c + 1 + b = c + (b + 1), as desired
      := by omega
  Case left j k
    Then a + (d + 1) = a + 1 + d, as desired
      := by omega

#leaves_out
  "a fact that the proof adds before what follows of a tail" no_verdict "the proof goes on by the fact"
    addingBeforeTails
Theorem t
  Let a, b ∈ ℕ and l ∈ List ℕ
  Suppose Ascending (a :: b :: l), and call this h
  Then a ≤ b
Proof
  We consider how h was derived
  Case cons j k m hjk hk
    Then a ≤ b, as desired
      := hjk

/-! ## 8. A fact in scope that equates two statements -/

#accepts "a loss of generality"
Theorem t
  Let m, n ∈ ℕ
  Suppose m = 0 ↔ n = 0
  Then 0 ⋅ n = 0
Proof
  Without loss of generality, suppose 0 < n
    := Nat.zero_mul n
  Then 0 ⋅ n = 0, as desired
    := zero_mul_of ‹0 < n› n

#accepts "the cases of an expression of which it speaks"
Theorem t
  Let m, n ∈ ℕ
  Suppose m + n = 0 ↔ m = 0
  Then 0 ⋅ (m + n) = 0
Proof
  We consider the cases of m + n
  Case 0
    Then 0 ⋅ (m + n) = 0, as desired
      := zero_mul_of ‹m + n = 0› _
  Case k + 1
    Then 0 ⋅ (m + n) = 0, as desired
      := zero_mul_of ‹m + n = k + 1› _

#accepts "how it was derived"
Theorem t
  Let p, q : Prop
  Suppose p ↔ q, and call this h
  Suppose p
  Then q
Proof
  We consider how h was derived
  Case intro there back
    Then q, as desired
      := there ‹p›

#accepts "the cases of an equivalence that an `if` asks for"
Theorem t
  Let m, n ∈ ℕ
  Then 0 ⋅ (if m = 0 ↔ n = 0 then m else n) = 0
Proof
  We consider the cases m = 0 ↔ n = 0 and ¬ (m = 0 ↔ n = 0)
  Case m = 0 ↔ n = 0
    Then 0 ⋅ m = 0, as desired
      := zero_mul_of ‹m = 0 ↔ n = 0› _
  Case ¬ (m = 0 ↔ n = 0)
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹¬ (m = 0 ↔ n = 0)› _

#accepts "the cases of an equivalence that a definition asks for"
Theorem t
  Let m, n ∈ ℕ
  Then 0 ⋅ alike m n = 0
Proof
  Unfolding alike, we consider the cases m = 0 ↔ n = 0 and ¬ (m = 0 ↔ n = 0)
  Case m = 0 ↔ n = 0
    Then 0 ⋅ m = 0, as desired
      := zero_mul_of ‹m = 0 ↔ n = 0› _
  Case ¬ (m = 0 ↔ n = 0)
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹¬ (m = 0 ↔ n = 0)› _

#accepts "the cases of an equation of statements that an `if` asks for, also in a fact"
Theorem t
  Let m, n ∈ ℕ
  Suppose 0 < (if (m = 0) = (n = 0) then n else m), and call this k
  Then 0 ⋅ (if (m = 0) = (n = 0) then m else n) = 0
Proof
  We consider the cases (m = 0) = (n = 0) and (m = 0) ≠ (n = 0)
  Case (m = 0) = (n = 0)
    Then 0 ⋅ m = 0, as desired
      := zero_mul_of ‹(m = 0) = (n = 0)› _
  Case (m = 0) ≠ (n = 0)
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹(m = 0) ≠ (n = 0)› _

#walks "a loss of generality where two cases have one proof"
Theorem t
  Let m, n ∈ ℕ
  Then 0 ⋅ n = 0
Proof
  We consider the cases of m
  In the cases zero and succ i,
    Without loss of generality, suppose 0 < n
      := Nat.zero_mul n
    Then 0 ⋅ n = 0, as desired
      := zero_mul_of ‹0 < n› n

/-! ## 9. A variable that Lean leaves in a case

Lean's `induction` leaves a variable there on which the theorem itself depends, as on a standing one, or a later value
of the induction. `wlog` binds the whole context of the case again, and that variable with it. -/

section
Throughout, let n ∈ ℕ

#accepts "a loss of generality in a case of a standing variable"
Theorem t
  Let q ∈ ℕ
  Then 0 ⋅ (n + q) = 0
Proof
  We use induction on n
  Case 0
    Then 0 ⋅ (0 + q) = 0, as desired
      := Nat.zero_mul _
  Case k + 1
    Then 0 ⋅ k = 0
      := zero_mul_of ih k
    Without loss of generality, suppose 0 < q
      := Nat.zero_mul _
    Then 0 ⋅ (k + 1 + q) = 0, as desired
      := zero_mul_of (And.intro ‹0 ⋅ k = 0› ‹0 < q›) _

end

#accepts "a loss of generality in a case of an induction on two values"
Theorem t
  Let m, n, q ∈ ℕ
  Suppose m ≤ n, and call this d
  Then 0 ⋅ (n + q) = 0
Proof
  We use induction on n and d using Nat.le_induction
  Case base
    Then 0 ⋅ (m + q) = 0, as desired
      := Nat.zero_mul _
  Case succ k e
    Then 0 ⋅ k = 0
      := zero_mul_of ih k
    Without loss of generality, suppose 0 < q
      := Nat.zero_mul _
    Then 0 ⋅ (k + 1 + q) = 0, as desired
      := zero_mul_of (And.intro ‹0 ⋅ k = 0› ‹0 < q›) _

/-! ## 10. What the proof applies to a further argument

A proof of `q → p` that is applied to one of q proves p, and one of a statement for every x that is applied to a number says
it of that. So a text that ends in the first does not say the second. A function of the proof can bind a variable for such
an argument, as Lean's `induction` does where it takes a later variable along, and then the text's part stands in it. -/

#leaves_out
  "each case of a proposition, for what the proof applies to a fact" no_verdict "the proof applies what the text proves"
    (changing ``Rule.reduced (applying `h `hq handedOn))
  "the same, cast along an equation of the statement and itself" no_verdict "the proof applies what the text proves"
    (changing ``Rule.reduced (applying `h `hq fun proof => do mkEqMPR (← mkEqRefl (← inferType proof)) proof))
  "the same, where a function makes that equation" no_verdict "the proof applies what the text proves"
    (changing ``Rule.reduced (applying `h `hq fun proof => do
      -- `mkCongrArg` would only make `rfl` of this, which is the proof before.
      let cast ← mkEqMPR (← mkAppM ``congrArg #[itself, ← mkEqRefl (← inferType proof)]) proof
      unless (cast.getArg! 2).isAppOfArity ``congrArg 6 do throwError "no function makes the equation:{indentExpr cast}"
      return cast))
  "the same, along an equation of a number and itself" no_verdict "the proof applies what the text proves"
    (changing ``Rule.reduced (applying `h `hq fun proof => do
      carried (mkNatLit 0) (.lam `n (mkConst ``Nat) (← inferType proof) .default) proof))
  "the same, along an equation of the statement and itself" no_verdict "the proof applies what the text proves"
    (changing ``Rule.reduced (applying `h `hq fun proof => do carried (← inferType proof) itself proof))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose q → p, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p, as desired
      := of_implied ‹n = 0› h hq
  Case n ≠ 0
    Then p, as desired
      := of_implied ‹n ≠ 0› h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose q → p, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q → p, as desired
      := of_same ‹n = 0› Iff.rfl h
  Case n ≠ 0
    Then q → p, as desired
      := of_same ‹n ≠ 0› Iff.rfl h

#leaves_out
  "each case of a proposition, for what holds of every number and the proof applies to one" no_verdict "the proof applies what the text proves"
    (changing ``Rule.reduced (applying `h `m handedOn))
Theorem t
  Let p : ℕ → Prop
  Let m, n ∈ ℕ
  Suppose ∀ x : ℕ, p x, and call this h
  Then p m
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p m, as desired
      := of_every ‹n = 0› h m
  Case n ≠ 0
    Then p m, as desired
      := of_every ‹n ≠ 0› h m
#read_as
Theorem t
  Let p : ℕ → Prop
  Let m, n ∈ ℕ
  Suppose ∀ x : ℕ, p x, and call this h
  Then p m
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then ∀ x : ℕ, p x, as desired
      := of_same ‹n = 0› Iff.rfl h
  Case n ≠ 0
    Then ∀ x : ℕ, p x, as desired
      := of_same ‹n ≠ 0› Iff.rfl h

#leaves_out
  "a substitution, for what the proof applies to a fact" no_verdict "the proof applies what the text proves"
    (changing ``Rule.substituted (applying `h `hq handedOn))
Theorem t
  Let p, q ∈ Prop
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Suppose q → p, and call this h
  Suppose q, and call this hq
  Then p
Proof
  Substituting m + 1 for n
  Then p, as desired
    := of_implied ‹q› h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Suppose q → p, and call this h
  Suppose q, and call this hq
  Then p
Proof
  Substituting m + 1 for n
  Then q → p, as desired
    := of_same ‹q› Iff.rfl h

#leaves_out
  "each case of an induction that takes a later variable along, for what holds of every one" no_verdict "the proof applies what the text proves"
    (ofEveryValue ``Rule.case)
Theorem t
  Let n, m ∈ ℕ
  Then 0 ⋅ (n + m) = 0
Proof
  We use induction on n, for every m
  Case 0
    Then 0 ⋅ (0 + m) = 0, as desired
      := Nat.zero_mul _
  Case k + 1
    Then 0 ⋅ (k + m) = 0
      := ih m
    Then 0 ⋅ (k + 1 + m) = 0, as desired
      := zero_mul_of this _
#read_as
Theorem t
  Let n, m ∈ ℕ
  Then 0 ⋅ (n + m) = 0
Proof
  We use induction on n, for every m
  Case 0
    Then ∀ x : ℕ, 0 ⋅ (0 + x) = 0, as desired
      := fun _ ↦ Nat.zero_mul _
  Case k + 1
    Then ∀ x : ℕ, 0 ⋅ (k + 1 + x) = 0, as desired
      := fun x ↦ zero_mul_of (ih x) _

#leaves_out
  "a case of an induction at a given index, for what the proof applies to a fact" no_verdict "the proof applies what the text proves"
    (changing ``Rule.unified (applying `h `hq handedOn))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose Ev (n + 2), and call this hn
  Suppose q → p, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We use induction on hn
  Case step m k
    Then p, as desired
      := of_implied ihk h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose Ev (n + 2), and call this hn
  Suppose q → p, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We use induction on hn
  Case step m k
    Then q → p, as desired
      := of_same ihk Iff.rfl h

#leaves_out
  "the step of a strong induction, for what the proof applies to a fact" no_verdict "the proof applies what the text proves"
    (changing ``Rule.inductionStep (applying `h `hq handedOn))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose q → p, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We use strong induction on n
  Then p, as desired
    := of_implied ih h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose q → p, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We use strong induction on n
  Then q → p, as desired
    := of_same ih Iff.rfl h

#leaves_out
  "a supposition without loss of generality, for what the proof applies to a fact" no_verdict "the proof applies what the text proves"
    (changing ``Rule.withoutLoss (applying `h `hq handedOn))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose q → p, and call this h
  Suppose q, and call this hq
  Then p
Proof
  Without loss of generality, suppose 0 < n
    := h hq
  Then p, as desired
    := of_implied ‹0 < n› h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose q → p, and call this h
  Suppose q, and call this hq
  Then p
Proof
  Without loss of generality, suppose 0 < n
    := h hq
  Then q → p, as desired
    := of_same ‹0 < n› Iff.rfl h

#leaves_out
  "an unfolding, for what the proof applies to a fact" no_verdict "the proof applies what the text proves"
    (changing ``Rule.unfolded fun e => do
      let known ← named `hq
      return mkApp (← handedOn (← mkAppM ``Rule.unfolded #[← casesImplying known e.appArg!])) known)
Theorem t
  Let q ∈ Prop
  Let n ∈ ℕ
  Suppose q, and call this hq
  Then 0 < cut n
Proof
  Unfolding cut, we consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then 0 < 1, as desired
      := one_pos_of ‹n = 0›
  Case n ≠ 0
    Then 0 < n, as desired
      := Nat.pos_of_ne_zero ‹n ≠ 0›
#read_as
Theorem t
  Let q ∈ Prop
  Let n ∈ ℕ
  Suppose q, and call this hq
  Then 0 < cut n
Proof
  Unfolding cut, we consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q → 0 < (if n = 0 then 1 else n), as desired
      := fun _ ↦ pos_of ‹n = 0›
  Case n ≠ 0
    Then q → 0 < (if n = 0 then 1 else n), as desired
      := fun _ ↦ pos_of ‹n ≠ 0›

#leaves_out
  "each case of a proposition, for an equation that a hypothesis makes of another" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castTo `hp fun _ _ => do
      mkCongrArg (← named `p) (mkApp (← handedOn (← named `h)) (← named `hq))))
  "the same, by the second part of a hypothesis" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castTo `hp fun _ _ => do
      mkCongrArg (← named `p) (mkApp (← mkAppM ``And.right #[← named `both]) (← named `hq))))
  "the same, by the first part of one" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castTo `hp fun _ _ => do
      mkCongrArg (← named `p) (mkApp (← mkAppM ``And.left #[← named `turned]) (← named `hq))))
  "the same, by a hypothesis that is cast to itself" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castTo `hp fun _ _ => do
      let h ← named `h
      mkCongrArg (← named `p) (mkApp (← mkEqMP (← mkEqRefl (← inferType h)) h) (← named `hq))))
  "the same, for an equation that a hypothesis has for every number" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (castTo `hp fun _ _ => do
      mkCongrArg (← named `p) (mkApp (← handedOn (← named `every)) (mkNatLit 0))))
Theorem t
  Let p : ℕ → Prop
  Let q ∈ Prop
  Let m, n ∈ ℕ
  Suppose q → m = 0, and call this h
  Suppose 3 ≤ 7 ∧ (q → m = 0), and call this both
  Suppose (q → m = 0) ∧ 3 ≤ 7, and call this turned
  Suppose ∀ k : ℕ, m = k, and call this every
  Suppose q, and call this hq
  Suppose p 0, and call this hp
  Then p m
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p m, as desired
      := of_implied_zero p ‹n = 0› h hq hp
  Case n ≠ 0
    Then p m, as desired
      := of_implied_zero p ‹n ≠ 0› h hq hp
#read_as
Theorem t
  Let p : ℕ → Prop
  Let q ∈ Prop
  Let m, n ∈ ℕ
  Suppose q → m = 0, and call this h
  Suppose 3 ≤ 7 ∧ (q → m = 0), and call this both
  Suppose (q → m = 0) ∧ 3 ≤ 7, and call this turned
  Suppose ∀ k : ℕ, m = k, and call this every
  Suppose q, and call this hq
  Suppose p 0, and call this hp
  Then p m
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p 0, as desired
      := of_same ‹n = 0› Iff.rfl hp
  Case n ≠ 0
    Then p 0, as desired
      := of_same ‹n ≠ 0› Iff.rfl hp

#leaves_out
  "each case of a proposition, for what a notion equates by another name for the statements" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (madeOf `hq fun goal fact proof => do
      return mkApp4 (mkConst ``Eq.mpr [.zero]) goal (← inferType fact) (← named `h) proof))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose Agree p q, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p, as desired
      := of_agreed ‹n = 0› h hq
  Case n ≠ 0
    Then p, as desired
      := of_agreed ‹n ≠ 0› h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose Agree p q, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q, as desired
      := of_same ‹n = 0› Iff.rfl hq
  Case n ≠ 0
    Then q, as desired
      := of_same ‹n ≠ 0› Iff.rfl hq

#leaves_out
  "the same, of the first statement alone" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (madeOf `hq fun goal fact proof => do
      return mkApp4 (mkConst ``Eq.mpr [.zero]) goal (← inferType fact) (← mkAppM ``eq_of_heq #[← named `h]) proof))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose AgreeAcross p q, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p, as desired
      := of_agreed_across ‹n = 0› h hq
  Case n ≠ 0
    Then p, as desired
      := of_agreed_across ‹n ≠ 0› h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose AgreeAcross p q, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q, as desired
      := of_same ‹n = 0› Iff.rfl hq
  Case n ≠ 0
    Then q, as desired
      := of_same ‹n ≠ 0› Iff.rfl hq

#leaves_out
  "each case of a proposition, for an equation of two statements, by which the proof goes on last" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (madeOf `hq fun goal fact proof => do
      return mkApp (← awaitingTheEquation goal fact proof) (← named `h)))
  "the same, where the proof hands on what awaits that equation" no_verdict "the proof has the part"
    (changing ``Rule.reduced (madeOf `hq fun goal fact proof => do
      return mkApp (← handedOn (← awaitingTheEquation goal fact proof)) (← named `h)))
  "the same, by a part of a fact" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (madeOf `hq (castByAPart fun both => do mkAppM ``And.right #[both])))
  "the same, where a `let` has that fact" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (madeOf `hq (castByAPart fun both => do mkAppM ``And.right #[← naming both pure])))
  "the same, where a function has it" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (madeOf `hq (castByAPart fun both => do
      mkAppM ``And.right #[← naming both pure (byFunction := true)])))
  "the same, with a note for Lean on what takes the part" no_verdict "the proof goes on by the fact"
    (changing ``Rule.reduced (madeOf `hq (castByAPart fun both => return noted (← mkAppM ``And.right #[both]))))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose Agree q p, and call this h
  Suppose 3 ≤ 7 ∧ Agree q p, and call this both
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p, as desired
      := of_agreeing ‹n = 0› h hq
  Case n ≠ 0
    Then p, as desired
      := of_agreeing ‹n ≠ 0› h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose Agree q p, and call this h
  Suppose 3 ≤ 7 ∧ Agree q p, and call this both
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q, as desired
      := of_same ‹n = 0› Iff.rfl hq
  Case n ≠ 0
    Then q, as desired
      := of_same ‹n ≠ 0› Iff.rfl hq

#leaves_out
  "each case of a proposition, for a split that the proof applies to a fact" saying "the proof has a case for rule hnpq, but the text gives none"
    (changing ``Rule.reduced (bySplitting id))
  "the same, where what it states mentions a loss of generality" no_verdict "the proof has the part"
    (changing ``Rule.reduced (bySplitting mentioningALoss))
  "the same, for a split that says one thing on both sides" saying "the proof has a case for rule hnpq, but the text gives none"
    (changing ``Rule.reduced (bySplittingForBoth id))
  "the same, where what that states mentions a loss of generality" no_verdict "the proof has the part"
    (changing ``Rule.reduced (bySplittingForBoth mentioningALoss))
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose q → q → p, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then p, as desired
      := of_implied_twice ‹n = 0› h hq
  Case n ≠ 0
    Then p, as desired
      := of_implied_twice ‹n ≠ 0› h hq
#read_as
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose q → q → p, and call this h
  Suppose q, and call this hq
  Then p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q → q → p, as desired
      := of_same ‹n = 0› Iff.rfl h
  Case n ≠ 0
    Then q → q → p, as desired
      := of_same ‹n ≠ 0› Iff.rfl h

#accepts "a case that proves an implication"
Theorem t
  Let p, q ∈ Prop
  Let n ∈ ℕ
  Suppose q → p, and call this h
  Then q → p
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then q → p, as desired
      := of_same ‹n = 0› Iff.rfl h
  Case n ≠ 0
    Then q → p, as desired
      := of_same ‹n ≠ 0› Iff.rfl h

#accepts "an induction that takes a later variable along"
Theorem t
  Let n, m ∈ ℕ
  Then 0 ⋅ (n + m) = 0
Proof
  We use induction on n, for every m
  Case 0
    Then 0 ⋅ (0 + m) = 0, as desired
      := Nat.zero_mul _
  Case k + 1
    Then 0 ⋅ (k + m) = 0
      := ih m
    Then 0 ⋅ (k + 1 + m) = 0, as desired
      := zero_mul_of this _

#accepts "an induction that takes a later variable along, and a fact about both"
Theorem t
  Let n, m ∈ ℕ
  Suppose m ≤ n, and call this small
  Then 0 ⋅ (n + m) = 0
Proof
  We use induction on n, for every m
  Case 0
    Then 0 ⋅ (0 + m) = 0, as desired
      := zero_mul_of small _
  Case k + 1
    Then 0 ≤ k
      := Nat.zero_le k
    Then 0 ⋅ (k + 0) = 0
      := ih this
    Then 0 ⋅ (k + 1 + m) = 0, as desired
      := zero_mul_of this _

#accepts "a case that binds a fact about its variable again"
Theorem t
  Let n ∈ ℕ
  Suppose n ≤ 7, and call this small
  Then 0 ⋅ n = 0
Proof
  We consider the cases of n
  Case 0
    Then 0 ⋅ 0 = 0, as desired
      := zero_mul_of small 0
  Case k + 1
    Then 0 ⋅ (k + 1) = 0, as desired
      := zero_mul_of small _

#accepts "a rule of a derivation that does so"
Theorem t
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Suppose n ≤ 7, and call this small
  Then 0 ⋅ n = 0
Proof
  We consider how hn was derived
  Case zero
    Then 0 ⋅ 0 = 0, as desired
      := zero_mul_of small 0
  Case step m h
    Then 0 ⋅ (m + 2) = 0, as desired
      := zero_mul_of small _

end Arta.CaseControls
