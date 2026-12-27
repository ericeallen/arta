import ArtaReader.ControlTexts

/-!
# No `Take` for a witness that the claim already names

`Then φ k, as desired` closes the goal "there exists k such that φ k" where the text has a k, which is
then the witness: no `Take k` has to say so. Any other witness is the text's to give, with `Take`.

1. A text is accepted whatever sentence introduces its k and whatever ending the claim has, where the
   statement or a claim writes the ∃. The reader, the validator and the certificate each take it.
2. A text with no k, or whose claim is about something else, or whose goal says by a definition that something
   exists, is refused, and the refusal says what to write. A text that follows the advice is accepted.
3. A proof that the kernel takes, but that has another witness, or that derives the goal from a claim
   which is not the goal, is not taken by the validator or by the certificate. The certificate derives
   each claim and compares each witness itself, but it has the letters of a goal from the validator's walk.
   They refuse the text for it, or they give no verdict, where the proof hides the witness by a step that the check
   of what a text leaves out does not know. A row says `saying` or `no_verdict` for the two.
4. A variable that the proof binds and no sentence introduces is no object of the text, whatever the proof
   calls it. A name that only a case gives, by its pattern, by a premise that it states or by its rule, closes
   a goal with its `Take` alone (`#needs_take`).

The letter is the text's. The kernel does not read the names of bound variables, and compares goals by
conversion, so a proof can record a goal with any letter, or as a definition that writes another. So each
accepted text and each refused proof is judged again with every ∃ of the proof and of the declared statement
given each letter that the proof binds (`letterings`), and the verdict must be the same. `#refuses_reread`
judges a text with the proof of another text, whose goal the kernel takes for the same.

`taking k = t` names a witness by the same letter, which is the text's too. The certificate's rows look for
it in the claim as the proof records it, so a proof that writes other letters is refused there, though its
witness be right: a text with `taking` is accepted with the reader's own proof (`#accepts_made`).
-/

namespace Arta.WitnessControls

open Lean Elab Command

-- A text here is elaborated by its control, so what is linted after the command sees no proof of it.
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option arta.names "off"

/-- How a proof can close a goal by a variable called k that is not the text's: it calls one of its own so, it defines
one, or it applies a function of one. Or a variable stands in the place of the text's k: one in which the proof binds k
again, or another, which a cast exchanges with that one, along an equation or what a function makes of one (`crossed`).
Or one stands in the place of a number that a rule binds: another number of the rule, exchanged so (`fields`), or a
number of the text's of which the text knows what the rule says of its own (`known`). -/
inductive Hiding where
  | renamed
  | defined
  | applied
  | again
  | crossed (byFunction : Bool)
  | fields
  | known
  deriving Repr

/-- Whether a variable is hidden so by an exchange of two numbers, along an equation of two statements. -/
def Hiding.exchanges : Hiding → Bool
  | .crossed _ | .fields => true
  | _ => false

/-- Whether the validator finds a variable that is hidden so. It refuses the text for the variable. But an exchange is a
step that it does not know, so there it gives no verdict. -/
def Hiding.isFound (how : Hiding) (objection : Objection) : Bool :=
  if how.exchanges then objection.doesNotKnow "the proof goes on by the fact"
  else ["is not what the goal's letter names here", "no sentence introduces"].any (objection.refuses ·)

/-- Whether `e` has a `Take`. -/
def takes (e : Expr) : Bool := (e.find? (·.isAppOf ``Rule.take)).isSome

open Meta in
/-- The step that closes the goal, that something has the `property`, by the claim about `k`. Its proof uses what
`proof` uses, or is `proof` where the property says nothing of its variable. -/
def closedAt (property proof k : Expr) : MetaM Expr := do
  let claim := property.beta #[k]
  let glue ← withLocalDeclD `h claim fun h => do
    mkLambdaFVars #[h] (← mkAppOptM ``Exists.intro #[none, property, k, h])
  let proof ← if property.bindingBody!.hasLooseBVars then mkAppM ``mul_zero_of #[proof, k] else pure proof
  mkAppM ``Rule.closesWith #[claim, glue, proof]

/-- The step that closes the goal of `take`, a `Rule.take`, by the claim about `k`. -/
def closedBy (take k : Expr) : MetaM Expr := do
  let some closes := take.appArg!.find? (·.isAppOfArity ``Rule.closes 4) | throwError "no claim follows the `Take`"
  closedAt take.getAppArgs[1]! closes.appArg! k

open Meta in
/-- `proof` where a case that closes its goal by a letter takes another number: one that the proof calls `name` and
defines before the case's mark, as what `value` makes of the number that the case has. The proof knows `fact?` of it. -/
def takingOther (name : Name) (value : Expr → MetaM Expr) (fact? : Option Name := none) (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOfArity ``Rule.case 3 && e.appArg!.isAppOfArity ``Rule.closesWith 4 do return .continue
    let #[_, goal, glue, proof] := e.appArg!.getAppArgs | return .continue
    let value ← value glue.bindingBody!.getAppArgs[2]!
    .done <$> withLetDecl name (mkConst ``Nat) value fun k => do
      let case := mkApp e.appFn! (← closedAt goal.appArg! proof k)
      let some fact := fact?.map (mkConst ·) | mkLetFVars (usedLetOnly := false) #[k] case
      let said := (← kabstract (← inferType fact) value).instantiate1 k
      withLetDecl `said said fact fun h => mkLetFVars (usedLetOnly := false) #[k, h] case)

open Meta in
/-- `proof` where a case that defines the number analyzed as its value, `m + 1`, and closes its goal by it, closes it by
`m` and defines nothing. -/
def byTheNumberBefore (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOfArity ``Rule.case 3 do return .continue
    let .letE _ _ value body _ := e.appArg! | return .continue
    let #[_, goal, _, proof] := (body.instantiate1 value).getAppArgs | return .continue
    return .done (mkApp e.appFn! (← closedAt goal.appArg! proof value.getAppArgs[4]!)))

open Meta in
/-- `proof` where each step that closes a goal by a letter takes `number?` instead, if there is one there. -/
def closingBy (number? : MetaM (Option Expr)) (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOfArity ``Rule.closesWith 4 do return .continue
    let #[_, goal, _, proof] := e.getAppArgs | return .continue
    let (some (_, property), some number) := ((← whnf goal).app2? ``Exists, ← number?) | return .continue
    return .done (← closedAt property proof number))

/-- `proof` where each step that closes a goal by a letter takes the theorem's first number instead. -/
def byTheTheorems : Expr → MetaM Expr :=
  closingBy do return (← getLCtx).findDecl? fun d => if d.type.isConstOf ``Nat then some d.toExpr else none

open Meta in
/-- `proof` where the number n that the text has is bound again before a derivation is taken apart, and each step there
that closes a goal by a letter takes that one. -/
def byTheNumberAgain (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOf ``Ev.casesOn do return .continue
    let some n := (← getLCtx).findFromUserName? `n | return .continue
    .done <$> withLocalDeclD `n n.type fun again => do
      return mkApp (← mkLambdaFVars #[again] (← closingBy (return some again) e)) n.toExpr)

open Meta in
/-- `proof` where the number k that a replay binds is bound again around each case. -/
def againInReplay (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOfArity ``Rule.case 3 do return .continue
    let some k := (← getLCtx).findFromUserName? `k | return .continue
    unless k.isLet do return .continue
    .done <$> withLocalDeclD `k k.type fun again => do
      return mkApp (← mkLambdaFVars #[again] (e.replaceFVar k.toExpr again)) k.toExpr)

/-- The number after a number, and the one after that. -/
def next (n : Expr) : MetaM Expr := Meta.mkAppM ``HAdd.hAdd #[n, mkNatLit 1]
def afterNext (n : Expr) : MetaM Expr := Meta.mkAppM ``HAdd.hAdd #[n, mkNatLit 2]

/-- The latest variable that is bound here with a type that `fits`. -/
def theLatest? (fits : Expr → Bool) : MetaM (Option Expr) := do
  return (← getLCtx).foldl (init := none) fun latest? d => if fits d.type && !d.isLet then some d.toExpr else latest?

/-- The latest number that is bound here, which a rule binds. -/
def theRules? : MetaM (Option Expr) := theLatest? (·.isConstOf ``Nat)

/-- `proof` where each step that closes a goal by a letter takes the latest number that is bound there, a rule's own. -/
def byTheRules : Expr → MetaM Expr := closingBy theRules?

/-- What a proof does with the facts that a rule states alike of its two numbers: nothing; it hides what the rule says of
the second (`Veiled`); or it binds them again, the first after the second. -/
inductive OfTwo where
  | stated
  | veiled
  | exchanged

open Meta in
/-- `proof` where a rule that says the same of its two numbers closes a goal by the first of them for the second. -/
def ofTheFirstOfTwo (how : OfTwo) (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isLambda do return .continue
    let made? ← lambdaBoundedTelescope e 4 fun xs body => do
      let #[a, b, ha, hb] := xs | return none
      let (said, saidToo) := (← inferType ha, ← inferType hb)
      unless said.containsFVar a.fvarId! && saidToo == said.replaceFVar a b do return none
      let body ← closingBy (return some a) body
      match how with
      | .stated => some <$> mkLambdaFVars xs body
      | .veiled => withLocalDeclD `second (mkApp (mkConst ``Veiled) saidToo) fun veiled => do
          some <$> mkLambdaFVars #[a, b, ha, veiled] (body.replaceFVar hb veiled)
      | .exchanged => withLocalDeclsDND #[(`second, saidToo), (`first, said)] fun again => do
          let within ← mkLambdaFVars again (body.replaceFVars #[hb, ha] again)
          some <$> mkLambdaFVars xs (mkApp2 within hb ha)
    return made?.elim .continue .done)

open Meta in
/-- `proof` where each `Take` of the text's n takes the latest number that is bound there instead, a rule's own. -/
def takingTheRules (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOfArity ``Rule.take 4 do return .continue
    let (some n, some number) := ((← getLCtx).findFromUserName? `n, ← theRules?) | return .continue
    unless e.appFn!.appArg! == n.toExpr do return .continue
    return .done (e.replaceFVar n.toExpr number))

open Meta in
/-- `proof` where the case of a rule that says the same of its two numbers takes the first for the second, behind what
`moving` makes there of the two numbers, of what the rule says of them, and of the case. -/
def takingTheFirst (moving : Array Expr → Expr → MetaM Expr) (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isLambda do return .continue
    let made? ← lambdaBoundedTelescope e 4 fun xs body => do
      let #[a, b, ha, hb] := xs | return none
      let said ← inferType ha
      unless said.containsFVar a.fvarId! && (← inferType hb) == said.replaceFVar a b do return none
      some <$> (mkLambdaFVars xs =<< Meta.transform body (pre := fun e => do
        unless e.isAppOfArity ``Rule.case 3 do return .continue
        .done <$> moving xs (e.replaceFVar b a)))
    return made?.elim .continue .done)

open Meta in
/-- `e` where a cast of a number along itself passes the number `b`, and what `hb` says of it, on to a function that binds
them again. -/
def passingOn (b hb e : Expr) : MetaM Expr := do
  let made ← withLocalDeclD `c (← inferType b) fun c => do
    withLocalDeclD `hc ((← inferType hb).replaceFVar b c) fun hc => mkLambdaFVars #[c, hc] e
  let five := mkNatLit 5
  let motive := mkLambda `x .default (mkConst ``Nat) (← inferType made)
  return mkAppN (← mkAppOptM ``Eq.ndrec #[none, five, motive, made, five, ← mkEqRefl five]) #[b, hb]

open Meta in
/-- `e` cast along `equation`, which says what the variable `x` is. -/
def alongEquation (x equation e : Expr) : MetaM Expr := do
  let some (_, value, _) := (← inferType equation).eq? | throwError "this is no equation:{indentExpr equation}"
  mkAppOptM ``Eq.ndrec #[none, value, mkLambda `x .default (← inferType x) (← inferType e), e, x, equation]

/-- The latest equation that is bound here, of which the right side speaks of the number `b`. -/
def theSum (b : Expr) : MetaM Expr := do
  let some sum ← theLatest? fun type => type.eq?.any fun (_, _, right) => right.containsFVar b.fvarId!
    | throwError "the case has no equation of {b}"
  return sum

open Meta in
/-- What the numbers `a` and `b` of a case give for `n - a = b`, where the case knows that n is their sum. -/
def asTheRest (a b : Expr) : MetaM Expr := do
  mkAppM ``Nat.sub_eq_of_eq_add #[← mkEqTrans (← theSum b) (← mkAppM ``Nat.add_comm #[a, b])]

open Meta in
/-- `b = b`, which follows of the equation of the case that says no more than `b + 1 = b + 1`. -/
def ofItself (b : Expr) : MetaM Expr := do mkAppM ``Nat.succ.inj #[← theSum b]

open Meta in
/-- A proof of the goal of `e`, that some product with 0 is 0, by the number `a`, with no mark. -/
def withoutMarks (a e : Expr) : MetaM Expr := do
  mkAppOptM ``Exists.intro #[none, (← inferType e).appArg!, a, ← mkAppM ``Nat.mul_zero #[a]]

/-- The theorem's n. -/
def theorems? : MetaM (Option Expr) := do
  return (← getLCtx).findDecl? fun d => if d.userName == `n then some d.toExpr else none

open Meta in
/-- `proof` where what `rule` makes, if a step in it closes a goal by a letter, is cast along the equation of a variable
with itself, of the theorem's n or of another one. The cast gives it the value that it is. -/
def alongItself (rule : Name) (proof : Expr) (x? : MetaM (Option Expr) := theorems?) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOf rule && (e.find? (·.isAppOf ``Rule.closesWith)).isSome do return .continue
    unless ← isProof e do return .continue
    let some x ← x? | return .continue
    return .done (← alongEquation x (← mkEqRefl x) e))

open Meta in
/-- `proof` where a case of the rule `Last` keeps the rule's second number beside the theorem's n, though the two are equal,
and closes its goal by it. -/
def keepingBoth (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOfArity ``Last.casesOn 6 do return .continue
    let args := e.getAppArgs
    -- The rule's two numbers and two facts, and the equations of the second number and of the fact taken apart.
    let case ← forallBoundedTelescope (← inferType args[3]!) (some 6) fun xs goal => do
      let some (_, property) := goal.app2? ``Exists | throwError "nothing is said to exist"
      let closed ← closedAt property (← mkAppM ``Nat.zero_le #[xs[0]!]) xs[1]!
      mkLambdaFVars xs (← mkAppOptM ``Rule.case #[mkNatLit 0, goal, closed])
    return .done (mkAppN e.getAppFn (args.set! 3 case)))

open Meta in
/-- `proof` where a case does not bind again the first fact that it restates, and closes its goal by the first number of
its rule. -/
def restatingLess (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    let #[type, value, .lam x τ (.forallE _ _ rest _) info, .lam _ _ case _, other, equation, _, fact] := e.getAppArgs
      | return .continue
    unless e.isAppOf ``Eq.ndrec do return .continue
    let numbers := (← getLCtx).foldl (init := #[]) fun xs d => if d.type.isConstOf ``Nat then xs.push d.toExpr else xs
    let case ← closingBy (return numbers[1]?) (case.lowerLooseBVars 1 1)
    return .done (mkAppN e.getAppFn #[type, value, .lam x τ (rest.lowerLooseBVars 1 1) info, case, other, equation, fact]))

/-- `proof`, which binds a number first, and then another or a fact, where what it says of the second speaks of the
first. -/
def ofTheFirst (proof : Expr) : Expr :=
  let number := mkConst ``Nat
  match proof with
  | .lam q type (.lam n said body info') info =>
    let (level, sort) := if said == number then (Level.succ .one, mkSort .one) else (.one, mkSort .zero)
    let speaking := mkApp4 (mkConst ``Function.const [level, .one]) sort number said (.bvar 0)
    .lam q type (.lam n speaking body info') info
  | proof => proof

open Meta in
/-- `proof` where what `rule` marks, an analysis or a substitution, is of `other` instead of `value`, which is the same by
definition. A substitution then restates nothing. -/
def ofAnother (rule value other : Name) (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOf rule do return .continue
    let scope ← getLCtx
    let (some x, some y) := (scope.findFromUserName? value, scope.findFromUserName? other) | return .continue
    let instead (e : Expr) := mkAppN e.getAppFn (e.getAppArgs.map fun a => if a == x.toExpr then y.toExpr else a)
    if let some rest := e.find? (·.isAppOfArity ``Rule.substituted 2) then
      return .done (mkApp (instead e.appFn!) rest)
    let eliminators := [``Nat.casesAuxOn, ``Nat.recAux, ``Ev.casesOn]
    return .done <| (instead e).replace fun e => if eliminators.any e.isAppOf then some (instead e) else none)

/-- `proof` where no case defines the number that the cases are of as its value. -/
def definingNone (proof : Expr) : MetaM Expr :=
  Core.transform proof (post := fun e => do
    unless e.isAppOfArity ``Rule.case 3 do return .done e
    let .letE _ _ value body _ := e.appArg! | return .done e
    return .done (mkApp e.appFn! (body.instantiate1 value)))

open Meta in
/-- `proof` where the cases of a number do not bind again the fact that it is at least 0, which each case proves of its
own value. -/
def droppingTheFact (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOfArity ``Nat.casesAuxOn 5 do return .continue
    let #[motive, q, zero, succ, _] := e.getAppArgs | return .continue
    let known (n : Expr) : MetaM Expr := mkAppM ``Nat.zero_le #[n]
    let motive ← lambdaTelescope motive fun xs body => do
      mkLambdaFVars xs (body.bindingBody!.instantiate1 (← known xs[0]!))
    let succ ← withLocalDeclD `n (mkConst ``Nat) fun n => do
      mkLambdaFVars #[n] (mkApp (mkApp succ n).headBeta (← known (← next n))).headBeta
    let zero := (mkApp zero (← known (mkNatLit 0))).headBeta
    return .done (← mkAppOptM ``Nat.casesAuxOn #[motive, q, zero, succ]))

open Meta in
/-- `proof` without each `Take` of a variable: that variable closes the goal. -/
def takingNone (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOfArity ``Rule.take 4 do return .continue
    let witness := e.appFn!.appArg!
    unless witness.isFVar do return .continue
    return .done (← closedBy e witness))

open Meta in
/-- A proof of `∀ xs, goal` by `made`, which binds the first two of the variables `xs` in the other order, cast along the
equation of the two statements, or along what a function makes of that equation (`byFunction`). -/
def crossedBy (byFunction : Bool) (xs : Array Expr) (goal made : Expr) : MetaM Expr := do
  let ys := (xs.set! 0 xs[1]!).set! 1 xs[0]!
  let (mine, its) := (← mkForallFVars ys goal, ← mkForallFVars xs goal)
  let there ← withLocalDeclD `f mine fun f => do mkLambdaFVars (#[f] ++ xs) (mkAppN f ys)
  let back ← withLocalDeclD `f its fun f => do mkLambdaFVars (#[f] ++ ys) (mkAppN f xs)
  let itself := mkLambda `p .default (mkSort .zero) (.bvar 0)
  if byFunction then
    let same ← mkAppM ``propext #[← mkAppM ``Iff.intro #[back, there]]
    mkAppOptM ``Eq.mpr #[its, mine, ← mkAppM ``congrArg #[itself, same], made]
  else
    let same ← mkAppM ``propext #[← mkAppM ``Iff.intro #[there, back]]
    mkAppOptM ``Eq.ndrec #[none, mine, itself, made, its, same]

open Meta in
/-- `e`, a part of a proof, without its last `Take`: a number called k closes the goal, `k?`, or else the one that is
hidden at the place number `place` on the way there. The state counts the places passed. -/
partial def closedByHidden (how : Hiding) (place : Nat) (e : Expr) (k? : Option Expr := none) :
    StateRefT Nat MetaM Expr := do
  unless takes e do return e
  if e.isAppOf ``Rule.take then return ← k?.elim (pure e) (closedBy e ·)
  let number := mkConst ``Nat
  let scope ← getLCtx
  let has (name : Name) : Bool := (scope.findFromUserName? name).isSome
  let fits ← match how, e with
    | .renamed, .lam _ type .. => pure (type == number)
    | .fields, .lam _ type (.lam _ type' ..) _ => pure (type == number && type' == number)
    | .renamed, _ | .fields, _ => pure false
    | .again, _ | .crossed _, _ => pure (has `k && (e.isApp || e.isLambda)) <&&> isProof e
    | .known, _ => pure (has `hq && (e.isApp || e.isLambda)) <&&> isProof e
    | .defined, _ | .applied, _ => pure (e.isApp || e.isLambda) <&&> isProof e
  let here ← if fits then modifyGet fun passed => (passed == place, passed + 1) else pure false
  match how, here, e with
  | .again, true, _ => do
    let k := (← getLocalDeclFromUserName `k).toExpr
    withLocalDeclD `k number fun again => do
      return mkApp (← mkLambdaFVars #[again] (← closedByHidden how place e (some again))) k
  | .crossed byFunction, true, _ => do
    -- The first of the two numbers is 5, as the proof knows, and stands in the place of k.
    let (k, five) := ((← getLocalDeclFromUserName `k).toExpr, mkNatLit 5)
    withLocalDeclsDND #[(`first, number), (`second, number)] fun xs => do
    withLocalDeclD `known (← mkEq xs[0]! five) fun known => do
      let made ← mkLambdaFVars (xs.push known) (← closedByHidden how place e (some xs[0]!))
      let cast ← crossedBy byFunction #[xs[1]!, xs[0]!, known] (← inferType e) made
      return mkAppN cast #[k, five, ← mkEqRefl five]
  | .fields, true, _ => lambdaBoundedTelescope e 2 fun xs body => do
      let made ← mkLambdaFVars xs.reverse (← closedByHidden how place body (some xs[1]!))
      crossedBy true xs (← inferType body) made
  | .known, true, _ => do
    let (q, hq) := ((← getLocalDeclFromUserName `q).toExpr, ← getLocalDeclFromUserName `hq)
    withLocalDeclD `q number fun again => withLocalDeclD `hq (hq.type.replaceFVar q again) fun known => do
      return mkAppN (← mkLambdaFVars #[again, known] (← closedByHidden how place e (some again))) #[q, hq.toExpr]
  | .defined, true, _ =>
    withLetDecl `k number (mkNatLit 5) fun k => do mkLetFVars #[k] (← closedByHidden how place e (some k))
  | .applied, true, _ => withLocalDeclD `k number fun k => do
      return mkApp (← mkLambdaFVars #[k] (← closedByHidden how place e (some k))) (mkNatLit 5)
  | _, _, .lam name type body info => withLocalDecl (if here then `k else name) info type fun x => do
      mkLambdaFVars #[x] (← closedByHidden how place (body.instantiate1 x) (if here then some x else k?))
  | _, _, .letE name type value body _ => withLetDecl name type value fun x => do
      mkLetFVars (usedLetOnly := false) #[x] (← closedByHidden how place (body.instantiate1 x) k?)
  | _, _, .app f a =>
    if takes a then return .app f (← closedByHidden how place a k?) else return .app (← closedByHidden how place f k?) a
  | _, _, .mdata data e => return .mdata data (← closedByHidden how place e k?)
  | _, _, _ => return e

/-- The second text, which has no `Take` at the end, is not taken with the proof of the first, wherever that proof hides
a variable called k in its place (`closedByHidden`), in each of the ways `hows`. Both checks object everywhere, and the
validator finds the variable somewhere (`Hiding.isFound`). It refuses the text everywhere but at an exchange. If
`noVerdict`, the variable can also stand where Lean's tactics made the proof. Then neither check knows the step, and
there is no verdict. -/
def refusesHidden (what : StrLit) (hows : List Hiding) (noVerdict : Bool) (made text : Syntax) : CommandElabM Unit := do
  match ← proved made with
  | .error errors => verdict what s!"the reader says {errors}"
  | .ok info =>
    let made ← objectionsTo made info
    unless made matches ([], []) do return ← verdict what s!"the first text is refused: {made}"
    let objects (said : List Objection) : Bool := !said.isEmpty && said.all fun said => said.refuses || said.doesNotKnow
    let mut notKnown := []
    for how in hows do
      let mut said := []
      for place in [:200] do
        let (value, places) ← liftTermElabM <| (closedByHidden how place info.value).run 0
        if places ≤ place then break
        let (validator, certificate) ← objectionsTo text { info with value }
        unless objects validator && objects certificate do
          return ← verdict what s!"a variable is {repr how} at place {place}, and the validator says {validator}; \
            the certificate, {certificate}"
        said := said ++ validator
      unless said.any how.isFound do
        return ← verdict what s!"the variable is found in no proof where one is {repr how}: {said}"
      unless how.exchanges do notKnown := notKnown ++ said.filter (·.doesNotKnow)
    if noVerdict && notKnown.isEmpty then return ← verdict what "the validator refuses the text everywhere"
    if !noVerdict && !notKnown.isEmpty then return ← verdict what s!"the validator gives no verdict: {notKnown}"
    verdict what none

elab "#refuses_hidden " what:str noVerdict:(" no_verdict")? made:command "#read_as " text:command : command =>
  refusesHidden what [.renamed, .defined, .applied] noVerdict.isSome made text

/-- The same for a text that calls a variable k itself, by which it closes the goal: the proof may call that one so,
and no other. -/
elab "#refuses_beside " what:str noVerdict:(" no_verdict")? made:command "#read_as " text:command : command =>
  refusesHidden what [.defined, .applied] noVerdict.isSome made text

/-- The same for a text that closes the goal by its own k, in the place of which the proof has another variable. -/
elab "#refuses_in_place " what:str noVerdict:(" no_verdict")? made:command "#read_as " text:command : command =>
  refusesHidden what [.again, .crossed false, .crossed true] noVerdict.isSome made text

/-- The same where k is the first number that a rule binds. -/
elab "#refuses_field " what:str noVerdict:(" no_verdict")? made:command "#read_as " text:command : command =>
  refusesHidden what [.fields] noVerdict.isSome made text

/-- The same where k is a number of which the case states a premise, and the text knows that of its number q too, by hq. -/
elab "#refuses_known " what:str noVerdict:(" no_verdict")? made:command "#read_as " text:command : command =>
  refusesHidden what [.known] noVerdict.isSome made text

/-! ## 1. The object that the goal's letter names -/

#accepts "chosen"
Theorem chosen
  Let n ∈ ℕ
  Suppose there exists j ∈ ℕ such that n = j + j
  Then there exists k ∈ ℕ such that n = 2 ⋅ k
Proof
  Choose k ∈ ℕ such that n = k + k
    := ‹∃ j : ℕ, n = j + j›
  Hence n = 2 ⋅ k, as desired
    := by omega

#accepts "defined"
Theorem defined
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n < k
Proof
  Define k = n + 1
  Then n < k, as desired
    := Nat.lt_succ_self n

#accepts "the statement's own"
Theorem statements_own
  Let k ∈ ℕ
  Suppose 0 < k
  Then there exists k ∈ ℕ such that 0 < k
Proof
  Then 0 < k, as desired
    := ‹0 < k›

#accepts "two at once"
Theorem two_at_once
  Let n ∈ ℕ
  Then there exist a, b ∈ ℕ such that a ≤ n ∧ n ≤ b
Proof
  Define a = n
  Define b = n
  Then a ≤ n ∧ n ≤ b, as desired
    := ⟨Nat.le_refl n, Nat.le_refl n⟩

#accepts "the quantifier's sign"
Theorem sign
  ∀ n : ℕ, ∃ a : ℕ, ∃ b : ℕ, a ≤ n ∧ n ≤ b
Proof
  Let n ∈ ℕ
  Define b = n
  Define a = n
  Then a ≤ n ∧ n ≤ b, as desired
    := ⟨Nat.le_refl n, Nat.le_refl n⟩

#accepts "with its bound"
Theorem with_its_bound
  Let n ∈ ℕ
  Then there exists k > n such that k ≤ n + 1
Proof
  Define k = n + 1
  Then k > n ∧ k ≤ n + 1, as desired
    := ⟨Nat.lt_succ_self n, Nat.le_refl (n + 1)⟩

#accepts "its bound known"
Theorem bound_known
  Let n ∈ ℕ
  Then there exists k > n such that k ≤ n + 2
Proof
  Define k = n + 1
  Then k > n
    := Nat.lt_succ_self n
  Then k ≤ n + 2, as desired
    := Nat.le_succ (n + 1)

#accepts "the letter h"
Theorem letter_h
  Let n ∈ ℕ
  Then there exists h ∈ ℕ such that n ≤ h
Proof
  Define h = n
  Then n ≤ h, as desired
    := Nat.le_refl n

#accepts "the only one"
Theorem only_one
  Let n ∈ ℕ
  Then there exists a unique k ∈ ℕ such that k + 1 = n + 1
Proof
  Define k = n
  Then for every j ∈ ℕ, if j + 1 = n + 1, then j = k
    := fun _ same ↦ Nat.succ.inj same
  Then k + 1 = n + 1, as desired
    := rfl

#accepts "the only one, by its sign"
Theorem only_one_sign
  ∀ n : ℕ, ∃! k : ℕ, k + 1 = n + 1
Proof
  Let n ∈ ℕ
  Define k = n
  Then for every j ∈ ℕ, if j + 1 = n + 1, then j = k
    := fun _ same ↦ Nat.succ.inj same
  Then k + 1 = n + 1, as desired
    := rfl

#accepts "completing the proof"
Theorem completing
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n < k
Proof
  Define k = n + 1
  Then n < k, completing the proof
    := Nat.lt_succ_self n

#accepts "concluding an implication"
Theorem concluding
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j + j;
    (b) there exists k ∈ ℕ such that n = 2 ⋅ k
Proof
  First suppose (a) holds
    Choose k ∈ ℕ such that n = k + k
      := ‹∃ j : ℕ, n = j + j›
    Hence n = 2 ⋅ k, proving that (a) implies (b)
      := by omega
  Conversely, suppose (b) holds
    Choose j ∈ ℕ such that n = 2 ⋅ j
      := ‹∃ k : ℕ, n = 2 ⋅ k›
    Hence n = j + j, proving that (b) implies (a)
      := by omega

#accepts "a fact that concludes an implication"
Theorem last_fact
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j + j;
    (b) there exists k ∈ ℕ such that n = 2 ⋅ k
Proof
  First suppose (a) holds
    Choose k ∈ ℕ such that n = k + k
      := ‹∃ j : ℕ, n = j + j›
    Hence n = 2 ⋅ k
      := by omega
    This completes the proof that (a) implies (b)
  Conversely, suppose (b) holds
    Choose j ∈ ℕ such that n = 2 ⋅ j
      := ‹∃ k : ℕ, n = 2 ⋅ k›
    Hence n = j + j
      := by omega
    This completes the proof that (b) implies (a)

#accepts "a claim within the proof"
Theorem within
  Let n ∈ ℕ
  Then n < n + 2
Proof
  We claim that there exists k ∈ ℕ such that n < k ∧ k < n + 2
    Define k = n + 1
    Then n < k ∧ k < n + 2, as desired
      := ⟨Nat.lt_succ_self n, Nat.lt_succ_self (n + 1)⟩
  Choose m ∈ ℕ such that n < m ∧ m < n + 2
    := this
  Hence n < n + 2, as desired
    := this.1.trans this.2

#accepts "in a replay"
Theorem replayed
  Let m, n ∈ ℕ
  Then (there exists k ∈ ℕ such that m < k) ∧ (there exists k ∈ ℕ such that n < k)
Proof
  We claim that there exists k ∈ ℕ such that m < k
    Define k = m + 1
    Then m < k, as desired
      := Nat.lt_succ_self m
  Similarly, there exists k ∈ ℕ such that n < k
  Hence (there exists k ∈ ℕ such that m < k) ∧ (there exists k ∈ ℕ such that n < k), as desired
    := ⟨‹∃ k : ℕ, m < k›, ‹∃ k : ℕ, n < k›⟩

#accepts "in a replay for a claim that writes another letter"
Theorem replayed_other
  Let m, n ∈ ℕ
  Then (there exists k ∈ ℕ such that m < k) ∧ (there exists j ∈ ℕ such that n < j)
Proof
  We claim that there exists k ∈ ℕ such that m < k
    Define k = m + 1
    Then m < k, as desired
      := Nat.lt_succ_self m
  Similarly, there exists j ∈ ℕ such that n < j
  Hence (there exists k ∈ ℕ such that m < k) ∧ (there exists j ∈ ℕ such that n < j), as desired
    := ⟨‹∃ k : ℕ, m < k›, ‹∃ j : ℕ, n < j›⟩

#accepts "the rest of the goal, after its first letter"
Theorem rest_of_goal
  Let a ∈ ℕ
  Then ∃ a b : ℕ, a ≤ b
Proof
  Then ∃ b : ℕ, a ≤ b, as desired
    := ⟨a, Nat.le_refl a⟩

#accepts "the rest of the goal, after its first letter and a known part"
Theorem rest_known
  Let n ∈ ℕ
  Then ∃ a : ℕ, a = n ∧ ∃ b : ℕ, a < b
Proof
  Define a = n
  Then a = n
    := rfl
  Then ∃ b : ℕ, a < b, as desired
    := ⟨a + 1, Nat.lt_succ_self a⟩

#accepts "the letter that a Lean header writes"
theorem lean_header (k : ℕ) : ∃ k : ℕ, k * 0 = 0 := by
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k

/-! ### The letter lasts through each sentence that changes the goal -/

#accepts "the goal restated"
Theorem restated
  Let n ∈ ℕ
  Then IsDouble (n + n)
Proof
  We need to show that there exists k ∈ ℕ such that n + n = 2 ⋅ k
  Define k = n
  Then n + n = 2 ⋅ k, as desired
    := (Nat.two_mul n).symm

#accepts "the goal reduced"
Theorem reduced
  Let n ∈ ℕ
  Then n < n + 2
Proof
  It suffices to show that there exists k ∈ ℕ such that n < k ∧ k < n + 2
    := lt_of_between
  Define k = n + 1
  Then n < k ∧ k < n + 2, as desired
    := ⟨Nat.lt_succ_self n, Nat.lt_succ_self (n + 1)⟩

#accepts "the second part, the first being known"
Theorem second_remains
  Let n ∈ ℕ
  Suppose 0 < n
  Then 0 < n ∧ (there exists k ∈ ℕ such that n < k)
Proof
  It remains to show that there exists k ∈ ℕ such that n < k
  Define k = n + 1
  Then n < k, as desired
    := Nat.lt_succ_self n

#accepts "the first part, the second being known"
Theorem first_remains
  Let n ∈ ℕ
  Suppose 0 < n
  Then (there exists k ∈ ℕ such that n < k) ∧ 0 < n
Proof
  It remains to show that there exists k ∈ ℕ such that n < k
  Define k = n + 1
  Then n < k, as desired
    := Nat.lt_succ_self n

#accepts "labeled parts"
Theorem labeled_parts
  Let n ∈ ℕ
  Then
    (a) there exists j ∈ ℕ such that n < j;
    (b) there exists k ∈ ℕ such that n ≤ k
Proof
  (a) Define j = n + 1
  Then n < j, as desired
    := Nat.lt_succ_self n
  (b) Define k = n
  Then n ≤ k, as desired
    := Nat.le_refl n

#accepts "each part as its aim"
Theorem aims
  Let n ∈ ℕ
  Then (there exists j ∈ ℕ such that n < j) ∧ (there exists k ∈ ℕ such that n ≤ k)
Proof
  To prove that there exists j ∈ ℕ such that n < j, let j = n + 1
    Then n < j, as desired
      := Nat.lt_succ_self n
  Define k = n
  Then n ≤ k, as desired
    := Nat.le_refl n

#accepts "both directions"
Theorem both_directions
  Let n ∈ ℕ
  Then (∃ j : ℕ, j < n) ↔ ∃ k : ℕ, n = k + 1
Proof
  First suppose ∃ j : ℕ, j < n
    Choose j ∈ ℕ such that j < n
      := this
    Define k = n - 1
    Then n = k + 1, as desired
      := by omega
  Conversely, suppose ∃ k : ℕ, n = k + 1
    Choose k ∈ ℕ such that n = k + 1
      := this
    Define j = k
    Then j < n, as desired
      := by omega

#accepts "under a supposition"
Theorem supposing
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, n = k + 1
Proof
  Let n ∈ ℕ
  Suppose 0 < n
  Define k = n - 1
  Then n = k + 1, as desired
    := by omega

#accepts "for a member of a set"
Theorem member
  ∀ n ∈ Set.Ioi (0 : ℕ), ∃ k : ℕ, n = k + 1
Proof
  Let n ∈ Set.Ioi (0 : ℕ)
  Then 0 < n
    := ‹n ∈ Set.Ioi 0›
  Define k = n - 1
  Then n = k + 1, as desired
    := by omega

#accepts "after a `Take`"
Theorem after_take
  Let n ∈ ℕ
  Then ∃ a : ℕ, ∃ b : ℕ, a ≤ n ∧ n ≤ b
Proof
  Take n
  Define b = n
  Then n ≤ n ∧ n ≤ b, as desired
    := ⟨Nat.le_refl n, Nat.le_refl n⟩

#accepts "after a `Take` with a bound"
Theorem after_bound
  Let n ∈ ℕ
  Then ∃ a ≥ n, ∃ b : ℕ, a ≤ b
Proof
  Take n
    := Nat.le_refl n
  Define b = n
  Then n ≤ b, as desired
    := Nat.le_refl n

#accepts "after a `Take` of the only one"
Theorem after_only_one
  ∃! a : ℕ, ∃ b : ℕ, a + b = 0
Proof
  Take 0
  Define b = 0
  Then 0 + b = 0, as desired
    := rfl
  Then for every y ∈ ℕ, if there exists b ∈ ℕ such that y + b = 0, then y = 0, as desired
    := fun _ ↦ zero_of_sum

#accepts "a case, the other settled"
Theorem case_supposed
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k ∧ 0 < k
Proof
  If n = 0, then there exists k ∈ ℕ such that n ≤ k ∧ 0 < k
    := ⟨n + 1, Nat.le_succ n, Nat.succ_pos n⟩
  Now suppose n ≠ 0
    := by inspection
    Define k = n
    Then n ≤ k ∧ 0 < k, as desired
      := by omega

#accepts "a case of two"
Theorem case_of_two
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k ∧ 0 < k
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Define k = n + 1
    Then n ≤ k ∧ 0 < k, as desired
      := by omega
  Case n ≠ 0
    Define k = n
    Then n ≤ k ∧ 0 < k, as desired
      := by omega

#accepts "the cases of an induction"
Theorem by_induction
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n < k
Proof
  We use induction on n
  Case 0
    Define k = 1
    Then 0 < k, as desired
      := Nat.one_pos
  Case m + 1
    By the induction hypothesis, choose j ∈ ℕ such that m < j
      := this
    Define k = j + 1
    Then m + 1 < k, as desired
      := by omega

#accepts "a strong induction"
Theorem by_strong_induction
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n < k
Proof
  We use strong induction on n
  If n = 0, then there exists k ∈ ℕ such that n < k
    := ⟨n + 1, Nat.lt_succ_self n⟩
  Now suppose n ≠ 0
    := by inspection
    Then n - 1 < n
      := by omega
    By the induction hypothesis, choose j ∈ ℕ such that n - 1 < j
      := ih (n - 1) this
    Define k = j + 1
    Then n < k, as desired
      := by omega

#accepts "an induction with its motive stated"
Theorem stated_motive
  Let n ∈ ℕ
  Suppose 1 ≤ n
  Then there exists k ∈ ℕ such that n < k
Proof
  We use induction on i, proving ∃ k : ℕ, i < k for i = 1, …, n
  Case 1
    Define k = 2
    Then 1 < k, as desired
      := Nat.one_lt_two
  Case i + 1
    Choose j ∈ ℕ such that i < j
      := ‹∃ k : ℕ, i < k›
    Define k = j + 1
    Then i + 1 < k, as desired
      := by omega
  Then there exists k ∈ ℕ such that n < k, as desired
    := this ‹1 ≤ n›

#accepts "without loss of generality"
Theorem no_loss
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k ∧ 0 < k
Proof
  Without loss of generality, suppose 0 < n
    := ⟨n + 1, Nat.le_succ n, Nat.succ_pos n⟩
  Define k = n
  Then n ≤ k ∧ 0 < k, as desired
    := ⟨Nat.le_refl n, ‹0 < n›⟩

#accepts "after a substitution"
Theorem after_substitution
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Then there exists k ∈ ℕ such that n < k
Proof
  Substituting m + 1 for n
  Define k = m + 2
  Then m + 1 < k, as desired
    := Nat.lt_succ_self (m + 1)

#accepts "the cases of a derivation"
Theorem by_derivation
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then there exists k ∈ ℕ such that n = 2 ⋅ k
Proof
  We consider how hn was derived
  Case zero
    Define k = 0
    Then 0 = 2 ⋅ k, as desired
      := rfl
  Case step m hm
    Choose j ∈ ℕ such that m = 2 ⋅ j
      := ev_double hm
    Define k = j + 1
    Then m + 2 = 2 ⋅ k, as desired
      := by omega

#accepts "the cases of a computation"
Theorem by_computation
  Let m, n ∈ ℕ
  Then there exists k ∈ ℕ such that pick m n ≤ k
Proof
  We consider how pick m n was computed
  Case 0, n
    Define k = n
    Then n ≤ k, as desired
      := Nat.le_refl n
  Case m + 1, n
    Define k = m + n
    Then m + n ≤ k, as desired
      := Nat.le_refl (m + n)

#accepts "the cases of an unfolding"
Theorem by_unfolding
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that cut n ≤ k
Proof
  Unfolding cut, we consider the cases n = 0 and n ≠ 0
  Case n = 0
    Define k = 1
    Then 1 ≤ k, as desired
      := Nat.le_refl 1
  Case n ≠ 0
    Define k = n
    Then n ≤ k, as desired
      := Nat.le_refl n

#accepts "each claim of a simultaneous induction"
Theorem both_forms
  Let n ∈ ℕ
  Suppose EvenBy n, and call this hn
  Then ∃ j : ℕ, n = 2 ⋅ j
Proof
  We prove the following simultaneously, by induction on hn:
    (a) ∀ n (h : EvenBy n), ∃ j : ℕ, n = 2 ⋅ j
    (b) ∀ n (h : OddBy n), ∃ k : ℕ, n = 2 ⋅ k + 1
  Case EvenBy.zero
    Define j = 0
    Then 0 = 2 ⋅ j, as desired
      := rfl
  Case EvenBy.step m h
    Then ∃ i : ℕ, m = 2 ⋅ i + 1
      := by assumption
    Choose i ∈ ℕ such that m = 2 ⋅ i + 1
      := this
    Define j = i + 1
    Then m + 1 = 2 ⋅ j, as desired
      := by omega
  Case OddBy.step m h
    Then ∃ i : ℕ, m = 2 ⋅ i
      := by assumption
    Choose i ∈ ℕ such that m = 2 ⋅ i
      := this
    Define k = i
    Then m + 1 = 2 ⋅ k + 1, as desired
      := by omega

#accepts "the desired result, in a formula"
Theorem by_desired
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Then 0 ≤ n
    := Nat.zero_le n
  It suffices to show that if 0 ≤ n, then the desired result holds
    := use_fact this
  Suppose 0 ≤ n
  Define k = n
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k

#accepts "a condition by its label, in a formula"
Theorem by_label
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j;
    (b) there exists k ∈ ℕ such that k ⋅ 0 = 0
Proof
  First suppose (a) holds
    We claim that (b) holds
      Define k = n
      Then k ⋅ 0 = 0, as desired
        := Nat.mul_zero k
    Hence (b) holds, proving that (a) implies (b)
      := this
  Conversely, suppose (b) holds
    Then there exists j ∈ ℕ such that n = j, proving that (b) implies (a)
      := ⟨n, rfl⟩

#accepts "a substitution of a real number"
Theorem real_substitution
  Let x ∈ ℝ
  Suppose x = 0
  Then there exists k ∈ ℕ such that x ≤ k
Proof
  Substituting 0 for x
  Define k = 1
  Then (0 : ℝ) ≤ k, as desired
    := Nat.cast_nonneg k

/-! ### Two claims that say the same, for goals of two letters -/

#accepts "two parts that say the same by two letters"
Theorem two_letters
  Let n ∈ ℕ
  Then (∃ a : ℕ, n ≤ a) ∧ (∃ b : ℕ, n ≤ b)
Proof
  Define a = n
  Define b = n
  (a) Then n ≤ n, as desired
    := Nat.le_refl n
  (b) Then n ≤ n, as desired
    := Nat.le_refl n

/-! ## 2. Any other witness is the text's to give -/

#refuses "nothing has the letter" saying
  "No variable of type ℕ is named k here: write `Take n` before this sentence."
Theorem nothing_named
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k
Proof
  Then n ≤ n, as desired
    := Nat.le_refl n

#accepts "nothing has the letter, with the `Take`"
Theorem nothing_named
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k
Proof
  Take n
  Then n ≤ n, as desired
    := Nat.le_refl n

#refuses "one of two letters" saying
  "No variable of type ℕ is named high here: write `Take low, n + 1` before this sentence."
Theorem one_of_two
  Let n ∈ ℕ
  Suppose 0 < n
  Then ∃ low high : ℕ, low < n ∧ n < high
Proof
  Define low = n - 1
  Then low < n ∧ n < n + 1, as desired
    := by omega

#accepts "one of two letters, with the `Take`"
Theorem one_of_two
  Let n ∈ ℕ
  Suppose 0 < n
  Then ∃ low high : ℕ, low < n ∧ n < high
Proof
  Define low = n - 1
  Take low, n + 1
  Then low < n ∧ n < n + 1, as desired
    := by omega

#refuses "a claim about another object" saying
  "The claim is not about the k here: write `Take j` before this sentence."
Theorem another_object
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k
Proof
  Define k = n + 1
  Define j = k + 1
  Then n ≤ j, as desired
    := by omega

#accepts "a claim about another object, with the `Take`"
Theorem another_object
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k
Proof
  Define k = n + 1
  Define j = k + 1
  Take j
  Then n ≤ j, as desired
    := by omega

#refuses "the only one, under another name" saying
  "No variable of type ℕ is named k here: write `Take n` before this sentence, and prove after \
    it that n is the only one:\n  ∀ (y : ℕ), y + 1 = n + 1 → y = n"
Theorem only_one_unnamed
  Let n ∈ ℕ
  Then there exists a unique k ∈ ℕ such that k + 1 = n + 1
Proof
  Then for every j ∈ ℕ, if j + 1 = n + 1, then j = n
    := fun _ same ↦ Nat.succ.inj same
  Then n + 1 = n + 1, as desired
    := rfl

#accepts "the only one, under another name, with the `Take` and that it is the only one"
Theorem only_one_unnamed
  Let n ∈ ℕ
  Then there exists a unique k ∈ ℕ such that k + 1 = n + 1
Proof
  Take n
  Then n + 1 = n + 1, as desired
    := rfl
  Then for every y ∈ ℕ, if y + 1 = n + 1, then y = n, as desired
    := fun _ same ↦ Nat.succ.inj same

#refuses "a goal that writes no letter" saying
  "The goal itself writes no letter for its witness: write `Take n` before this sentence."
Theorem no_letter
  Let n ∈ ℕ
  Then Exists (Eq n)
Proof
  Define x = n
  Then n = n, as desired
    := rfl

#accepts "a goal that writes no letter, with the `Take`"
Theorem no_letter
  Let n ∈ ℕ
  Then Exists (Eq n)
Proof
  Take n
  Then n = n, as desired
    := rfl

#refuses "the only one, where the goal writes no letter" saying
  "The goal itself writes no letter for its witness: write `Take n` before this sentence, and prove after \
    it that n is the only one:\n  ∀ (y : ℕ), n = y → y = n"
Theorem only_one_no_letter
  Let n ∈ ℕ
  Then ExistsUnique (Eq n)
Proof
  Define x = n
  Then for every j ∈ ℕ, if n = j, then j = n
    := fun _ same ↦ same.symm
  Then n = n, as desired
    := rfl

#accepts "the only one, where the goal writes no letter, with the `Take` and that it is the only one"
Theorem only_one_no_letter
  Let n ∈ ℕ
  Then ExistsUnique (Eq n)
Proof
  Take n
  Then n = n, as desired
    := rfl
  Then for every y ∈ ℕ, if n = y, then y = n, as desired
    := fun _ same ↦ same.symm

#refuses "a bound that is known" saying
  "No variable of type ℕ is named k here: write `Take j := by assumption` before this sentence."
Theorem known_bound
  Let n, j ∈ ℕ
  Suppose j > n
  Suppose j ≤ n + 2
  Then there exists k > n such that k ≤ n + 2
Proof
  Then j ≤ n + 2, as desired
    := ‹j ≤ n + 2›

#accepts "a bound that is known, with the `Take`"
Theorem known_bound
  Let n, j ∈ ℕ
  Suppose j > n
  Suppose j ≤ n + 2
  Then there exists k > n such that k ≤ n + 2
Proof
  Take j := by assumption
  Then j ≤ n + 2, as desired
    := ‹j ≤ n + 2›

#refuses "a bound to prove" saying
  "No variable of type ℕ is named k here: write `Take n + 1`, justified by a proof of \
    `n + 1 > n`, before this sentence."
Theorem bound_to_prove
  Let n ∈ ℕ
  Then there exists k > n such that k ≤ n + 2
Proof
  Then n + 1 ≤ n + 2, as desired
    := Nat.le_succ (n + 1)

#accepts "a bound to prove, with the `Take`"
Theorem bound_to_prove
  Let n ∈ ℕ
  Then there exists k > n such that k ≤ n + 2
Proof
  Take n + 1
    := Nat.lt_succ_self n
  Then n + 1 ≤ n + 2, as desired
    := Nat.le_succ (n + 1)

#refuses "a bound that the claim states" saying
  "No variable of type ℕ is named k here: write `Take n + 1`, justified by a proof of \
    `n + 1 > n`, before this sentence."
Theorem bound_in_claim
  Let n ∈ ℕ
  Then there exists k > n such that k ≤ n + 2
Proof
  Then n + 1 > n ∧ n + 1 ≤ n + 2, as desired
    := ⟨Nat.lt_succ_self n, Nat.le_succ (n + 1)⟩

#accepts "a bound that the claim states, with the `Take`"
Theorem bound_in_claim
  Let n ∈ ℕ
  Then there exists k > n such that k ≤ n + 2
Proof
  Take n + 1
    := Nat.lt_succ_self n
  Then n + 1 > n ∧ n + 1 ≤ n + 2, as desired
    := ⟨Nat.lt_succ_self n, Nat.le_succ (n + 1)⟩

#refuses "the only one, with a bound" saying
  "No variable of type ℕ is named k here: write `Take j := by assumption` before this sentence, and prove after \
    it that j is the only one:\n  ∀ (y : ℕ), y > n ∧ y ≤ n + 1 → y = j"
Theorem only_one_bounded
  Let n, j ∈ ℕ
  Suppose j > n
  Suppose j ≤ n + 1
  Then there exists a unique k > n such that k ≤ n + 1
Proof
  Then j ≤ n + 1, as desired
    := ‹j ≤ n + 1›

#accepts "the only one, with a bound, with the `Take` and that it is the only one"
Theorem only_one_bounded
  Let n, j ∈ ℕ
  Suppose j > n
  Suppose j ≤ n + 1
  Then there exists a unique k > n such that k ≤ n + 1
Proof
  Take j := by assumption
  Then j ≤ n + 1, as desired
    := ‹j ≤ n + 1›
  Then for every y ∈ ℕ, if y > n ∧ y ≤ n + 1, then y = j, as desired
    := by omega

#refuses "the rest of the goal, after another object" saying
  "No variable of type ℕ is named a here: write `Take n` before this sentence."
Theorem rest_unnamed
  Let n ∈ ℕ
  Then ∃ a b : ℕ, a ≤ b
Proof
  Then ∃ b : ℕ, n ≤ b, as desired
    := ⟨n, Nat.le_refl n⟩

#accepts "the rest of the goal, after another object, with the `Take`"
Theorem rest_unnamed
  Let n ∈ ℕ
  Then ∃ a b : ℕ, a ≤ b
Proof
  Take n
  Then ∃ b : ℕ, n ≤ b, as desired
    := ⟨n, Nat.le_refl n⟩

#refuses "the letter names something of another type" saying
  "No variable of type ℤ is named k here: write `Take ↑k` before this sentence."
Theorem another_type
  Let k ∈ ℕ
  Then there exists k ∈ ℤ such that k ≥ 0
Proof
  Then (k : ℤ) ≥ 0, as desired
    := Int.natCast_nonneg k

#accepts "the letter names something of another type, with the `Take`"
Theorem another_type
  Let k ∈ ℕ
  Then there exists k ∈ ℤ such that k ≥ 0
Proof
  Take ↑k
  Then (k : ℤ) ≥ 0, as desired
    := Int.natCast_nonneg k

#refuses "the letter's object is gone with its block" saying
  "No variable of type ℕ is named k here: write `Take n + 1` before this sentence."
Theorem gone
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n < k
Proof
  We claim that there exists k ∈ ℕ such that n ≤ k
    Define k = n
    Then n ≤ k, as desired
      := Nat.le_refl n
  Then n < n + 1, as desired
    := Nat.lt_succ_self n

#refuses "a claim that no witness makes the goal" saying
  "No variable of type ℕ is named k here: write `Take` and what it is before this sentence."
Theorem no_witness
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n < k
Proof
  Then n = n, as desired
    := rfl

#refuses "another claim about the letter's object" saying "For the k here the goal is\n  n < k"
Theorem another_claim
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n < k
Proof
  Define k = n + 1
  Then n ≤ k, as desired
    := Nat.le_succ n

/-! Only the last sentence of an implication's proof says what the goal is, so a `Take` before it must say so first. -/

#refuses "an implication concluded by another object" saying
  "No variable of type ℕ is named k here: write `To prove that (b) holds, take j` before this sentence."
Theorem concluding_another
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j + j;
    (b) there exists k ∈ ℕ such that n = 2 ⋅ k
Proof
  First suppose (a) holds
    Choose j ∈ ℕ such that n = j + j
      := ‹∃ j : ℕ, n = j + j›
    Hence n = 2 ⋅ j, proving that (a) implies (b)
      := by omega

#accepts "an implication concluded by another object, with the `Take`"
Theorem concluding_another
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j + j;
    (b) there exists k ∈ ℕ such that n = 2 ⋅ k
Proof
  First suppose (a) holds
    Choose j ∈ ℕ such that n = j + j
      := ‹∃ j : ℕ, n = j + j›
    To prove that (b) holds, take j
    Then n = 2 ⋅ j, proving that (a) implies (b)
      := by omega
  Conversely, suppose (b) holds
    Choose k ∈ ℕ such that n = 2 ⋅ k
      := ‹∃ k : ℕ, n = 2 ⋅ k›
    Hence there exists j ∈ ℕ such that n = j + j, proving that (b) implies (a)
      := ⟨k, by omega⟩

#refuses "without its ending" saying "unsolved goals"
Theorem without_ending
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n < k
Proof
  Define k = n + 1
  Then n < k
    := Nat.lt_succ_self n

/-! ## 3. A proof that is not the text's -/

#refuses_forged "another object for the witness" saying "is not what the goal's letter names here"
  (Rule.closesWith (k * 0 = 0) (fun h => ⟨n, h⟩) (Nat.mul_zero k))
Theorem another_witness
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that k ⋅ 0 = 0
Proof
  Define k = n + 1
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k

#refuses_forged "the letter's object under another name" saying
  "is not what the goal's letter names here"
  (Rule.closesWith (k * 0 = 0) (fun h => ⟨n + 1, h⟩) (Nat.mul_zero k))
Theorem another_witness
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that k ⋅ 0 = 0
Proof
  Define k = n + 1
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k

#refuses_forged "a claim that the goal only follows from" saying "only derives the goal from it"
  (Rule.closesWith (n ≤ k) (fun h => ⟨k, le_double h⟩) (Nat.le_succ n))
Theorem weaker_claim
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k + k
Proof
  Define k = n + 1
  Then n ≤ k + k, as desired
    := by omega
#read_as
Theorem weaker_claim
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k + k
Proof
  Define k = n + 1
  Then n ≤ k, as desired
    := Nat.le_succ n

#refuses_forged "another object for the witness, where a fact concludes an implication" saying
  "is not what the goal's letter names here"
  (Rule.closesWith (k * 0 = 0) (fun h => ⟨n, h⟩) this)
Theorem last_fact_forged
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j;
    (b) there exists k ∈ ℕ such that k ⋅ 0 = 0
Proof
  First suppose (a) holds
    Choose k ∈ ℕ such that n = k
      := ‹∃ j : ℕ, n = j›
    Hence k ⋅ 0 = 0
      := by rw [← ‹n = k›]; exact Nat.mul_zero n
    This completes the proof that (a) implies (b)
  Conversely, suppose (b) holds
    Then there exists j ∈ ℕ such that n = j, proving that (b) implies (a)
      := ⟨n, rfl⟩

#refuses_forged "another object for the witness, where a claim concludes an implication" saying
  "is not what the goal's letter names here"
  (Rule.closesWith (k * 0 = 0) (fun h => ⟨n, h⟩) (by rw [← ‹n = k›]; exact Nat.mul_zero n))
Theorem inline_forged
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j;
    (b) there exists k ∈ ℕ such that k ⋅ 0 = 0
Proof
  First suppose (a) holds
    Choose k ∈ ℕ such that n = k
      := ‹∃ j : ℕ, n = j›
    Hence k ⋅ 0 = 0, proving that (a) implies (b)
      := by rw [← ‹n = k›]; exact Nat.mul_zero n
  Conversely, suppose (b) holds
    Then there exists j ∈ ℕ such that n = j, proving that (b) implies (a)
      := ⟨n, rfl⟩

#refuses_forged "a claim that is the goal only by a proof" saying "only derives the goal from it"
  (Rule.closes (k * 0 = 0) (propext ⟨fun _ => ⟨n, Nat.mul_zero n⟩, fun _ => Nat.mul_zero k⟩) (Nat.mul_zero k))
Theorem another_witness
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that k ⋅ 0 = 0
Proof
  Define k = n + 1
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k

#refuses_forged "a claim that the goal does without" saying "only derives the goal from it"
  (Rule.closesWith (n = n) (fun h => ⟨k, And.left (And.intro ‹n < k› h)⟩) (Eq.refl n))
Theorem idle_claim
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n < k
Proof
  Define k = n + 1
  We have n < k
    := Nat.lt_succ_self n
  Then n < k, as desired
    := ‹n < k›
#read_as
Theorem idle_claim
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n < k
Proof
  Define k = n + 1
  We have n < k
    := Nat.lt_succ_self n
  Then n = n, as desired
    := rfl

/-! ### The proof of another text

The two texts differ in one letter, so the first one's proof proves the second's statement. -/

#refuses_reread "the statement's letter" saying "is not what the goal's letter names here"
Theorem reread_goal
  Let n ∈ ℕ
  Then there exists n ∈ ℕ such that n ≤ n
Proof
  Then n ≤ n, as desired
    := Nat.le_refl n
#read_as
Theorem reread_goal
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that k ≤ k
Proof
  Then n ≤ n, as desired
    := Nat.le_refl n

#refuses_reread "a claim's letter" saying "is not what the goal's letter names here"
Theorem reread_claim
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k
Proof
  We claim that there exists k ∈ ℕ such that n ≤ k
    Define k = n
    Then n ≤ k, as desired
      := Nat.le_refl n
  Then there exists k ∈ ℕ such that n ≤ k, as desired
    := this
#read_as
Theorem reread_claim
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k
Proof
  We claim that there exists m ∈ ℕ such that n ≤ m
    Define k = n
    Then n ≤ k, as desired
      := Nat.le_refl n
  Then there exists k ∈ ℕ such that n ≤ k, as desired
    := this

#refuses_reread "the letter of the goal restated" saying "is not what the goal's letter names here"
Theorem reread_restated
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k
Proof
  We need to show that there exists k ∈ ℕ such that n ≤ k
  Define k = n
  Then n ≤ k, as desired
    := Nat.le_refl n
#read_as
Theorem reread_restated
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that n ≤ k
Proof
  We need to show that there exists m ∈ ℕ such that n ≤ m
  Define k = n
  Then n ≤ k, as desired
    := Nat.le_refl n

#refuses_reread "the letter of the part that remains" saying "is not what the goal's letter names here"
Theorem reread_remains
  Let n ∈ ℕ
  Suppose 0 < n
  Then 0 < n ∧ (there exists k ∈ ℕ such that n ≤ k)
Proof
  It remains to show that there exists k ∈ ℕ such that n ≤ k
  Define k = n
  Then n ≤ k, as desired
    := Nat.le_refl n
#read_as
Theorem reread_remains
  Let n ∈ ℕ
  Suppose 0 < n
  Then 0 < n ∧ (there exists k ∈ ℕ such that n ≤ k)
Proof
  It remains to show that there exists m ∈ ℕ such that n ≤ m
  Define k = n
  Then n ≤ k, as desired
    := Nat.le_refl n

#refuses_reread "a part's letter" saying "is not what the goal's letter names here"
Theorem reread_part
  Let n ∈ ℕ
  Then
    (a) there exists k ∈ ℕ such that n ≤ k;
    (b) there exists k ∈ ℕ such that n ≤ k
Proof
  (a) Define k = n
  Then n ≤ k, as desired
    := Nat.le_refl n
  (b) Then there exists k ∈ ℕ such that n ≤ k, as desired
    := ⟨n, Nat.le_refl n⟩
#read_as
Theorem reread_part
  Let n ∈ ℕ
  Then
    (a) there exists m ∈ ℕ such that n ≤ m;
    (b) there exists k ∈ ℕ such that n ≤ k
Proof
  (a) Define k = n
  Then n ≤ k, as desired
    := Nat.le_refl n
  (b) Then there exists k ∈ ℕ such that n ≤ k, as desired
    := ⟨n, Nat.le_refl n⟩

#refuses_reread "the letter of a condition that an implication concludes" saying
  "is not what the goal's letter names here"
Theorem reread_condition
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j;
    (b) there exists k ∈ ℕ such that k = n
Proof
  First suppose (a) holds
    Choose k ∈ ℕ such that n = k
      := ‹∃ j : ℕ, n = j›
    Hence k = n, proving that (a) implies (b)
      := this.symm
  Conversely, suppose (b) holds
    Then there exists j ∈ ℕ such that n = j, proving that (b) implies (a)
      := ⟨n, rfl⟩
#read_as
Theorem reread_condition
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j;
    (b) there exists m ∈ ℕ such that m = n
Proof
  First suppose (a) holds
    Choose k ∈ ℕ such that n = k
      := ‹∃ j : ℕ, n = j›
    Hence k = n, proving that (a) implies (b)
      := this.symm
  Conversely, suppose (b) holds
    Then there exists j ∈ ℕ such that n = j, proving that (b) implies (a)
      := ⟨n, rfl⟩

#refuses_reread "the letter of one direction" saying "is not what the goal's letter names here"
Theorem reread_direction
  Let n ∈ ℕ
  Then (∃ j : ℕ, n = j) ↔ ∃ k : ℕ, n = k
Proof
  First suppose ∃ j : ℕ, n = j
    Choose k ∈ ℕ such that n = k
      := this
    Then n = k, as desired
      := this
  Conversely, suppose ∃ k : ℕ, n = k
    Then ∃ j : ℕ, n = j, as desired
      := this
#read_as
Theorem reread_direction
  Let n ∈ ℕ
  Then (∃ k : ℕ, n = k) ↔ ∃ j : ℕ, n = j
Proof
  First suppose ∃ j : ℕ, n = j
    Choose k ∈ ℕ such that n = k
      := this
    Then n = k, as desired
      := this
  Conversely, suppose ∃ k : ℕ, n = k
    Then ∃ j : ℕ, n = j, as desired
      := this

#refuses_reread "a parameter that the text calls otherwise" saying "is not what the goal's letter names here"
Theorem reread_parameter
  Let k ∈ ℕ
  Then there exists k ∈ ℕ such that 0 = 0
Proof
  Then 0 = 0, as desired
    := rfl
#read_as
Theorem reread_parameter
  Let n ∈ ℕ
  Then there exists k ∈ ℕ such that 0 = 0
Proof
  Then 0 = 0, as desired
    := rfl

#refuses_reread "a case's variable that the text leaves unnamed" saying
  "is not what the goal's letter names here"
Theorem reread_case
  Let p ∈ ℕ × ℕ
  Then there exists k ∈ ℕ such that 0 = 0
Proof
  We consider the cases of p
  Case (k, b)
    Then 0 = 0, as desired
      := rfl
#read_as
Theorem reread_case
  Let p ∈ ℕ × ℕ
  Then there exists k ∈ ℕ such that 0 = 0
Proof
  We consider the cases of p
  In each case, then 0 = 0, as desired
                  := rfl

#refuses_edited "a definition for the statement" saying "is not what the goal's letter names here" byItsClaims
Theorem reread_defined
  Let k ∈ ℕ
  Then ZeroProduct
Proof
  Take k
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k
#read_as
Theorem reread_defined
  Let k ∈ ℕ
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k

#refuses_edited "a definition for a claim" saying "is not what the goal's letter names here" byItsClaims
Theorem reread_defined_claim
  Let k ∈ ℕ
  Then ZeroProduct
Proof
  We claim that ZeroProduct
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Then ZeroProduct, as desired
    := this
#read_as
Theorem reread_defined_claim
  Let k ∈ ℕ
  Then ZeroProduct
Proof
  We claim that ∃ j : ℕ, j ⋅ 0 = 0
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Then ZeroProduct, as desired
    := this

#refuses_edited "a definition that the goal has elsewhere" saying "is not what the goal's letter names here" byItsClaims
Theorem reread_elsewhere
  Let n ∈ ℕ
  Then ZeroProduct ∧ ZeroProduct
Proof
  We consider the cases of n
  Case 0
    (a) Define k = 0
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
    (b) Then ZeroProduct, as desired
      := ⟨0, rfl⟩
  Case m + 1
    (a) Define k = 0
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
    (b) Then ZeroProduct, as desired
      := ⟨0, rfl⟩
#read_as
Theorem reread_elsewhere
  Let n ∈ ℕ
  Then (∃ j : ℕ, j ⋅ 0 = 0) ∧ ZeroProduct
Proof
  We consider the cases of n
  Case 0
    (a) Define k = 0
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
    (b) Then ZeroProduct, as desired
      := ⟨0, rfl⟩
  Case m + 1
    (a) Define k = 0
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
    (b) Then ZeroProduct, as desired
      := ⟨0, rfl⟩

#refuses_reread "the letter of the desired result" saying "is not what the goal's letter names here"
Theorem reread_desired
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Then 0 ≤ n
    := Nat.zero_le n
  It suffices to show that if 0 ≤ n, then the desired result holds
    := use_fact this
  Suppose 0 ≤ n
  Define k = n
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k
#read_as
Theorem reread_desired
  Let n ∈ ℕ
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  Then 0 ≤ n
    := Nat.zero_le n
  It suffices to show that if 0 ≤ n, then the desired result holds
    := use_fact this
  Suppose 0 ≤ n
  Define k = n
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k

#refuses_reread "the letter of a condition by its label" saying "is not what the goal's letter names here"
Theorem reread_label
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j;
    (b) there exists k ∈ ℕ such that k ⋅ 0 = 0
Proof
  First suppose (a) holds
    We claim that (b) holds
      Define k = n
      Then k ⋅ 0 = 0, as desired
        := Nat.mul_zero k
    Hence (b) holds, proving that (a) implies (b)
      := this
  Conversely, suppose (b) holds
    Then there exists j ∈ ℕ such that n = j, proving that (b) implies (a)
      := ⟨n, rfl⟩
#read_as
Theorem reread_label
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j;
    (b) there exists m ∈ ℕ such that m ⋅ 0 = 0
Proof
  First suppose (a) holds
    We claim that (b) holds
      Define k = n
      Then k ⋅ 0 = 0, as desired
        := Nat.mul_zero k
    Hence (b) holds, proving that (a) implies (b)
      := this
  Conversely, suppose (b) holds
    Then there exists j ∈ ℕ such that n = j, proving that (b) implies (a)
      := ⟨n, rfl⟩

#refuses_reread "the letter of another claim of a simultaneous induction" saying
  "is not what the goal's letter names here"
Theorem reread_simultaneous
  Let n ∈ ℕ
  Suppose EvenBy n, and call this hn
  Then ∃ j : ℕ, n = 2 ⋅ j
Proof
  We prove the following simultaneously, by induction on hn:
    (a) ∀ n (h : EvenBy n), ∃ j : ℕ, n = 2 ⋅ j
    (b) ∀ n (h : OddBy n), ∃ j : ℕ, n = 2 ⋅ j + 1
  Case EvenBy.zero
    Define j = 0
    Then 0 = 2 ⋅ j, as desired
      := rfl
  Case EvenBy.step m h
    Then ∃ i : ℕ, m = 2 ⋅ i + 1
      := by assumption
    Choose i ∈ ℕ such that m = 2 ⋅ i + 1
      := this
    Define j = i + 1
    Then m + 1 = 2 ⋅ j, as desired
      := by omega
  Case OddBy.step m h
    Then ∃ i : ℕ, m = 2 ⋅ i
      := by assumption
    Choose i ∈ ℕ such that m = 2 ⋅ i
      := this
    Define j = i
    Then m + 1 = 2 ⋅ j + 1, as desired
      := by omega
#read_as
Theorem reread_simultaneous
  Let n ∈ ℕ
  Suppose EvenBy n, and call this hn
  Then ∃ j : ℕ, n = 2 ⋅ j
Proof
  We prove the following simultaneously, by induction on hn:
    (a) ∀ n (h : EvenBy n), ∃ j : ℕ, n = 2 ⋅ j
    (b) ∀ n (h : OddBy n), ∃ k : ℕ, n = 2 ⋅ k + 1
  Case EvenBy.zero
    Define j = 0
    Then 0 = 2 ⋅ j, as desired
      := rfl
  Case EvenBy.step m h
    Then ∃ i : ℕ, m = 2 ⋅ i + 1
      := by assumption
    Choose i ∈ ℕ such that m = 2 ⋅ i + 1
      := this
    Define j = i + 1
    Then m + 1 = 2 ⋅ j, as desired
      := by omega
  Case OddBy.step m h
    Then ∃ i : ℕ, m = 2 ⋅ i
      := by assumption
    Choose i ∈ ℕ such that m = 2 ⋅ i
      := this
    Define j = i
    Then m + 1 = 2 ⋅ j + 1, as desired
      := by omega

#refuses_reread "the letter of a block that is replayed" saying "is not what the goal's letter names here"
Theorem reread_replayed
  Let m, n ∈ ℕ
  Then (∃ j : ℕ, m ⋅ j = 0) ∧ (∃ j : ℕ, n ⋅ j = 0)
Proof
  We claim that ∃ k : ℕ, m ⋅ k = 0
    Define k = 0
    Then m ⋅ k = 0, as desired
      := Nat.mul_zero m
  Similarly, ∃ k : ℕ, n ⋅ k = 0
  Hence (∃ j : ℕ, m ⋅ j = 0) ∧ (∃ j : ℕ, n ⋅ j = 0), as desired
    := ⟨‹∃ k : ℕ, m ⋅ k = 0›, ‹∃ k : ℕ, n ⋅ k = 0›⟩
#read_as
Theorem reread_replayed
  Let m, n ∈ ℕ
  Then (∃ j : ℕ, m ⋅ j = 0) ∧ (∃ j : ℕ, n ⋅ j = 0)
Proof
  We claim that ∃ j : ℕ, m ⋅ j = 0
    Define k = 0
    Then m ⋅ k = 0, as desired
      := Nat.mul_zero m
  Similarly, ∃ k : ℕ, n ⋅ k = 0
  Hence (∃ j : ℕ, m ⋅ j = 0) ∧ (∃ j : ℕ, n ⋅ j = 0), as desired
    := ⟨‹∃ k : ℕ, m ⋅ k = 0›, ‹∃ k : ℕ, n ⋅ k = 0›⟩

#refuses_reread "the letter of a claim that names its witness" saying "existentials bind no k"
Theorem reread_taking
  Let m, n ∈ ℕ
  Suppose m < n
  Then m < n + 1
Proof
  Then ∃ k : ℕ, m < k ∧ k < n + 1, taking k = n
    := ⟨‹m < n›, Nat.lt_succ_self n⟩
  Hence m < n + 1, as desired
    := by omega
#read_as
Theorem reread_taking
  Let m, n ∈ ℕ
  Suppose m < n
  Then m < n + 1
Proof
  Then ∃ j : ℕ, m < j ∧ j < n + 1, taking k = n
    := ⟨‹m < n›, Nat.lt_succ_self n⟩
  Hence m < n + 1, as desired
    := by omega

#refuses_reread "the letter of the desired result, where its witness is named" saying "existentials bind no k"
Theorem reread_taking_desired
  Let n ∈ ℕ
  Then ∃ k : ℕ, n ≤ k
Proof
  Then the desired result holds, as desired, taking k = n
    := Nat.le_refl n
#read_as
Theorem reread_taking_desired
  Let n ∈ ℕ
  Then ∃ j : ℕ, n ≤ j
Proof
  Then the desired result holds, as desired, taking k = n
    := Nat.le_refl n

#refuses_reread "the letters of two ∃s, exchanged, where a witness is named" saying "witness for k"
Theorem reread_exchanged
  Let n ∈ ℕ
  Then 0 ≤ n
Proof
  Then ∃ j k : ℕ, j ≤ k ∧ k = n
    := ⟨0, n, Nat.zero_le n, rfl⟩
  Hence 0 ≤ n, as desired
    := by omega
#read_as
Theorem reread_exchanged
  Let n ∈ ℕ
  Then 0 ≤ n
Proof
  Then ∃ k j : ℕ, k ≤ j ∧ j = n, taking k = n
    := ⟨0, n, Nat.zero_le n, rfl⟩
  Hence 0 ≤ n, as desired
    := by omega

#refuses_reread "the letter of a proposition that the text defines, where its witness is named" saying
  "existentials bind no k"
Theorem reread_taking_defined
  Let m, n ∈ ℕ
  Suppose m < n
  Then m < n + 1
Proof
  Define P = (∃ k : ℕ, m < k ∧ k < n + 1)
  Then P, taking k = n
    := ⟨‹m < n›, Nat.lt_succ_self n⟩
  Hence m < n + 1, as desired
    := lt_of_between this
#read_as
Theorem reread_taking_defined
  Let m, n ∈ ℕ
  Suppose m < n
  Then m < n + 1
Proof
  Define P = (∃ j : ℕ, m < j ∧ j < n + 1)
  Then P, taking k = n
    := ⟨‹m < n›, Nat.lt_succ_self n⟩
  Hence m < n + 1, as desired
    := lt_of_between this

#refuses_reread "the letter of a statement that a Lean header writes" saying "no claim writes this ∃ itself"
theorem lean_header (k : ℕ) : ∃ k : ℕ, k * 0 = 0 := by
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k
#read_as
theorem lean_header (k : ℕ) : ZeroProduct := by
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k

/-! ### Words that speak of a goal, or of a witness, without the letter

"The desired result" has the letter of the statement, and `taking k = n` asks for a k that the claim writes. -/

#refuses_reread "the letter of the desired result, in a definition by a property" saying
  "is not what the goal's letter names here"
Theorem defined_by_property
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Define c to be the unique c ∈ Unit such that the desired result holds
    Take ()
    Define k = n
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
    Then for every y ∈ Unit, if ∃ i : ℕ, i ⋅ 0 = 0, then y = (), as desired
      := fun _ _ ↦ rfl
  Then ∃ i : ℕ, i ⋅ 0 = 0, as desired
    := ‹∃ k : ℕ, k ⋅ 0 = 0›
#read_as
Theorem defined_by_property
  Let n ∈ ℕ
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  Define c to be the unique c ∈ Unit such that the desired result holds
    Take ()
    Define k = n
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
    Then for every y ∈ Unit, if ∃ i : ℕ, i ⋅ 0 = 0, then y = (), as desired
      := fun _ _ ↦ rfl
  Then ∃ i : ℕ, i ⋅ 0 = 0, as desired
    := ‹∃ k : ℕ, k ⋅ 0 = 0›

#refuses_reread "a letter that the proof alone writes is no x that the text names" saying "existentials bind no x"
Theorem named_x_after_another
  Let n ∈ ℕ
  Suppose 0 < n
  Then 0 < n ∧ ∃ p : Prop, p
Proof
  Then ∃ p : Prop, p
    := ⟨∃ x : ℕ, x ⋅ 0 = 0, n, Nat.mul_zero n⟩
  Hence 0 < n ∧ ∃ p : Prop, p, as desired
    := ⟨‹0 < n›, ‹∃ p : Prop, p›⟩
#read_as
Theorem named_x_after_another
  Let n ∈ ℕ
  Suppose 0 < n
  Then 0 < n ∧ ∃ p : Prop, p
Proof
  Then ∃ p : Prop, p, taking x = n
    := Nat.mul_zero n
  Hence 0 < n ∧ ∃ p : Prop, p, as desired
    := ⟨‹0 < n›, ‹∃ p : Prop, p›⟩

#refuses_reread "the letter of a witness before the one that is named" saying "existentials bind no k"
Theorem named_after_another
  Let n ∈ ℕ
  Suppose 0 < n
  Then 0 < n ∧ ∃ p : Prop, p
Proof
  Then ∃ p : Prop, p
    := ⟨∃ k : ℕ, k ⋅ 0 = 0, n, Nat.mul_zero n⟩
  Hence 0 < n ∧ ∃ p : Prop, p, as desired
    := ⟨‹0 < n›, ‹∃ p : Prop, p›⟩
#read_as
Theorem named_after_another
  Let n ∈ ℕ
  Suppose 0 < n
  Then 0 < n ∧ ∃ p : Prop, p
Proof
  Then ∃ p : Prop, p, taking k = n
    := Nat.mul_zero n
  Hence 0 < n ∧ ∃ p : Prop, p, as desired
    := ⟨‹0 < n›, ‹∃ p : Prop, p›⟩

#accepts "a claim that only an instance lets the text state"
Theorem by_instance
  Let n ∈ ℕ
  Suppose Fact (n ∈ Bounded)
  Then ∃ b : Stand n, b = 0
Proof
  We claim that ∃ c : Stand n, c = 0
    Define c = (0 : Stand n)
    Then c = 0, as desired
      := rfl
  Choose b ∈ Stand n such that b = 0
    := ‹∃ c : Stand n, c = 0›
  Then b = 0, as desired
    := ‹b = 0›

/-! ### What a definition or a value says exists

No claim writes such an ∃ itself. It comes into the goal as a definition unfolds, or with a value that the text or the proof
puts for a variable. It has no letter, whatever it is written with, and its witness needs a `Take`. -/

#needs_take "a definition" saying "itself writes no letter"
Theorem definitions_letter
  Let n ∈ ℕ
  Suppose there exists j ∈ ℕ such that n = j + j
  Then IsDouble n
Proof
  Choose half ∈ ℕ such that n = half + half
    := ‹∃ j : ℕ, n = j + j›
  Take half
  Hence n = 2 ⋅ half, as desired
    := by omega

#refuses "a definition, by a claim that concludes an implication" saying
  "The goal itself writes no letter for its witness: write `To prove that (b) holds, take half` before this sentence."
Theorem concluding_a_definition
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j + j;
    (b) IsDouble n
Proof
  First suppose (a) holds
    Choose half ∈ ℕ such that n = half + half
      := ‹∃ j : ℕ, n = j + j›
    Hence n = 2 ⋅ half, proving that (a) implies (b)
      := by omega

#accepts "a definition, by a claim that concludes an implication, with the `Take`"
Theorem concluding_a_definition
  Let n ∈ ℕ
  Then the following are equivalent:
    (a) there exists j ∈ ℕ such that n = j + j;
    (b) IsDouble n
Proof
  First suppose (a) holds
    Choose half ∈ ℕ such that n = half + half
      := ‹∃ j : ℕ, n = j + j›
    To prove that (b) holds, take half
    Then n = 2 ⋅ half, proving that (a) implies (b)
      := by omega
  Conversely, suppose (b) holds
    Choose half ∈ ℕ such that n = 2 ⋅ half
      := ‹IsDouble n›
    Hence there exists j ∈ ℕ such that n = j + j, proving that (b) implies (a)
      := ⟨half, by omega⟩

#needs_take "an unfolded definition, in its cases" saying "no claim writes this ∃ itself"
Theorem by_definition
  Let n ∈ ℕ
  Then Splits n
Proof
  Unfolding Splits, we consider the cases of n
  Case 0
    Define least = 0
    Take least
    Then least = 0, as desired
      := rfl
  Case m + 1
    Define half = m + 1
    Take half
    Then half = m + 1, as desired
      := rfl

#needs_take "a definition by a condition, in its cases" saying "no claim writes this ∃ itself"
Theorem by_condition
  Let n ∈ ℕ
  Then Settled n
Proof
  Unfolding Settled, we consider the cases n = 0 and n ≠ 0
  Case n = 0
    Define least = 0
    Take least
    Then least = 0, as desired
      := rfl
  Case n ≠ 0
    Define half = n
    Take half
    Then half = n, as desired
      := rfl

#needs_take "a definition by equations, as they compute it" saying "no claim writes this ∃ itself"
Theorem by_equations
  Let n ∈ ℕ
  Then Splits n
Proof
  We consider how Splits n was computed
  Case 0
    Define least = 0
    Take least
    Then least = 0, as desired
      := rfl
  Case m + 1
    Define half = m + 1
    Take half
    Then half = m + 1, as desired
      := rfl

#needs_take "a proposition that the text defines" saying "itself writes no letter"
Theorem by_named
  Let n ∈ ℕ
  Then ∃ m : ℕ, m ⋅ 0 = 0
Proof
  Define P = ∃ k : ℕ, k ⋅ 0 = 0
  We claim that P
    Define k = n
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Then ∃ m : ℕ, m ⋅ 0 = 0, as desired
    := this

#needs_take "a predicate that is taken" saying "itself writes no letter"
Theorem taken_predicate
  Let m ∈ ℕ
  Then ∃ P : ℕ → Prop, P 0 → P m
Proof
  Take (fun n : ℕ ↦ ∃ k : ℕ, n ≤ k)
  Suppose ∃ i : ℕ, 0 ≤ i
  Define k = m
  Take k
  Then m ≤ k, as desired
    := Nat.le_refl m

#needs_take "a proposition that is taken with its bound" saying "no claim writes this ∃ itself"
Theorem taken_bounded
  Let m ∈ ℕ
  Then ∃ p ≠ False, p
Proof
  Take (∃ k : ℕ, k ⋅ 0 = 0)
    := fun same ↦ same.mp ⟨0, rfl⟩
  Define k = m
  Take k
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k

#needs_take "the only proposition, which is taken" saying "no claim writes this ∃ itself"
Theorem taken_only_one
  Let m ∈ ℕ
  Then ∃! p : Prop, p
Proof
  Take (∃ k : ℕ, k ⋅ 0 = 0)
  Define k = m
  Take k
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k
  Then for every q ∈ Prop, if q, then q = (∃ i : ℕ, i ⋅ 0 = 0), as desired
    := fun _ holds ↦ propext ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ holds⟩

#needs_take "the only proposition, which is taken with its bound" saying "no claim writes this ∃ itself"
Theorem taken_only_bounded
  Let m ∈ ℕ
  Then ∃! p ≠ False, p
Proof
  Take (∃ k : ℕ, k ⋅ 0 = 0)
    := fun same ↦ same.mp ⟨0, rfl⟩
  Define k = m
  Take k
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k
  Then for every q ∈ Prop, if q ≠ False ∧ q, then q = (∃ i : ℕ, i ⋅ 0 = 0), as desired
    := fun _ holds ↦ propext ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ holds.2⟩

#needs_take "a set that is taken, where it is shown to be the only one" saying "itself writes no letter"
Theorem taken_then_only
  ∃! S : Set ℕ, ∀ n : ℕ, n ∈ S ↔ ∃ i : ℕ, n = 2 ⋅ i
Proof
  Take {m : ℕ | ∃ k : ℕ, m = 2 ⋅ k}
  Then for all n ∈ ℕ, n ∈ {m : ℕ | ∃ k : ℕ, m = 2 ⋅ k} ↔ ∃ i : ℕ, n = 2 ⋅ i, as desired
    := fun _ ↦ Iff.rfl
  To prove uniqueness, let T ∈ Set ℕ
    Suppose ∀ n : ℕ, n ∈ T ↔ ∃ i : ℕ, n = 2 ⋅ i, and call this same
    Then {n : ℕ | ∃ i : ℕ, n = 2 ⋅ i} ⊆ T
      := fun n made ↦ (same n).2 made
    To prove the first inclusion, let n ∈ T
      Choose i ∈ ℕ such that n = 2 ⋅ i
        := (same n).1 ‹n ∈ T›
      Define k = i
      Take k
      Then n = 2 ⋅ k, as desired
        := ‹n = 2 ⋅ i›
    Hence T = {n : ℕ | ∃ k : ℕ, n = 2 ⋅ k}, as desired
      := Set.Subset.antisymm ‹_› ‹_›

#needs_take "a value that is taken from its type" saying "itself writes no letter"
Theorem taken_by_type
  Let n ∈ ℕ
  Then ∃ x : {q : Prop // q = (∃ k : ℕ, k ⋅ 0 = 0)}, x.1
Proof
  Take ⟨_, rfl⟩
  Define k = n
  Take k
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k

#needs_take "a hypothesis's part that is taken" saying "itself writes no letter"
Theorem by_hypothesis
  Let n ∈ ℕ
  Suppose (∃ k : ℕ, k ⋅ 0 = 0) ∧ 0 ≤ n, and call this h
  Then ∃ x : (p : Prop) ×' p, x.1
Proof
  Take ⟨_, h.1⟩
  Define k = n
  Take k
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k

#needs_take "what a function of the text writes" saying "itself writes no letter"
Theorem by_function
  Let n ∈ ℕ
  Then ∃ p : Prop, p
Proof
  Define F = fun Q : (ℕ → Prop) → Prop ↦ Q (fun k : ℕ ↦ k ⋅ 0 = 0)
  Take (F (@Exists ℕ))
  Define k = n
  Take k
  Then k ⋅ 0 = 0, as desired
    := Nat.mul_zero k

#needs_take "a predicate that is substituted" saying "itself writes no letter"
Theorem substituted_predicate
  Let P ∈ ℕ → Prop
  Let m ∈ ℕ
  Suppose P = fun n : ℕ ↦ ∃ k : ℕ, n ≤ k
  Then P m
Proof
  Substituting (fun n : ℕ ↦ ∃ k : ℕ, n ≤ k) for P
    := ‹P = fun n : ℕ ↦ ∃ k : ℕ, n ≤ k›
  Define k = m
  Take k
  Then m ≤ k, as desired
    := Nat.le_refl m

#needs_take "an argument, in what is computed of it" saying "itself writes no letter"
Theorem computed_keeping
  Let m, n ∈ ℕ
  Then m ∈ keeping {i : ℕ | ∃ k : ℕ, i ≤ k} n
Proof
  We consider how keeping {i : ℕ | ∃ k : ℕ, i ≤ k} n was computed
  Case 0
    Define k = m
    Take k
    Then m ≤ k, as desired
      := Nat.le_refl m
  Case n + 1
    Define k = m
    Take k
    Then m ≤ k, as desired
      := Nat.le_refl m

#needs_take "a branch of a condition" saying "no claim writes this ∃ itself"
Theorem by_condition
  Let m, n ∈ ℕ
  Suppose if m = 0 then (∃ i : ℕ, i ⋅ 0 = 0) else True
  Then if m = 0 then (∃ k : ℕ, k ⋅ 0 = 0) else True
Proof
  We consider how pick m n was computed
  Case 0, n
    Define k = n
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Case m + 1, n
    Then if m + 1 = 0 then (∃ i : ℕ, i ⋅ 0 = 0) else True, as desired
      := by simp

#needs_take "a property that defines" saying "no claim writes this ∃ itself"
Theorem defined_by_plain_property
  Let n ∈ ℕ
  Then ∃ i : ℕ, i ⋅ 0 = 0
Proof
  Define c to be the unique c ∈ Unit such that ∃ k : ℕ, k ⋅ 0 = 0
    Take ()
    Define k = n
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
    Then for every y ∈ Unit, if ∃ i : ℕ, i ⋅ 0 = 0, then y = (), as desired
      := fun _ _ ↦ rfl
  Then ∃ i : ℕ, i ⋅ 0 = 0, as desired
    := ‹∃ k : ℕ, k ⋅ 0 = 0›

#needs_take "a premise that a hypothesis supplies" saying "no claim writes this ∃ itself"
Theorem by_premise
  Let n ∈ ℕ
  Suppose (∀ m : ℕ, ∃ k : ℕ, m ≤ k) → 0 = n
  Then 0 = n
Proof
  To prove the first premise, let m ∈ ℕ
    Define k = m
    Take k
    Then m ≤ k, as desired
      := Nat.le_refl m
  Hence 0 = n, as desired
    := use_fact ‹∀ m : ℕ, ∃ k : ℕ, m ≤ k› ‹(∀ m : ℕ, ∃ k : ℕ, m ≤ k) → 0 = n›

#needs_take "an instance that the type of a variable gives" saying "itself writes no letter"
Theorem by_type
  Let x : Back
  Then 0 = 0 ∧ x ≤ x
Proof
  We claim that x ≤ x
    Define k = (0 : ℕ)
    Take k
    Then k ⋅ 0 = 0 ∧ x = x, as desired
      := ⟨Nat.mul_zero k, rfl⟩
  Hence 0 = 0 ∧ x ≤ x, as desired
    := ⟨rfl, ‹x ≤ x›⟩

#needs_take "a definition whose value picks what a case says" saying "itself writes no letter"
Theorem of_value
  Let n ∈ ℕ
  Then Named n
Proof
  We consider the cases of n
  Case 0
    Define k = (0 : ℕ)
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Case m + 1
    Define j = m
    Take j
    Then j ⋅ 0 = 0, as desired
      := Nat.mul_zero j

#needs_take "a definition that asks for a fact" saying "itself writes no letter"
Theorem of_fact
  Let n ∈ ℕ
  Suppose 0 < n
  Then Grounded n
Proof
  Then 0 < n, and call this h
    := ‹0 < n›
  Take h
  Then n ⋅ 0 = 0, as desired
    := mul_zero_of h n

#accepts "the desired result, which a claim says again"
Theorem desired_claimed
  Let n ∈ ℕ
  Then ∃ k : ℕ, k = n
Proof
  We claim that the desired result holds
    Define k = n
    Then k = n, as desired
      := rfl
  Hence ∃ k : ℕ, k = n, as desired
    := this

#refuses_edited "the desired result, which a definition says again" saying "no claim writes this ∃ itself" byItsClaims
Theorem desired_defined
  Let n ∈ ℕ
  Then ∃ k : ℕ, k = n
Proof
  Define Q = the desired result
  We need to show that Q
  Define k = n
  Take k
  Then k = n, as desired
    := rfl
#read_as
Theorem desired_defined
  Let n ∈ ℕ
  Then ∃ k : ℕ, k = n
Proof
  Define Q = the desired result
  We need to show that Q
  Define k = n
  Then k = n, as desired
    := rfl

#refuses_edited "the desired result, by a definition that the text takes" saying "no claim writes this ∃ itself"
  byItsClaimsOfTwo
Theorem desired_defined_and_taken
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Define Q = the desired result
  We claim that ∃ P : Prop, P
    Define P = Q
    Define k = n
    Take P
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Hence ∃ k : ℕ, k ⋅ 0 = 0, as desired
    := ⟨n, mul_zero_of ‹∃ P : Prop, P› n⟩
#read_as
Theorem desired_defined_and_taken
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Define Q = the desired result
  We claim that ∃ P : Prop, P
    Define P = Q
    Define k = n
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Hence ∃ k : ℕ, k ⋅ 0 = 0, as desired
    := ⟨n, mul_zero_of ‹∃ P : Prop, P› n⟩

#refuses_edited "the desired result, which the text takes" saying "no claim writes this ∃ itself" byItsClaims
Theorem desired_taken
  Let n ∈ ℕ
  Then ∃ P : Prop, P
Proof
  Define P = (n = n)
  Take the desired result
  Take P
  Then P, as desired
    := rfl
#read_as
Theorem desired_taken
  Let n ∈ ℕ
  Then ∃ P : Prop, P
Proof
  Define P = (n = n)
  Take the desired result
  Then P, as desired
    := rfl

/-! ### A witness that the claim names itself -/

#accepts_made "a witness named under a quantifier"
Theorem taking_under
  Let n ∈ ℕ
  Then ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ n ≤ k
Proof
  Then ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ n ≤ k, as desired, taking k = m + n
    := ⟨Nat.le_add_right m n, Nat.le_add_left n m⟩

#accepts_made "the desired result, its witness named"
Theorem taking_desired
  Let n ∈ ℕ
  Then ∃ k : ℕ, n ≤ k
Proof
  Then the desired result holds, as desired, taking k = n
    := Nat.le_refl n

#accepts_made "a witness named under a supposition"
Theorem taking_if
  Let m, n ∈ ℕ
  Suppose m < n
  Then 0 < m → ∃ k : ℕ, m < k ∧ k < n + 1
Proof
  If 0 < m, then ∃ k : ℕ, m < k ∧ k < n + 1, as desired, taking k = n
    := ⟨‹m < n›, Nat.lt_succ_self n⟩

#accepts_made "a witness named after a reason"
Theorem taking_because
  Let m, n ∈ ℕ
  Suppose m < n
  Then m < n + 1
Proof
  Because m < n, ∃ k : ℕ, m < k ∧ k < n + 1, taking k = n
    := ⟨‹m < n›, Nat.lt_succ_self n⟩
  Hence m < n + 1, as desired
    := lt_of_between this

#accepts_made "a witness named in a block that is replayed"
Theorem taking_replayed
  Let m, n ∈ ℕ
  Then (∃ k : ℕ, m ≤ k) ∧ (∃ k : ℕ, n ≤ k)
Proof
  We claim that there exists k ∈ ℕ such that m ≤ k
    Then ∃ k : ℕ, m ≤ k, as desired, taking k = m
      := Nat.le_refl m
  Similarly, there exists k ∈ ℕ such that n ≤ k
  Hence (∃ k : ℕ, m ≤ k) ∧ (∃ k : ℕ, n ≤ k), as desired
    := ⟨‹∃ k : ℕ, m ≤ k›, ‹∃ k : ℕ, n ≤ k›⟩

#refuses_proved "a notation's letter, which no text can write" saying "existentials bind no x"
Theorem taking_a_notations
  Let n ∈ ℕ
  Suppose 0 < n
  Then 0 < n ∧ somezero
Proof
  Then somezero, taking x = n
    := Nat.mul_zero n
  Hence 0 < n ∧ somezero, as desired
    := ⟨‹0 < n›, this⟩

#refuses_proved "a notation's letter, before the one that the text writes" saying "witness for x"
Theorem taking_after_a_notations
  Let n ∈ ℕ
  Suppose 0 < n
  Then 0 < n ∧ (somebeside (∃ x : ℕ, x = 99))
Proof
  Then somebeside (∃ x : ℕ, x = 99), taking x = 5
    := ⟨99, rfl⟩
  Hence 0 < n ∧ (somebeside (∃ x : ℕ, x = 99)), as desired
    := ⟨‹0 < n›, this⟩

/-! ## 4. What the walk leaves behind

The check of a chapter reads, after the validator, what Lean recorded of each term (`Setup.Known.after`). The walk
elaborates some words only to ask what they say, and Lean would keep such a term without its metavariables, so that
reading it again ends the check. Every text here is asked for such terms (`objections`); these have the words that
nothing above has. -/

#accepts "a proposition and its negation, read before their cases"
Theorem recorded_proposition
  Let n ∈ ℕ
  Then n ≤ n ⋅ n
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then n ≤ n ⋅ n, as desired
      := by rw [‹n = 0›]
  Case n ≠ 0
    Then 0 < n
      := Nat.pos_of_ne_zero ‹n ≠ 0›
    Hence n ≤ n ⋅ n, as desired
      := Nat.le_mul_of_pos_left n ‹0 < n›

#accepts "a case found by what it states"
Theorem recorded_case
  Let m, n ∈ ℕ
  Suppose m = 0 ∨ n = 0, and call this h
  Then m ⋅ n = 0
Proof
  We consider the cases of h
  In the case n = 0, then m ⋅ n = 0, as desired
    := by rw [‹n = 0›, Nat.mul_zero]
  In the case m = 0, then m ⋅ n = 0, as desired
    := by rw [‹m = 0›, Nat.zero_mul]

#accepts "a case found by its pattern"
Theorem recorded_pattern
  Let s ⊆ ℕ
  Let n ∈ ℕ
  Then keeping s n = s
Proof
  Unfolding keeping, we consider the cases of n
  Case 0
    Then s = s, as desired
      := rfl
  Case m + 1
    Then s = s, as desired
      := rfl

/-! ## 5. The variables that only the proof names

Between an analysis and its cases a proof binds variables that no sentence introduces, and it can bind more
anywhere, by a `let` or by a function that it applies at once. The kernel reads none of their names. So no such
variable is an object of the text, whatever the proof calls it: not the one that a goal's letter names, and not one
that a sentence means. A case of the text is the rule's that it names, and an analysis is of what the text says,
whatever the proof's marks say. -/

#refuses_hidden "in a derivation's case, whose fields the text leaves unnamed" no_verdict
Theorem hidden
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem hidden
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

#refuses_hidden "in a derivation's case, whose fields the text names" no_verdict
Theorem hidden
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step m hm
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem hidden
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step m hm
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

#refuses_hidden "in an induction"
Theorem hidden
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use induction on n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case m + 1
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ k : ℕ, k ⋅ 0 = 0› 5
#read_as
Theorem hidden
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use induction on n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case m + 1
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ k : ℕ, k ⋅ 0 = 0› 5

#refuses_hidden "in a strong induction"
Theorem hidden
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use strong induction on n
  Then ∀ m : ℕ, m < n → ∃ k : ℕ, k ⋅ 0 = 0
    := ih
  Take 5
  Then 5 ⋅ 0 = 0, as desired
    := mul_zero_of ‹∀ m : ℕ, m < n → ∃ k : ℕ, k ⋅ 0 = 0› 5
#read_as
Theorem hidden
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use strong induction on n
  Then ∀ m : ℕ, m < n → ∃ k : ℕ, k ⋅ 0 = 0
    := ih
  Then 5 ⋅ 0 = 0, as desired
    := mul_zero_of ‹∀ m : ℕ, m < n → ∃ k : ℕ, k ⋅ 0 = 0› 5

#refuses_hidden "in the cases of a value"
Theorem hidden
  Let m, n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider the cases of m + n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case r + 1
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem hidden
  Let m, n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider the cases of m + n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case r + 1
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

#refuses_hidden "in a case of two"
Theorem hidden
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹n = 0› 5
  Case n ≠ 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹n ≠ 0› 5
#read_as
Theorem hidden
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider the cases n = 0 and n ≠ 0
  Case n = 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹n = 0› 5
  Case n ≠ 0
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹n ≠ 0› 5

#refuses_hidden "after an unfolding"
Theorem hidden
  Let n ∈ ℕ
  Suppose cut n = 1, and call this h
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Unfolding cut in h, we consider the cases n = 0 and n ≠ 0
  Case n = 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹n = 0› 5
  Case n ≠ 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹n ≠ 0› 5
#read_as
Theorem hidden
  Let n ∈ ℕ
  Suppose cut n = 1, and call this h
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Unfolding cut in h, we consider the cases n = 0 and n ≠ 0
  Case n = 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹n = 0› 5
  Case n ≠ 0
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹n ≠ 0› 5

#refuses_hidden "after a substitution" no_verdict
Theorem hidden
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Substituting m + 1 for n
  Take 5
  Then 5 ⋅ 0 = 0, as desired
    := Nat.mul_zero 5
#read_as
Theorem hidden
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Substituting m + 1 for n
  Then 5 ⋅ 0 = 0, as desired
    := Nat.mul_zero 5

#refuses_hidden "in a computation" no_verdict
Theorem hidden
  Let m, n ∈ ℕ
  Suppose pick m n = 0
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how pick m n was computed
  Case 0, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case m + 1, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem hidden
  Let m, n ∈ ℕ
  Suppose pick m n = 0
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how pick m n was computed
  Case 0, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case m + 1, n
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

#refuses_hidden "without loss of generality" no_verdict
Theorem hidden
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Without loss of generality, suppose 0 < n
    := ⟨5, Nat.mul_zero 5⟩
  Take 5
  Then 5 ⋅ 0 = 0, as desired
    := mul_zero_of ‹0 < n› 5
#read_as
Theorem hidden
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Without loss of generality, suppose 0 < n
    := ⟨5, Nat.mul_zero 5⟩
  Then 5 ⋅ 0 = 0, as desired
    := mul_zero_of ‹0 < n› 5

#refuses_hidden "in a simultaneous induction"
Theorem hidden
  Let n ∈ ℕ
  Suppose EvenBy n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We prove the following simultaneously, by induction on hn:
    (a) ∀ n (h : EvenBy n), ∃ k : ℕ, k ⋅ 0 = 0
    (b) ∀ n (h : OddBy n), ∃ k : ℕ, k ⋅ 0 = 0
  Case EvenBy.zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case EvenBy.step m h
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ k : ℕ, k ⋅ 0 = 0› 5
  Case OddBy.step m h
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ k : ℕ, k ⋅ 0 = 0› 5
#read_as
Theorem hidden
  Let n ∈ ℕ
  Suppose EvenBy n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We prove the following simultaneously, by induction on hn:
    (a) ∀ n (h : EvenBy n), ∃ k : ℕ, k ⋅ 0 = 0
    (b) ∀ n (h : OddBy n), ∃ k : ℕ, k ⋅ 0 = 0
  Case EvenBy.zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case EvenBy.step m h
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ k : ℕ, k ⋅ 0 = 0› 5
  Case OddBy.step m h
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ k : ℕ, k ⋅ 0 = 0› 5

#refuses_edited "a property that the proof calls by the name of a fact" saying "does not use" (calling `hk `bound)
Theorem named_property
  Let n ∈ ℕ
  Suppose 0 ≤ n, and call this bound
  Suppose ∃ j : ℕ, n < j
  Then n ⋅ 0 = 0
Proof
  Choose k ∈ ℕ such that n < k
    := ‹∃ j : ℕ, n < j›
  Then n ⋅ 0 = 0, as desired, using ‹n < k›
    := mul_zero_of ‹n < k› n
#read_as
Theorem named_property
  Let n ∈ ℕ
  Suppose 0 ≤ n, and call this bound
  Suppose ∃ j : ℕ, n < j
  Then n ⋅ 0 = 0
Proof
  Choose k ∈ ℕ such that n < k
    := ‹∃ j : ℕ, n < j›
  Then n ⋅ 0 = 0, as desired, using bound
    := mul_zero_of bound n

#refuses_forged "a number that the proof restates" saying "is not what the goal's letter names here"
  (Rule.closesWith (Rule.restated (Function.const ℕ 5 k) * 0 = _) (fun h => ⟨_, h⟩) (Nat.mul_zero _))
Theorem restated_number
  Let k, n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = cut n ⋅ 0
Proof
  Unfolding cut, we consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then k ⋅ 0 = 1 ⋅ 0, as desired
      := rfl
  Case n ≠ 0
    Then k ⋅ 0 = n ⋅ 0, as desired
      := rfl
#read_as
Theorem restated_number
  Let k, n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = cut n ⋅ 0
Proof
  Unfolding cut, we consider the cases n = 0 and n ≠ 0
  Case n = 0
    Then 5 ⋅ 0 = 1 ⋅ 0, as desired
      := rfl
  Case n ≠ 0
    Then 5 ⋅ 0 = n ⋅ 0, as desired
      := rfl

#refuses_edited "the cases of a value, exchanged" saying "marks the case of rule" exchanging
Theorem exchanged_cases
  Let s ∈ ℕ ⊕ ℕ
  Then 0 = 0
Proof
  We consider the cases of s
  Case Sum.inl a
    Then 0 = 0, as desired
      := rfl
  Case Sum.inr b
    Then 0 = 0, as desired
      := rfl
#read_as
Theorem exchanged_cases
  Let s ∈ ℕ ⊕ ℕ
  Then 0 = 0
Proof
  We consider the cases of s
  Case Sum.inl a
    Then 0 = 0, as desired
      := rfl
  Case Sum.inr b
    Then 0 = 0, as desired
      := rfl

#refuses_edited "the cases of a derivation, exchanged" saying "marks the case of rule" exchanging
Theorem exchanged_rules
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Then 0 = 0, as desired
      := rfl
  Case step
    Then 0 = 0, as desired
      := rfl
#read_as
Theorem exchanged_rules
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Then 0 = 0, as desired
      := rfl
  Case step
    Then 0 = 0, as desired
      := rfl

#refuses_edited "the cases of a computation, exchanged" saying "of the principle is marked as case" exchanging
Theorem exchanged_equations
  Let m, n ∈ ℕ
  Suppose pick m n = 0
  Then 0 = 0
Proof
  We consider how pick m n was computed
  Case 0, n
    Then 0 = 0, as desired
      := rfl
  Case m + 1, n
    Then 0 = 0, as desired
      := rfl
#read_as
Theorem exchanged_equations
  Let m, n ∈ ℕ
  Suppose pick m n = 0
  Then 0 = 0
Proof
  We consider how pick m n was computed
  Case 0, n
    Then 0 = 0, as desired
      := rfl
  Case m + 1, n
    Then 0 = 0, as desired
      := rfl

#refuses_edited "the cases of another derivation" no_verdict "the proof takes apart another value than" (analyzing `hn)
Theorem another_derivation
  Let m, n ∈ ℕ
  Suppose Ev m, and call this hm
  Suppose Ev n, and call this hn
  Then 0 = 0
Proof
  We consider how hm was derived
  Case zero
    Then 0 = 0, as desired
      := rfl
  Case step
    Then 0 = 0, as desired
      := rfl
#read_as
Theorem another_derivation
  Let m, n ∈ ℕ
  Suppose Ev m, and call this hm
  Suppose Ev n, and call this hn
  Then 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Then 0 = 0, as desired
      := rfl
  Case step
    Then 0 = 0, as desired
      := rfl

#refuses_reread "a strong induction on another number" saying "the text's induction is on"
Theorem another_induction
  Let m, n ∈ ℕ
  Then 0 ⋅ 0 = 0
Proof
  We use strong induction on m
  Then ∀ j : ℕ, j < m → 0 ⋅ 0 = 0
    := ih
  Then 0 ⋅ 0 = 0, as desired
    := mul_zero_of ‹∀ j : ℕ, j < m → 0 ⋅ 0 = 0› 0
#read_as
Theorem another_induction
  Let m, n ∈ ℕ
  Then 0 ⋅ 0 = 0
Proof
  We use strong induction on n
  Then ∀ j : ℕ, j < n → 0 ⋅ 0 = 0
    := ih
  Then 0 ⋅ 0 = 0, as desired
    := mul_zero_of ‹∀ j : ℕ, j < n → 0 ⋅ 0 = 0› 0

#refuses_reread "a claim's variables, exchanged" saying "is not the one the proof records"
Theorem exchanged_variables
  Let n ∈ ℕ
  Then n ⋅ 0 = 0
Proof
  Then for all a, b ∈ ℕ, if a ≤ b, then a ≤ b + 1
    := fun _ _ h ↦ Nat.le_succ_of_le h
  Then n ⋅ 0 = 0, as desired
    := mul_zero_of this n
#read_as
Theorem exchanged_variables
  Let n ∈ ℕ
  Then n ⋅ 0 = 0
Proof
  Then for all b, a ∈ ℕ, if a ≤ b, then a ≤ b + 1
    := fun _ _ h ↦ Nat.le_succ_of_le h
  Then n ⋅ 0 = 0, as desired
    := mul_zero_of this n

#refuses_reread "the parameters, exchanged" saying "is not the one the proof records"
Theorem exchanged_parameters
  Let a, b ∈ ℕ
  Suppose a ≤ b
  Then a ≤ b + 1
Proof
  Then a ≤ b + 1, as desired
    := Nat.le_succ_of_le ‹a ≤ b›
#read_as
Theorem exchanged_parameters
  Let b, a ∈ ℕ
  Suppose b ≤ a
  Then b ≤ a + 1
Proof
  Then a ≤ b + 1, as desired
    := Nat.le_succ_of_le ‹a ≤ b›

/-! ### The variables that are the rule's own

A case may call a rule's variables by the letter of the goal, and may state a premise of the rule or a condition of the
branch to name them. What the proof binds beside them is none of the rule's. -/

#refuses_beside "the variable of an induction"
Theorem beside
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use induction on n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case k + 1
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ihk 5
#read_as
Theorem beside
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use induction on n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case k + 1
    Then k ⋅ 0 = 0, as desired
      := mul_zero_of ihk k

#refuses_beside "the variable of a case of a value"
Theorem beside
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider the cases of n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case k + 1
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem beside
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider the cases of n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case k + 1
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_beside "the variable of a derivation's case" no_verdict
Theorem beside
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step k hk
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem beside
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step k hk
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_beside "the variable of a computation's case" no_verdict
Theorem beside
  Let m, n ∈ ℕ
  Suppose pick m n = 0
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how pick m n was computed
  Case 0, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case k + 1, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem beside
  Let m, n ∈ ℕ
  Suppose pick m n = 0
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how pick m n was computed
  Case 0, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case k + 1, n
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_beside "the variable of a simultaneous induction"
Theorem beside
  Let n ∈ ℕ
  Suppose EvenBy n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We prove the following simultaneously, by induction on hn:
    (a) ∀ n (h : EvenBy n), ∃ k : ℕ, k ⋅ 0 = 0
    (b) ∀ n (h : OddBy n), ∃ k : ℕ, k ⋅ 0 = 0
  Case EvenBy.zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case EvenBy.step m h
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ k : ℕ, k ⋅ 0 = 0› 5
  Case OddBy.step k h
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ k : ℕ, k ⋅ 0 = 0› 5
#read_as
Theorem beside
  Let n ∈ ℕ
  Suppose EvenBy n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We prove the following simultaneously, by induction on hn:
    (a) ∀ n (h : EvenBy n), ∃ k : ℕ, k ⋅ 0 = 0
    (b) ∀ n (h : OddBy n), ∃ k : ℕ, k ⋅ 0 = 0
  Case EvenBy.zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case EvenBy.step m h
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ k : ℕ, k ⋅ 0 = 0› 5
  Case OddBy.step k h
    Then k ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ k : ℕ, k ⋅ 0 = 0› k

#refuses_beside "the value of a strong induction"
Theorem beside
  Let m, n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use strong induction on k = m + n
  Take 5
  Then 5 ⋅ 0 = 0, as desired
    := mul_zero_of ih 5
#read_as
Theorem beside
  Let m, n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use strong induction on k = m + n
  Then k ⋅ 0 = 0, as desired
    := mul_zero_of ih k

#needs_take "a premise that the rule has" saying "no sentence introduces"
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#needs_take "a condition that the branch has" saying "no sentence introduces"
Theorem another
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how capped n was computed
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case _ + 1, where k ≤ 7
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Case i + 1, where ¬ i ≤ 7
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

#refuses_edited "a premise that only the proof has" no_verdict "the proof goes on where it has the fact"
  (takingOther `k (fun _ => return mkNatLit 4) (some ``ev_four))
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step, where Ev k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
#read_as
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step, where Ev k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "a condition that only the proof has" no_verdict "the proof goes on where it has the fact"
  (takingOther `k (fun _ => return mkNatLit 3) (some ``three_le_seven))
Theorem another
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how capped n was computed
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case _ + 1, where k ≤ 7
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Case i + 1, where ¬ i ≤ 7
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem another
  Let n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how capped n was computed
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case _ + 1, where k ≤ 7
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Case i + 1, where ¬ i ≤ 7
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

#refuses_edited "the value of a derivation's case, by the name of its variable" saying "is not what the goal's letter names here"
  (takingOther `n afterNext)
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step n h
    Then n ⋅ 0 = 0, as desired
      := Nat.mul_zero n
#read_as
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step n h
    Then n ⋅ 0 = 0, as desired
      := Nat.mul_zero n

#refuses_edited "the value of an induction's case, by the name of its variable" saying "is not what the goal's letter names here"
  (takingOther `n next)
Theorem another
  Let n ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We use induction on n
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case succ n
    Then n ⋅ 0 = 0, as desired
      := mul_zero_of ihn n
#read_as
Theorem another
  Let n ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We use induction on n
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case succ n
    Then n ⋅ 0 = 0, as desired
      := mul_zero_of ihn n

#refuses_edited "the value of a computation's case, by the name of its variable" saying "is not what the goal's letter names here"
  (takingOther `m next)
Theorem another
  Let m, n ∈ ℕ
  Suppose pick m n = 0
  Then ∃ m : ℕ, m ⋅ 0 = 0
Proof
  We consider how pick m n was computed
  Case 0, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case m + 1, n
    Then m ⋅ 0 = 0, as desired
      := Nat.mul_zero m
#read_as
Theorem another
  Let m, n ∈ ℕ
  Suppose pick m n = 0
  Then ∃ m : ℕ, m ⋅ 0 = 0
Proof
  We consider how pick m n was computed
  Case 0, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case m + 1, n
    Then m ⋅ 0 = 0, as desired
      := Nat.mul_zero m

#refuses_edited "the number before the value that each remaining case has"
    saying "is not what the goal's letter names here"
  byTheNumberBefore
Theorem another
  Let n ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider the cases of n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  In each remaining case, then n ⋅ 0 = 0, as desired
                  := Nat.mul_zero n
#read_as
Theorem another
  Let n ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider the cases of n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  In each remaining case, then n ⋅ 0 = 0, as desired
                  := Nat.mul_zero n

#refuses_edited "the number before the value that a case has, by its name"
    saying "is not what the goal's letter names here" byTheNumberBefore
Theorem another
  Let n ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider the cases of n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  In the case succ, then n ⋅ 0 = 0, as desired
    := Nat.mul_zero n
#read_as
Theorem another
  Let n ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider the cases of n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  In the case succ, then n ⋅ 0 = 0, as desired
    := Nat.mul_zero n

#refuses_proved "a number that only a rule names" saying "no sentence introduces"
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, 5 ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  In each remaining case, then 5 ⋅ 0 = 0, as desired
    := Nat.mul_zero 5

#walks "a number that only a rule names, which the text takes"
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  In each remaining case,
    Take n
    Then n ⋅ 0 = 0, as desired
      := Nat.mul_zero n

#refuses_edited "the number that a derivation was of"
    saying "is not what the goal's letter names here" byTheTheorems
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  In each remaining case, then n ⋅ 0 = 0, as desired
    := Nat.mul_zero n
#read_as
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  In each remaining case, then n ⋅ 0 = 0, as desired
    := Nat.mul_zero n

#refuses_proved "a number that only a rule names, in an induction" saying "no sentence introduces"
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We use induction on hn
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  In each remaining case, then n ⋅ 0 = 0, as desired
    := mul_zero_of ih n

#walks "a number that only a rule names, in an induction, which the text takes"
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We use induction on hn
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  In each remaining case,
    Take n
    Then n ⋅ 0 = 0, as desired
      := mul_zero_of ih n

#refuses_edited "the number that the derivation of an induction is of"
    saying "is not what the goal's letter names here" byTheTheorems
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We use induction on hn
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  In each remaining case, then n ⋅ 0 = 0, as desired
    := mul_zero_of ih n
#read_as
Theorem another
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We use induction on hn
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  In each remaining case, then n ⋅ 0 = 0, as desired
    := mul_zero_of ih n

/-! ### What stands in the place of a variable of the text

A proof can bind a variable of the text again, and only the proof says then that the two are one. It can apply a function
of two variables, or cast it first along an equation between two statements, which can exchange them. So a letter names
the variable that a sentence introduces, and none in which the proof binds that one again. -/

#refuses_in_place "another variable for k, in a derivation's case" no_verdict
Theorem in_place_of_k
  Let k, n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step m h
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem in_place_of_k
  Let k, n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step m h
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_in_place "another variable for k, in an induction"
Theorem in_place_of_k
  Let k, n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use induction on n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case i + 1
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ihi 5
#read_as
Theorem in_place_of_k
  Let k, n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use induction on n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case i + 1
    Then k ⋅ 0 = 0, as desired
      := mul_zero_of ihi k

#refuses_in_place "another variable for k, in the cases of a value"
Theorem in_place_of_k
  Let k, n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider the cases of n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case i + 1
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem in_place_of_k
  Let k, n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider the cases of n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case i + 1
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_in_place "another variable for k, in a computation" no_verdict
Theorem in_place_of_k
  Let k, m, n ∈ ℕ
  Suppose pick m n = 0
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how pick m n was computed
  Case 0, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case i + 1, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem in_place_of_k
  Let k, m, n ∈ ℕ
  Suppose pick m n = 0
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how pick m n was computed
  Case 0, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case i + 1, n
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_in_place "another variable for k, in a case of two"
Theorem in_place_of_k
  Let k, n ∈ ℕ
  Suppose n ≤ 3 ∨ 3 < n, and call this h
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider the cases of h
  Case n ≤ 3
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹n ≤ 3› 5
  Case 3 < n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹3 < n› 5
#read_as
Theorem in_place_of_k
  Let k, n ∈ ℕ
  Suppose n ≤ 3 ∨ 3 < n, and call this h
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider the cases of h
  Case n ≤ 3
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of ‹n ≤ 3› 5
  Case 3 < n
    Then k ⋅ 0 = 0, as desired
      := mul_zero_of ‹3 < n› k

#refuses_field "another number of the rule, in a computation's case"
Theorem in_place_of_a_field
  Let m, n ∈ ℕ
  Suppose pick m n = 0
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how pick m n was computed
  Case 0, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case k + 1, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem in_place_of_a_field
  Let m, n ∈ ℕ
  Suppose pick m n = 0
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how pick m n was computed
  Case 0, n
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case k + 1, n
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_field "another number of the rule, in a derivation's case"
Theorem in_place_of_a_field
  Let n ∈ ℕ
  Suppose Both n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair k j
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem in_place_of_a_field
  Let n ∈ ℕ
  Suppose Both n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair k j
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_known "a number of the text for the one that a derivation's premise names" no_verdict
Theorem in_place_of_a_premise
  Let n, q ∈ ℕ
  Suppose Ev n, and call this hn
  Suppose Ev q, and call this hq
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step, where Ev k
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem in_place_of_a_premise
  Let n, q ∈ ℕ
  Suppose Ev n, and call this hn
  Suppose Ev q, and call this hq
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step, where Ev k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_known "a number of the text for the one that a computation's premise names" no_verdict
Theorem in_place_of_a_premise
  Let m, q ∈ ℕ
  Suppose capped m = 0
  Suppose ¬ q ≤ 7, and call this hq
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how capped m was computed
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case _ + 1, where j ≤ 7
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case _ + 1, where ¬ k ≤ 7
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
#read_as
Theorem in_place_of_a_premise
  Let m, q ∈ ℕ
  Suppose capped m = 0
  Suppose ¬ q ≤ 7, and call this hq
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how capped m was computed
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case _ + 1, where j ≤ 7
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case _ + 1, where ¬ k ≤ 7
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "the number of a derivation, bound again before that is taken apart"
    saying "is not what the goal's letter names here" byTheNumberAgain
Theorem number_again
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case, then n ⋅ 0 = 0, as desired
    := Nat.mul_zero n
#read_as
Theorem number_again
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case, then n ⋅ 0 = 0, as desired
    := Nat.mul_zero n

#refuses_edited "a variable that only the proof replaces in a replay, bound again in each case"
    saying "no sentence introduces" againInReplay
Theorem in_replay
  Let a, b, k, n ∈ ℕ
  Suppose n ≤ 3 ∨ 3 < n, and call this h
  Then (∃ k : ℕ, k ⋅ a ⋅ 0 = 0) ∧ (∃ k : ℕ, k ⋅ b ⋅ 0 = 0)
Proof
  We claim that ∃ k : ℕ, k ⋅ a ⋅ 0 = 0
    We consider the cases of h
    Case n ≤ 3
      Then k ⋅ a ⋅ 0 = 0, as desired
        := mul_zero_of ‹n ≤ 3› (k ⋅ a)
    Case 3 < n
      Then k ⋅ a ⋅ 0 = 0, as desired
        := mul_zero_of ‹3 < n› (k ⋅ a)
  Similarly with b, 0 for a, k, ∃ k : ℕ, k ⋅ b ⋅ 0 = 0
  Hence (∃ k : ℕ, k ⋅ a ⋅ 0 = 0) ∧ (∃ k : ℕ, k ⋅ b ⋅ 0 = 0), as desired
    := ⟨‹∃ k : ℕ, k ⋅ a ⋅ 0 = 0›, ‹∃ k : ℕ, k ⋅ b ⋅ 0 = 0›⟩
#read_as
Theorem in_replay
  Let a, b, k, n ∈ ℕ
  Suppose n ≤ 3 ∨ 3 < n, and call this h
  Then (∃ k : ℕ, k ⋅ a ⋅ 0 = 0) ∧ (∃ k : ℕ, k ⋅ b ⋅ 0 = 0)
Proof
  We claim that ∃ k : ℕ, k ⋅ a ⋅ 0 = 0
    We consider the cases of h
    Case n ≤ 3
      Then k ⋅ a ⋅ 0 = 0, as desired
        := mul_zero_of ‹n ≤ 3› (k ⋅ a)
    Case 3 < n
      Then k ⋅ a ⋅ 0 = 0, as desired
        := mul_zero_of ‹3 < n› (k ⋅ a)
  Similarly, ∃ k : ℕ, k ⋅ b ⋅ 0 = 0
  Hence (∃ k : ℕ, k ⋅ a ⋅ 0 = 0) ∧ (∃ k : ℕ, k ⋅ b ⋅ 0 = 0), as desired
    := ⟨‹∃ k : ℕ, k ⋅ a ⋅ 0 = 0›, ‹∃ k : ℕ, k ⋅ b ⋅ 0 = 0›⟩

#needs_take "a variable after a loss of generality" saying "no sentence introduces"
Theorem again_taken
  Let n ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  Without loss of generality, suppose 0 < n
    := ⟨5, Nat.mul_zero 5⟩
  Take n
  Then n ⋅ 0 = 0, as desired
    := mul_zero_of ‹0 < n› n

#needs_take "a variable of an induction for every value of it" saying "no sentence introduces"
Theorem again_taken
  Let m, n ∈ ℕ
  Then ∃ m : ℕ, m ⋅ 0 = 0
Proof
  We use induction on n, for every m
  Case 0
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case i + 1
    Take m
    Then m ⋅ 0 = 0, as desired
      := mul_zero_of ihi m

#needs_take "a variable whose type speaks of what the cases are of" saying "no sentence introduces"
Theorem again_taken
  Let n ∈ ℕ
  Let i ∈ Fin n
  Then ∃ i : Fin n, i = i
Proof
  We consider the cases of n
  Case 0
    Take i
    Then i = i, as desired
      := Eq.refl i
  Case m + 1
    Take i
    Then i = i, as desired
      := Eq.refl i

/-! ### The names that a case frees

The text says which of its names a case can give to a variable of the rule: that of what the analysis takes apart, and
those of the variables that are indices of its type. A proof can take apart another variable, which is the same by
definition; or replace one there, by itself even; or write a type that speaks of what is taken apart for a variable or a
fact of which the text says no such thing; or drop the fact. The text has it all the same, and no case gives its name to
another. -/

#refuses_edited "the cases of a definition, for those of the number that it defines"
    saying "is not the one the proof records"
  by_walk in_a_case (fun e => do ofAnother ``Rule.casesOf `q `n (← byTheRules e))
Theorem of_a_definition
  Let q ∈ ℕ
  Then ∃ n : ℕ, 0 ≤ 0
Proof
  Define n = q
  We consider the cases of q
  Case 0
    Take 0
    Then 0 ≤ 0, as desired
      := Nat.le_refl 0
  In each remaining case, then 0 ≤ 0, as desired
    := Nat.le_refl 0

#refuses_edited "the induction on a definition, for that on the number that it defines"
    saying "is not the one the proof records"
  by_walk in_a_case (fun e => do ofAnother ``Rule.structural `q `n (← byTheRules e))
Theorem of_a_definition
  Let q ∈ ℕ
  Then ∃ n : ℕ, 0 ⋅ 0 = 0
Proof
  Define n = q
  We use induction on q
  Case 0
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case, then 0 ⋅ 0 = 0, as desired
    := mul_zero_of ih 0

#refuses_edited "the substitution for a definition, for that for the number that it defines"
    saying "is not the one the proof records"
  by_walk in_a_case (fun e => do ofAnother ``Rule.substitution `m `n (← byTheRules e))
Theorem of_a_definition
  Let q, m ∈ ℕ
  Suppose m = 1, and call this hm
  Then ∃ n : ℕ, q ≤ q
Proof
  Define n = m
  Substituting 1 for m
  We consider the cases of q
  Case 0
    Take 0
    Then 0 ≤ 0, as desired
      := Nat.le_refl 0
  In each remaining case, then q ≤ q, as desired
    := Nat.le_refl q

#refuses_edited "how another fact was derived, which says the same"
    saying "is not the one the proof records"
  (fun e => do ofAnother ``Rule.inversion `hq `h (← byTheRules e))
Theorem of_another_fact
  Let q ∈ ℕ
  Suppose Ev q, and call this hq
  Suppose Ev q, and call this h
  Then ∃ n : ℕ, 0 ⋅ 0 = 0
Proof
  We consider how hq was derived
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case step m hm
    Take m
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
#read_as
Theorem of_another_fact
  Let q ∈ ℕ
  Suppose Ev q, and call this hq
  Suppose Ev q, and call this n
  Then ∃ n : ℕ, 0 ⋅ 0 = 0
Proof
  We consider how hq was derived
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case step m hm
    Take m
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0

#refuses_edited "a number of the rule for the value of the outer case, which the proof does not define"
    saying "is not what the goal's letter names here"
  by_walk in_a_case (fun e => do definingNone (← byTheRules e))
Theorem in_the_outer_case
  Let n, q ∈ ℕ
  Then ∃ n : ℕ, 0 ≤ 0
Proof
  We consider the cases of n
  Case 0
    Take 0
    Then 0 ≤ 0, as desired
      := Nat.le_refl 0
  In each remaining case,
    We consider the cases of q
    Case 0
      Take 0
      Then 0 ≤ 0, as desired
        := Nat.le_refl 0
    In each remaining case, then 0 ≤ 0, as desired
      := Nat.le_refl 0

#refuses_edited "a number of the rule for a fact of the text, which the proof does not bind again"
    saying "is not what the goal's letter names here"
  (fun e => do byTheRules (← droppingTheFact e))
Theorem without_the_fact
  Let q ∈ ℕ
  Suppose 0 ≤ q, and call this h
  Then ∃ n : ℕ, q ≤ q
Proof
  We consider the cases of q
  Case 0
    Take 0
    Then 0 ≤ 0, as desired
      := Nat.le_refl 0
  In each remaining case, then q ≤ q, as desired
    := Nat.le_refl q
#read_as
Theorem without_the_fact
  Let q ∈ ℕ
  Suppose 0 ≤ q, and call this n
  Then ∃ n : ℕ, q ≤ q
Proof
  We consider the cases of q
  Case 0
    Take 0
    Then 0 ≤ 0, as desired
      := Nat.le_refl 0
  In each remaining case, then q ≤ q, as desired
    := Nat.le_refl q

#refuses_edited "a number of the rule for one that the text takes"
    saying "is not the one the proof records"
  by_walk (fun e => do alongItself ``Nat.casesAuxOn (← takingTheRules e))
Theorem which_is_taken
  Let n, q ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider the cases of q
  Case 0
    Then 0 ⋅ 0 = 0, and call this h
      := Nat.mul_zero 0
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := h
  In each remaining case,
    Take n
    Then n ⋅ 0 = 0, as desired
      := Nat.mul_zero n

#refuses_reread "a number of the rule for one that the text takes, in an induction at another index"
    saying "is not the one the proof records" by_walk
Theorem which_is_taken
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use induction on hn
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case,
    Take n
    Then n ⋅ 0 = 0, as desired
      := mul_zero_of ih n
#read_as
Theorem which_is_taken
  Let n ∈ ℕ
  Suppose Ev (n + 0), and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use induction on hn
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case,
    Take n
    Then n ⋅ 0 = 0, as desired
      := mul_zero_of ih n

#refuses_edited "a number that the proof replaces by itself, in a derivation's case"
    saying "is not what the goal's letter names here"
  (fun e => do alongItself ``Rule.case (← byTheRules e))
Theorem replaced_by_itself
  Let n, q ∈ ℕ
  Suppose Ev q, and call this hq
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how hq was derived
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case, then n ⋅ 0 = 0, as desired
    := Nat.mul_zero n

#refuses_edited "a number that the proof replaces by itself, around the cases of a value"
    saying "is not what the goal's letter names here"
  (fun e => do alongItself ``Nat.casesAuxOn (← byTheRules e))
Theorem replaced_by_itself
  Let n, q ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider the cases of q
  Case 0
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case, then n ⋅ 0 = 0, as desired
    := Nat.mul_zero n

#refuses_edited "a number that the proof replaces by itself, in a claim that does not speak of it"
    saying "is not what the goal's letter names here"
  (fun e => do alongItself ``Nat.casesAuxOn (← byTheRules e))
Theorem replaced_by_itself
  Let n, q ∈ ℕ
  Then ∃ n : ℕ, q ≤ q
Proof
  We consider the cases of q
  Case 0
    Take 0
    Then 0 ≤ 0, as desired
      := Nat.le_refl 0
  In each remaining case, then q ≤ q, as desired
    := Nat.le_refl q

#refuses_edited "a number whose type speaks of the value, in its cases"
    saying "Unknown identifier `n`"
  (fun e => byTheRules (ofTheFirst e))
Theorem of_another_type
  Let q, n ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider the cases of q
  Case 0
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case, then n ⋅ 0 = 0, as desired
    := Nat.mul_zero n

#refuses_edited "a number whose type speaks of the value, in an induction"
    saying "Unknown identifier `n`"
  (fun e => byTheRules (ofTheFirst e))
Theorem of_another_type
  Let q, n ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We use induction on q
  Case 0
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case, then n ⋅ 0 = 0, as desired
    := mul_zero_of ih n

#refuses_edited "a number that the proof replaces by itself, after a substitution"
    saying "is not what the goal's letter names here"
  (fun e => do alongItself ``Rule.substituted (← byTheRules e))
Theorem replaced_by_itself
  Let n, q, m ∈ ℕ
  Suppose q = m + 1
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  Substituting m + 1 for q
  We consider the cases of m
  Case 0
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case, then n ⋅ 0 = 0, as desired
    := Nat.mul_zero n

#refuses_edited "a number that the proof replaces by itself, in a strong induction"
    saying "is not what the goal's letter names here"
  (fun e => do alongItself ``Rule.inductionStep (← byTheRules e))
Theorem replaced_by_itself
  Let n, q ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We use strong induction on q
  We consider the cases of q
  Case 0
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case, then n ⋅ 0 = 0, as desired
    := mul_zero_of ih n

#refuses_edited "a number whose type speaks of the value, in a simultaneous induction"
    saying "Unknown identifier `n`"
  by_walk (fun e => byTheRules (ofTheFirst e))
Theorem of_another_type
  Let q, n ∈ ℕ
  Suppose EvenBy q, and call this hq
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We prove the following simultaneously, by induction on hq:
    (a) ∀ q (h : EvenBy q), ∃ n : ℕ, n ⋅ 0 = 0
    (b) ∀ q (h : OddBy q), ∃ n : ℕ, n ⋅ 0 = 0
  Case EvenBy.zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case, then n ⋅ 0 = 0, as desired
    := mul_zero_of ih n

#refuses_edited "a number that the proof replaces by itself, by a stated premise"
    saying "the case does not know"
  (fun e => do alongItself ``Rule.case (← takingNone e))
Theorem replaced_by_itself
  Let n, q ∈ ℕ
  Suppose Ev q, and call this hq
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how hq was derived
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case step, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
#read_as
Theorem replaced_by_itself
  Let n, q ∈ ℕ
  Suppose Ev q, and call this hq
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how hq was derived
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case step, where Ev n
    Then n ⋅ 0 = 0, as desired
      := Nat.mul_zero n

#refuses_edited "a number whose type speaks of a computation's, by a stated condition"
    saying "but the text gives none"
  (fun e => takingNone (ofTheFirst e))
Theorem of_another_type
  Let q, n ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how capped q was computed
  Case 0
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case _ + 1, where j ≤ 7
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case _ + 1, where ¬ k ≤ 7
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
#read_as
Theorem of_another_type
  Let q, n ∈ ℕ
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how capped q was computed
  Case 0
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case _ + 1, where j ≤ 7
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case _ + 1, where ¬ n ≤ 7
    Then n ⋅ 0 = 0, as desired
      := Nat.mul_zero n

#refuses_edited "a number whose type speaks of a simultaneous induction's, by a stated premise"
    saying "the text has something called n already"
  (fun e => takingNone (ofTheFirst e))
Theorem of_another_type
  Let q, n ∈ ℕ
  Suppose EvenBy q, and call this hq
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We prove the following simultaneously, by induction on hq:
    (a) ∀ q (h : EvenBy q), ∃ n : ℕ, n ⋅ 0 = 0
    (b) ∀ q (h : OddBy q), ∃ n : ℕ, n ⋅ 0 = 0
  Case EvenBy.zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case EvenBy.step m h
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ n : ℕ, n ⋅ 0 = 0› 0
  Case OddBy.step, where EvenBy k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
#read_as
Theorem of_another_type
  Let q, n ∈ ℕ
  Suppose EvenBy q, and call this hq
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We prove the following simultaneously, by induction on hq:
    (a) ∀ q (h : EvenBy q), ∃ n : ℕ, n ⋅ 0 = 0
    (b) ∀ q (h : OddBy q), ∃ n : ℕ, n ⋅ 0 = 0
  Case EvenBy.zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case EvenBy.step m h
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ n : ℕ, n ⋅ 0 = 0› 0
  Case OddBy.step, where EvenBy n
    Then n ⋅ 0 = 0, as desired
      := Nat.mul_zero n

#refuses_edited "a number of the rule for a fact of the text, which speaks of the value in the proof"
    saying "is not what the goal's letter names here"
  (fun e => pure (ofTheFirst e))
Theorem of_another_type
  Let q ∈ ℕ
  Suppose 0 ≤ 1, and call this h
  Then ∃ n : ℕ, q ≤ q
Proof
  We consider the cases of q
  Case 0
    Take 0
    Then 0 ≤ 0, as desired
      := Nat.le_refl 0
  In each remaining case, then q ≤ q, as desired
    := Nat.le_refl q
#read_as
Theorem of_another_type
  Let q ∈ ℕ
  Suppose 0 ≤ 1, and call this n
  Then ∃ n : ℕ, q ≤ q
Proof
  We consider the cases of q
  Case 0
    Take 0
    Then 0 ≤ 0, as desired
      := Nat.le_refl 0
  In each remaining case, then q ≤ q, as desired
    := Nat.le_refl q

#refuses_reread "a number of a derivation that a claim states of another expression"
    saying "is not what the goal's letter names here"
Theorem claimed
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  Then Ev n, and call this he
    := hn
  We use induction on he
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case, then n ⋅ 0 = 0, as desired
    := mul_zero_of ih n
#read_as
Theorem claimed
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  Then Ev (n + 0), and call this he
    := hn
  We use induction on he
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  In each remaining case, then n ⋅ 0 = 0, as desired
    := mul_zero_of ih n

#accepts "a number of a derivation that a claim states, which the text takes"
Theorem claimed
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  Then Ev n, and call this he
    := hn
  We use induction on he
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case step m h
    Take m
    Then m ⋅ 0 = 0, as desired
      := mul_zero_of ihh m

#accepts "a number beside a case of two that a claim states"
Theorem claimed
  Let k, n ∈ ℕ
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Then 3 < n ∨ n ≤ 3, and call this h
    := Nat.lt_or_ge 3 n
  We consider the cases of h
  Case 3 < n
    Then k ⋅ 0 = 0, as desired
      := mul_zero_of ‹3 < n› k
  Case n ≤ 3
    Then k ⋅ 0 = 0, as desired
      := mul_zero_of ‹n ≤ 3› k

#needs_take "a rule's number that the pattern of its case names, for a derivation that a claim states"
    saying "no sentence introduces"
Theorem claimed
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ m : ℕ, m ⋅ 0 = 0
Proof
  Then Ev n, and call this he
    := hn
  We use induction on he
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case step m h
    Take m
    Then m ⋅ 0 = 0, as desired
      := mul_zero_of ihh m

#needs_take "a rule's number that a stated premise calls by the name of the number that the derivation is of"
    saying "no sentence introduces"
Theorem named_again
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ n : ℕ, n ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 0
    Then 0 ⋅ 0 = 0, as desired
      := Nat.mul_zero 0
  Case step, where Ev n
    Take n
    Then n ⋅ 0 = 0, as desired
      := Nat.mul_zero n

#needs_take "a definition that speaks of a derivation's number" saying "no sentence introduces"
Theorem defined_before
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Define k = n + 5
  We consider how hn was derived
  Case zero
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Case step m h
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

/-! ### A name that only a case gives

A case's pattern, a premise that it states and the rule itself name variables too, but a letter closes no goal by one of
them: the text says with `Take` which object it is. What such a name stands for is found in the proof's own case, and a
proof can bring there another number than the rule's, which the name then means. -/

#needs_take "the number of a value's case" saying "no sentence introduces"
Theorem cases_own
  Let n ∈ ℕ
  Suppose n ≠ 0
  Then there exists k ∈ ℕ such that n = k + 1
Proof
  We consider the cases of n
  Case k + 1
    Take k
    Then k + 1 = k + 1, as desired
      := rfl

#needs_take "a premise's number" saying "no sentence introduces"
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#needs_take "a condition's number" saying "no sentence introduces"
Theorem of_the_second
  Let m, n ∈ ℕ
  Suppose bounded m n = 0, and call this h
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how bounded m n was computed
  Case i, j, where k ≤ 7
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  In each remaining case,
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

#needs_take "a pattern's number" saying "no sentence introduces"
Theorem of_the_pattern
  Let j, n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ m : ℕ, m ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step m h
    Take m
    Then m ⋅ 0 = 0, as desired
      := Nat.mul_zero m

#needs_take "a premise's number, which is the theorem's" saying "no sentence introduces"
Theorem of_the_last
  Let n ∈ ℕ
  Suppose Last n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case mk, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#needs_take "a premise's number, beside a fact of the text that the case restates" saying "no sentence introduces"
Theorem of_the_bounded
  Let n ∈ ℕ
  Suppose 5 ≤ n, and call this hq
  Suppose Next n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case mk, where 5 ≤ k + 1
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "the first of a rule's two numbers for the second, which the proof replaces by itself"
    saying "is not what the goal's letter names here" in_a_case
    (fun e => do alongItself ``Rule.case (← ofTheFirstOfTwo .stated e) theRules?)
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "the first of a rule's two numbers for the second, whose premise the proof replaces by itself"
    saying "is not what the goal's letter names here" in_a_case
    (fun e => do alongItself ``Rule.case (← ofTheFirstOfTwo .stated e) (theLatest? (·.isAppOf ``Ev)))
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "the first of two numbers for the second, whose condition the proof replaces by itself"
    saying "is not what the goal's letter names here" in_a_case
    (fun e => do alongItself ``Rule.case (← ofTheFirstOfTwo .stated e) (theLatest? (·.isAppOf ``LE.le)))
Theorem of_the_second
  Let m, n ∈ ℕ
  Suppose bounded m n = 0, and call this h
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how bounded m n was computed
  Case i, j, where k ≤ 7
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  In each remaining case,
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

#refuses_edited "the theorem's number for the pattern's, which the proof replaces by itself"
    saying "is not what the goal's letter names here"
  (fun e => do alongItself ``Rule.case (← byTheTheorems e) theRules?)
Theorem of_the_pattern
  Let j, n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ m : ℕ, m ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step m h
    Then m ⋅ 0 = 0, as desired
      := Nat.mul_zero m
#read_as
Theorem of_the_pattern
  Let m, n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ m : ℕ, m ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case zero
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case step m h
    Then m ⋅ 0 = 0, as desired
      := Nat.mul_zero m

#refuses_edited "a rule's first number for the second, which the proof keeps beside the theorem's"
    saying "no sentence introduces" in_a_case keepingBoth
Theorem of_the_last
  Let n ∈ ℕ
  Suppose Last n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case mk, where Ev k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "another number of the rule for a premise's, where the proof does not bind a fact of the text again"
    saying "no sentence introduces" in_a_case restatingLess
Theorem of_the_bounded
  Let n ∈ ℕ
  Suppose 5 ≤ n, and call this hq
  Suppose Next n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case mk, where 5 ≤ k + 1
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#accepts "a claim in a replay in a case, by a letter that no case gives"
Theorem replayed_in_a_case
  Let j, a, b, n ∈ ℕ
  Suppose Ev n, and call this hn
  Then (∃ j : ℕ, j ⋅ a ⋅ 0 = 0) ∧ (∃ j : ℕ, j ⋅ b ⋅ 0 = 0)
Proof
  (A) We claim that ∃ j : ℕ, j ⋅ a ⋅ 0 = 0
    Then j ⋅ a ⋅ 0 = 0, as desired
      := Nat.mul_zero (j ⋅ a)
  We consider how hn was derived
  Case step m h
    As in (A) with b for a, ∃ j : ℕ, j ⋅ b ⋅ 0 = 0
    Hence (∃ j : ℕ, j ⋅ a ⋅ 0 = 0) ∧ (∃ j : ℕ, j ⋅ b ⋅ 0 = 0), as desired
      := ⟨‹∃ j : ℕ, j ⋅ a ⋅ 0 = 0›, ‹∃ j : ℕ, j ⋅ b ⋅ 0 = 0›⟩
  Case zero
    Then (∃ j : ℕ, j ⋅ a ⋅ 0 = 0) ∧ (∃ j : ℕ, j ⋅ b ⋅ 0 = 0), as desired
      := ⟨‹∃ j : ℕ, j ⋅ a ⋅ 0 = 0›, j, Nat.mul_zero (j ⋅ b)⟩

#refuses_edited "the theorem's number for the pattern's, in a replay in the case"
    saying "is not what the goal's letter names here"
  (alongItself ``Rule.case · theRules?)
Theorem replayed_in_a_case
  Let j, a, b, n ∈ ℕ
  Suppose Ev n, and call this hn
  Then (∃ j : ℕ, j ⋅ a ⋅ 0 = 0) ∧ (∃ j : ℕ, j ⋅ b ⋅ 0 = 0)
Proof
  (A) We claim that ∃ j : ℕ, j ⋅ a ⋅ 0 = 0
    Then j ⋅ a ⋅ 0 = 0, as desired
      := Nat.mul_zero (j ⋅ a)
  We consider how hn was derived
  Case step m h
    As in (A) with b for a, ∃ j : ℕ, j ⋅ b ⋅ 0 = 0
    Hence (∃ j : ℕ, j ⋅ a ⋅ 0 = 0) ∧ (∃ j : ℕ, j ⋅ b ⋅ 0 = 0), as desired
      := ⟨‹∃ j : ℕ, j ⋅ a ⋅ 0 = 0›, ‹∃ j : ℕ, j ⋅ b ⋅ 0 = 0›⟩
  Case zero
    Then (∃ j : ℕ, j ⋅ a ⋅ 0 = 0) ∧ (∃ j : ℕ, j ⋅ b ⋅ 0 = 0), as desired
      := ⟨‹∃ j : ℕ, j ⋅ a ⋅ 0 = 0›, j, Nat.mul_zero (j ⋅ b)⟩
#read_as
Theorem replayed_in_a_case
  Let m, a, b, n ∈ ℕ
  Suppose Ev n, and call this hn
  Then (∃ m : ℕ, m ⋅ a ⋅ 0 = 0) ∧ (∃ m : ℕ, m ⋅ b ⋅ 0 = 0)
Proof
  (A) We claim that ∃ m : ℕ, m ⋅ a ⋅ 0 = 0
    Then m ⋅ a ⋅ 0 = 0, as desired
      := Nat.mul_zero (m ⋅ a)
  We consider how hn was derived
  Case step m h
    As in (A) with b for a, ∃ m : ℕ, m ⋅ b ⋅ 0 = 0
    Hence (∃ m : ℕ, m ⋅ a ⋅ 0 = 0) ∧ (∃ m : ℕ, m ⋅ b ⋅ 0 = 0), as desired
      := ⟨‹∃ m : ℕ, m ⋅ a ⋅ 0 = 0›, ‹∃ m : ℕ, m ⋅ b ⋅ 0 = 0›⟩
  Case zero
    Then (∃ m : ℕ, m ⋅ a ⋅ 0 = 0) ∧ (∃ m : ℕ, m ⋅ b ⋅ 0 = 0), as desired
      := ⟨‹∃ m : ℕ, m ⋅ a ⋅ 0 = 0›, m, Nat.mul_zero (m ⋅ b)⟩

/-! ### Which value a stated premise names

A rule can say the same of two of its values. A premise that names one new, `where Ev k`, then speaks of the last of
which the rule says it. A proof can write a type for a fact that hides what it says, bind the facts again in another
order, or bind the second value again. The text's types say what each fact is and of which value, and the rule in which
order they come. A proof can also cast along an equation that it makes, `b = b`, say, or consider cases of its own, and so
put something for the second value. A value of the case is another one only by an equation that the case has, as Lean's
`cases` uses it. -/

#refuses_edited "the first of a rule's two numbers for the second, of which nothing says the premise"
    saying "is not what the goal's letter names here" in_a_case (ofTheFirstOfTwo .veiled)
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "the first of a rule's two numbers for the second, whose premise comes first again"
    saying "is not what the goal's letter names here" in_a_case (ofTheFirstOfTwo .exchanged)
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "the first of a rule's two numbers for the second, in an induction"
    saying "is not what the goal's letter names here" in_a_case (ofTheFirstOfTwo .veiled)
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use induction on hn
  Case pair, where Ev k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "the first of two numbers for the second, of which nothing says the condition"
    saying "is not what the goal's letter names here" in_a_case (ofTheFirstOfTwo .veiled)
Theorem of_the_second
  Let m, n ∈ ℕ
  Suppose bounded m n = 0, and call this h
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how bounded m n was computed
  Case i, j, where k ≤ 7
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  In each remaining case,
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

#refuses_edited "the first of two numbers for the second, whose condition comes first again"
    saying "is not what the goal's letter names here" in_a_case (ofTheFirstOfTwo .exchanged)
Theorem of_the_second
  Let m, n ∈ ℕ
  Suppose bounded m n = 0, and call this h
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We consider how bounded m n was computed
  Case i, j, where k ≤ 7
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  In each remaining case,
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

#refuses_edited "a rule's second number, which alone the proof binds again"
    saying "the witness the text states"
  (takingTheFirst fun xs e => return mkApp (mkLambda `c .default (mkConst ``Nat) e) xs[1]!)
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "a rule's second number, which a cast passes on with what the rule says of it"
    saying "the witness the text states"
  (takingTheFirst fun xs e => passingOn xs[1]! xs[3]! e)
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "a rule's second number, cast along b = b"
    saying "the witness the text states"
  (takingTheFirst fun xs e => do alongEquation xs[1]! (← Meta.mkEqRefl xs[1]!) e)
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "a rule's second number, cast along b + 0 = b"
    no_verdict "the proof goes on by the fact"
  (takingTheFirst fun xs e => do alongEquation xs[1]! (← Meta.mkAppM ``Nat.add_zero #[xs[1]!]) e)
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "a rule's second number, cast along n - a = b"
    no_verdict "the proof goes on by the fact"
  (takingTheFirst fun xs e => do alongEquation xs[1]! (← asTheRest xs[0]! xs[1]!) e)
Theorem of_the_second
  Let m, n ∈ ℕ
  Suppose n = 2 ⋅ m
  Suppose Pairs n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "what a rule says of its second number, cast along itself"
    saying "the witness the text states"
  (takingTheFirst fun xs e => do alongEquation xs[3]! (← Meta.mkEqRefl xs[3]!) e)
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "a condition of a second number, cast along itself"
    saying "the witness the text states"
  (takingTheFirst fun xs e => do alongEquation xs[3]! (← Meta.mkEqRefl xs[3]!) e)
Theorem of_the_second
  Let m, n ∈ ℕ
  Suppose bounded m n = 0, and call this h
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how bounded m n was computed
  Case i, j, where k ≤ 7
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  In each remaining case,
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

#refuses_edited "a rule's second number, cast along an equation that the proof binds"
    saying "the witness the text states"
  (takingTheFirst fun xs e => do
    let itself ← Meta.mkEqRefl xs[1]!
    let there ← Meta.withLocalDeclD `h (← Meta.inferType itself) fun h => do
      Meta.mkLambdaFVars #[h] (← alongEquation xs[1]! h e)
    return mkApp there itself)
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "a rule's second number, cast along an equation of the case that the proof makes into another"
    no_verdict "the proof goes on by the fact"
  (takingTheFirst fun xs e => do
    let (rest, sum) := (← asTheRest xs[0]! xs[1]!, ← theSum xs[1]!)
    let (mine, its) := (← Meta.inferType rest, ← Meta.inferType sum)
    let either ← Meta.mkAppM ``Iff.intro #[mkLambda `h .default mine sum, mkLambda `h .default its rest]
    let there ← Meta.withLocalDeclD `h mine fun h => do Meta.mkLambdaFVars #[h] (← alongEquation xs[1]! h e)
    let motive := mkLambda `p .default (mkSort .zero) (mkForall `h .default (.bvar 0) (← Meta.inferType e))
    return mkApp (← Meta.mkAppOptM ``Eq.ndrec #[none, mine, motive, there, its, ← Meta.mkAppM ``propext #[either]]) sum)
Theorem of_the_second
  Let m, n ∈ ℕ
  Suppose n = 2 ⋅ m
  Suppose Pairs n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "a rule's second number, cast along an equation of the proof's own case"
    saying "the witness the text states"
  (takingTheFirst fun xs e => do
    let itself ← Meta.mkEqRefl xs[1]!
    let same ← Meta.inferType itself
    let there ← Meta.withLocalDeclD `h same fun h => do Meta.mkLambdaFVars #[h] (← alongEquation xs[1]! h e)
    let other := mkLambda `h .default same (← withoutMarks xs[0]! e)
    Meta.mkAppOptM ``Or.elim
      #[same, same, ← Meta.inferType e, ← Meta.mkAppOptM ``Or.inl #[same, same, itself], there, other])
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "a rule's second number, of which the proof considers the cases"
    saying "the witness the text states"
  (takingTheFirst fun xs e => do
    let motive := mkLambda `x .default (mkConst ``Nat) (← Meta.inferType e)
    let other := mkLambda `i .default (mkConst ``Nat) (← withoutMarks xs[0]! e)
    Meta.mkAppOptM ``Nat.casesOn #[motive, xs[1]!, e, other])
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Pairs n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#accepts "a rule's second number, of which an equation of the case says only b + 1 = b + 1"
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Twice n n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "a rule's second number, cast along what that equation says"
    saying "the witness the text states"
  (takingTheFirst fun xs e => do alongEquation xs[1]! (← ofItself xs[1]!) e)
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Twice n n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "a rule's second number, cast so once the proof has bound it again"
    saying "the witness the text states"
  (takingTheFirst fun xs e => do
    let there ← Meta.withLocalDeclD `c (mkConst ``Nat) fun c => do
      Meta.withLocalDeclD `h (← Meta.mkEq xs[1]! c) fun h => do Meta.mkLambdaFVars #[c, h] (← alongEquation c h e)
    return mkApp2 there xs[1]! (← ofItself xs[1]!))
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Twice n n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#refuses_edited "a rule's second number, cast so once the proof has defined it again"
    saying "the witness the text states"
  (takingTheFirst fun xs e => do
    let b := xs[1]!
    Meta.withLetDecl `c (mkConst ``Nat) b fun c => do
      let there ← Meta.withLocalDeclD `d (mkConst ``Nat) fun d => do
        Meta.withLocalDeclD `h (← Meta.mkEq b d) fun h => do
          Meta.mkLambdaFVars #[d, h] (← alongEquation b (← Meta.mkEqSymm h) e)
      let known ← Meta.withLocalDeclD `h (← Meta.mkEq b c) fun h => Meta.mkLambdaFVars #[h] (mkApp2 there c h)
      Meta.mkLetFVars #[c] (mkApp known (← ofItself b)))
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Twice n n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case pair, where Ev k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#accepts "a rule's second number, of which the rule says what it derives"
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Kept n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case again, where Kept k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  In each remaining case,
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

#refuses_edited "what a rule says of its second number, cast along another proof of it"
    saying "the witness the text states"
  (takingTheFirst fun xs e => do
    let same ← Meta.mkEq (mkApp (mkConst ``Kept.any) xs[1]!) xs[3]!
    let there ← Meta.withLocalDeclD `h same fun h => do Meta.mkLambdaFVars #[h] (← alongEquation xs[3]! h e)
    return mkApp there (← Meta.mkEqRefl xs[3]!))
Theorem of_the_second
  Let n ∈ ℕ
  Suppose Kept n, and call this hn
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider how hn was derived
  Case again, where Kept k
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  In each remaining case,
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5

/-! ### The names that the text has after an analysis are those that it had -/

#accepts "a case that calls its premise by the derivation's name"
Theorem derivation_name
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ k : ℕ, n = 2 ⋅ k
Proof
  We consider how hn was derived
  Case zero
    Define k = 0
    Then 0 = 2 ⋅ k, as desired
      := rfl
  Case step m hn
    Choose j ∈ ℕ such that m = 2 ⋅ j
      := ev_double hn
    Define k = j + 1
    Then m + 2 = 2 ⋅ k, as desired
      := by omega

#accepts "a fact that a substitution restates, by its name"
Theorem restated_fact
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Suppose 0 < n, and call this positive
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  Substituting m + 1 for n
  Define k = m
  Then k ⋅ 0 = 0, as desired, using positive
    := mul_zero_of positive k

#accepts "the equation of a case of an expression, by its name"
Theorem of_expression
  Let m, n ∈ ℕ
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider the cases of pick m n
  Case 0, where pick m n = 0, and call this h
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of h 5
  Case j + 1, where pick m n = j + 1, and call this h
    Take j
    Then j ⋅ 0 = 0, as desired
      := mul_zero_of h j

#accepts "a fact about an expression, in the cases of that expression"
Theorem of_expression
  Let m, n ∈ ℕ
  Suppose pick m n ≤ 7, and call this small
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider the cases of pick m n
  Case 0
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := mul_zero_of small 5
  Case j + 1
    Take j
    Then j ⋅ 0 = 0, as desired
      := mul_zero_of small j

#accepts "a fact about an expression, in the step of a strong induction on that expression"
Theorem of_expression
  Let m, n ∈ ℕ
  Suppose pick m n ≤ 7, and call this small
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use strong induction on k = pick m n
  Then k ⋅ 0 = 0, as desired
    := mul_zero_of_both ih small k

#accepts "the equation of a case of an expression of a given kind, by its name"
Theorem of_expression
  Let t : ℕ → Tree true
  Let m ∈ ℕ
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider the cases of t m
  Case node j l, where t m = Tree.node j l, and call this h
    Take j
    Then j ⋅ 0 = 0, as desired
      := mul_zero_of h j

#accepts "a fact about an expression of a given kind, in the cases of that expression"
Theorem of_expression
  Let t : ℕ → Tree true
  Let m ∈ ℕ
  Suppose (t m).size ≤ 7, and call this small
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider the cases of t m
  Case node j l
    Take j
    Then j ⋅ 0 = 0, as desired
      := mul_zero_of small j

#accepts "an induction on a derivation at a given index"
Theorem given_index
  Let n ∈ ℕ
  Suppose Ev (n + 2), and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use induction on hn
  Case step m hm
    Define k = 5
    Then k ⋅ 0 = 0, as desired
      := mul_zero_of ihhm k

#accepts "a variable that a replay leaves as it is"
Theorem in_replay
  Let a, b, k ∈ ℕ
  Then (∃ k : ℕ, k ⋅ a ⋅ 0 = 0) ∧ (∃ k : ℕ, k ⋅ b ⋅ 0 = 0)
Proof
  We claim that ∃ k : ℕ, k ⋅ a ⋅ 0 = 0
    Then k ⋅ a ⋅ 0 = 0, as desired
      := Nat.mul_zero (k ⋅ a)
  Similarly, ∃ k : ℕ, k ⋅ b ⋅ 0 = 0
  Hence (∃ k : ℕ, k ⋅ a ⋅ 0 = 0) ∧ (∃ k : ℕ, k ⋅ b ⋅ 0 = 0), as desired
    := ⟨‹∃ k : ℕ, k ⋅ a ⋅ 0 = 0›, ‹∃ k : ℕ, k ⋅ b ⋅ 0 = 0›⟩

#accepts "a variable that a replay takes to the value that the text states"
Theorem in_replay
  Let a, b, k ∈ ℕ
  Then (∃ k : ℕ, k ⋅ a ⋅ 0 = 0) ∧ (∃ k : ℕ, k ⋅ b ⋅ 0 = 0)
Proof
  We claim that ∃ k : ℕ, k ⋅ a ⋅ 0 = 0
    Then k ⋅ a ⋅ 0 = 0, as desired
      := Nat.mul_zero (k ⋅ a)
  Similarly with b, 0 for a, k, ∃ k : ℕ, k ⋅ b ⋅ 0 = 0
  Hence (∃ k : ℕ, k ⋅ a ⋅ 0 = 0) ∧ (∃ k : ℕ, k ⋅ b ⋅ 0 = 0), as desired
    := ⟨‹∃ k : ℕ, k ⋅ a ⋅ 0 = 0›, ‹∃ k : ℕ, k ⋅ b ⋅ 0 = 0›⟩

#refuses_reread "a variable that only the proof replaces in a replay" saying "no sentence introduces"
Theorem in_replay
  Let a, b, k ∈ ℕ
  Then (∃ k : ℕ, k ⋅ a ⋅ 0 = 0) ∧ (∃ k : ℕ, k ⋅ b ⋅ 0 = 0)
Proof
  We claim that ∃ k : ℕ, k ⋅ a ⋅ 0 = 0
    Then k ⋅ a ⋅ 0 = 0, as desired
      := Nat.mul_zero (k ⋅ a)
  Similarly with b, 0 for a, k, ∃ k : ℕ, k ⋅ b ⋅ 0 = 0
  Hence (∃ k : ℕ, k ⋅ a ⋅ 0 = 0) ∧ (∃ k : ℕ, k ⋅ b ⋅ 0 = 0), as desired
    := ⟨‹∃ k : ℕ, k ⋅ a ⋅ 0 = 0›, ‹∃ k : ℕ, k ⋅ b ⋅ 0 = 0›⟩
#read_as
Theorem in_replay
  Let a, b, k ∈ ℕ
  Then (∃ k : ℕ, k ⋅ a ⋅ 0 = 0) ∧ (∃ k : ℕ, k ⋅ b ⋅ 0 = 0)
Proof
  We claim that ∃ k : ℕ, k ⋅ a ⋅ 0 = 0
    Then k ⋅ a ⋅ 0 = 0, as desired
      := Nat.mul_zero (k ⋅ a)
  Similarly, ∃ k : ℕ, k ⋅ b ⋅ 0 = 0
  Hence (∃ k : ℕ, k ⋅ a ⋅ 0 = 0) ∧ (∃ k : ℕ, k ⋅ b ⋅ 0 = 0), as desired
    := ⟨‹∃ k : ℕ, k ⋅ a ⋅ 0 = 0›, ‹∃ k : ℕ, k ⋅ b ⋅ 0 = 0›⟩

/-! ## 6. What a claim speaks of

What a goal says is read in the text's words, of variables that are what the text says of them: of what is chosen, of
the values of a rule, of a principle's. A case has the letters of what the statement says there. -/

#refuses_edited "the letter of a case's goal, by a function" saying "is not what the goal's letter names here" byItsClaims
Theorem by_case
  Let n ∈ ℕ
  Then bring (@Exists ℕ)
Proof
  We consider the cases of n
  Case 0
    Define k = (0 : ℕ)
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Case m + 1
    Define k = m
    Take k
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
#read_as
Theorem by_case
  Let n ∈ ℕ
  Then ∃ j : ℕ, j ⋅ 0 = 0
Proof
  We consider the cases of n
  Case 0
    Define k = (0 : ℕ)
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k
  Case m + 1
    Define k = m
    Then k ⋅ 0 = 0, as desired
      := Nat.mul_zero k

#accepts "a claim about what is chosen"
Theorem of_chosen
  Let n ∈ ℕ
  Suppose ∃ m : ℕ, n < m
  Then ∃ j : ℕ, n < j
Proof
  Choose m ∈ ℕ such that n < m
    := ‹∃ m : ℕ, n < m›
  We claim that ∃ k : ℕ, m < k
    Define k = m + 1
    Then m < k, as desired
      := Nat.lt_succ_self m
  Choose j ∈ ℕ such that m < j
    := this
  Then n < j, as desired
    := Nat.lt_trans ‹n < m› ‹m < j›

#accepts "a claim about a derivation's field"
Theorem of_field
  Let n ∈ ℕ
  Suppose Ev n, and call this hn
  Then ∃ j : ℕ, n < j
Proof
  We consider how hn was derived
  Case zero
    Define j = (1 : ℕ)
    Then 0 < j, as desired
      := Nat.one_pos
  Case step m hm
    We claim that ∃ k : ℕ, m + 2 < k
      Define k = m + 3
      Then m + 2 < k, as desired
        := Nat.lt_succ_self (m + 2)
    Choose j ∈ ℕ such that m + 2 < j
      := this
    Then m + 2 < j, as desired
      := ‹m + 2 < j›

#accepts "a claim about a number that a principle on two values has"
Theorem of_two
  Let m, n ∈ ℕ
  Suppose m ≤ n, and call this hmn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use induction on n and hmn using Nat.le_induction
  Case base
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case succ i hi
    We claim that ∃ k : ℕ, i < k
      Define k = i + 1
      Then i < k, as desired
        := Nat.lt_succ_self i
    Take i
    Then i ⋅ 0 = 0, as desired
      := mul_zero_of_both ih ‹∃ k : ℕ, i < k› i

#accepts "a claim about a member that a principle on a set and a fact about it has"
Theorem of_a_set
  Let S ⊆ ℕ
  Suppose S.Finite, and call this hS
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We use induction on S and hS using Set.Finite.induction_on
  Case empty
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case @insert a s ha hs
    We claim that ∃ k : ℕ, a < k
      Define k = a + 1
      Then a < k, as desired
        := Nat.lt_succ_self a
    Take a
    Then a ⋅ 0 = 0, as desired
      := mul_zero_of_both ih ‹∃ k : ℕ, a < k› a

#accepts "a claim about a member of a list, whose type is a parameter of simultaneous types"
Theorem of_a_list
  Let n ∈ ℕ
  Suppose EvenList ℕ n, and call this hn
  Then ∃ k : ℕ, k ⋅ 0 = 0
Proof
  We prove the following simultaneously, by induction on hn:
    (a) ∀ n (h : EvenList ℕ n), ∃ k : ℕ, k ⋅ 0 = 0
    (b) ∀ n (h : OddList ℕ n), ∃ k : ℕ, k ⋅ 0 = 0
  Case EvenList.nil
    Take 5
    Then 5 ⋅ 0 = 0, as desired
      := Nat.mul_zero 5
  Case EvenList.cons m a h
    We claim that ∃ k : ℕ, a < k
      Define k = a + 1
      Then a < k, as desired
        := Nat.lt_succ_self a
    Take a
    Then a ⋅ 0 = 0, as desired
      := mul_zero_of_both ‹∃ k : ℕ, k ⋅ 0 = 0› ‹∃ k : ℕ, a < k› a
  Case OddList.cons m a h
    Take a
    Then a ⋅ 0 = 0, as desired
      := mul_zero_of ‹∃ k : ℕ, k ⋅ 0 = 0› a

end Arta.WitnessControls
