import ArtaReader.Budget
import ArtaReader.Rules
import ArtaReader.Cases
import ArtaReader.Structure

/-!
# The parts of a proof that its text accounts for

A sentence that opens an analysis, or that substitutes or unfolds, leaves a mark in the proof (`Rules.lean`), and where
its text goes on there is another, `Rule.case k` for one. Between the two stands what Lean's tactics build. The checks
read the text against what the marks hold, so whatever else a proof holds there, they do not read. `unaccounted?` finds
it. The validator and the certificate each ask, of each opening that they read.

A text accounts for the proof of its opening if
1. the proof goes on in one way: in the body of a function, in the function of a redex, and in the one argument that
   proves a premise of what is applied to it (`onward?`). What is applied there is a cast, or takes a fact or an equation
   apart (`goesOnBy`), so that no other statement is made of what the text proves. Nor is what the text proves applied to
   anything: each argument on the way has a variable that the proof binds for it before the text begins (`followToText`).
   What is applied there has all the arguments that its type names. Only the analysis that the text speaks of takes a value
   apart, and has several premises;
2. what stands beside the way says only what the facts in scope say, and the equation that the text states, for what
   definitions and equations make of them (`isKnown`), so that no other statement is proved there, and no fact is added. A
   fact in scope that is applied to a proof is a new fact, and so is one applied to a value, also after something is made
   of the fact (`isAppliedFurther`). An equation in scope, of two numbers or of two sets, can take part in that, but no
   fact, and no part of one, that equates two statements (`restated?`). What decides an `if` is a fact in scope, or says
   that a value is itself (`decides`).
   One reason for several equations can say more: the proof has it, and what is made of it, only for the equations
   (`substitution`);
3. each premise of the analysis, which is of the value that the opening records, leads to one mark, a case with a number
   of its own. A case whose text begins with a loss of generality ends at that split, whose first side leads on to the mark
   of it (`toLessGeneral`). A mark elsewhere, as in what a step states, shows no split. A premise without a mark is one
   that needs no case: Lean's `cases`, run again, leaves no goal for the rule (`ruledOut`), or a simultaneous induction
   claims nothing of the rule's type (`claimsNothing`).

This is a list of what is accepted. A missing mark is no sign that a case cannot be, and neither is a proof of it. So a
text is refused where its proof has a case that the text does not give, has one twice, or has them in another order
(`leavesOut`). A proof can also have a step that the list does not know. Nothing here can tell whether the text gives that
step or leaves it out, so there is no answer (`unknown`): the text is not accepted, and nothing is said against it.
-/

namespace Arta.Accounted

open Lean Meta

/-- Finds the first part that the text leaves out, or the first step that is not known, and says which. -/
abbrev Judge := ExceptT MessageData MetaM

/-- The text leaves out what `what` says. -/
def leavesOut {α : Type} (what : MessageData) : Judge α := do
  throwThe MessageData (← addMessageContextFull what)

/-- There is no answer, since the proof has a step that is not known, as `step` says (`Unanswered.unknownStep`). -/
def unknown {α : Type} (step : MessageData) : Judge α := do
  throwThe MessageData <| Unanswered.unknownStep.tagMessage <| ← addMessageContextFull
    m!"Arta Lean does not know this step of the proof, and cannot tell whether the text leaves something out. Please \
      report the text and the step: {step}"

/-- The part `e` of the proof is not known. -/
def unread {α : Type} (e : Expr) : Judge α :=
  unknown m!"the proof has the part{indentExpr e}"

def isMark (e : Expr) : Bool := e.getAppFn.constName?.any (`Arta.Rule).isPrefixOf

def hasMark (e : Expr) : Bool := (e.find? isMark).isSome

/-- Whether `e` is a second mark of a case, where its text begins once its goal is restated. -/
def isSecondMark (e : Expr) : Bool := e.isAppOfArity ``Rule.reduced 2 || e.isAppOfArity ``Rule.unified 2

/-! ## Where a proof goes on -/

/-- What Lean's tactics go on by as by an eliminator, though Lean does not record it as one: what hands a proof on, and
what follows from an equation of two sums. A proof that goes on by a theorem that is missing here gets no verdict. -/
def unrecorded : Array Name := #[``id, ``Nat.Internal.elimOffset]

/-- Whether a proof can go on by `head`, which has one premise, where no sentence says so. It can by a cast, and by an
eliminator as Lean records it: a recursor, what Lean makes of one or of a `match`, and what follows from a constructor's
being injective. These prove what their premise proves, or the same along an equation, which stands beside. But an
eliminator of a value claims of that value what its premise claims of another: that is an analysis, which a sentence has
to open. A fact in scope, or another theorem, can make any statement of what its premise proves. -/
def goesOnBy (head : Expr) : MetaM Bool := do
  let some name := head.constName? | return false
  let env ← getEnv
  unless Cases.casts.contains name || unrecorded.contains name || isRecCore env name || isAuxRecursor env name ||
      isMatcherCore env name || isNoConfusion env name do return false
  if #[``Eq, ``HEq].contains name.getPrefix then return true
  forallTelescope (← inferType head) fun _ conclusion => conclusion.getAppArgs.allM isProof

/-- Where a proof goes on that is an application, by what the type of its head says of any arguments. -/
structure Onward where
  /-- The arguments that prove a premise of the head (`Cases.premise?`). -/
  premises : Array Nat := #[]
  /-- The other arguments whose type speaks of what the head concludes: they can prove it too. -/
  besides : Array Nat := #[]
  /-- Whether what a premise binds need not hold: from `A → P` alone the head concludes any P only where A holds, but not
  if A, or another argument, speaks of P. -/
  supposes := false

/-- Where the proof `app` goes on. None if an argument that could prove what its head concludes is not given. -/
def onward? (app : Expr) : MetaM (Option Onward) := do
  let (head, args) := (app.getAppFn, app.getAppArgs)
  forallTelescope (← inferType head) fun xs conclusion => do
    let speaks (e : Expr) : Bool := e.hasAnyFVar (conclusion.getAppFn.isFVarOf ·)
    let mut found : Onward := {}
    let mut (binds, speaksThere) := (false, false)
    for h : i in [:xs.size] do
      let type ← inferType xs[i]
      let some arg := args[i]? | if speaks type then return none else continue
      let some premise ← Cases.premise? head i
        | if speaks type then found := { found with besides := found.besides.push i }
          continue
      unless ← isProof arg do continue
      found := { found with premises := found.premises.push i }
      if premise.own == 0 then continue
      binds := true
      if ← forallTelescopeReducing type fun ys _ => ys.anyM fun y => return speaks (← inferType y) then
        speaksThere := true
      if premise.motive?.isNone then speaksThere := true
    return some { found with supposes := binds && (speaksThere || !found.besides.isEmpty) }

/-- The text gives no case for what argument `i` of the application `app` proves. -/
def withoutCase {α : Type} (app : Expr) (i : Nat) : Judge α := do
  let head := app.getAppFn
  let named : MetaM MessageData := do
    let .forallE name premise _ _ ← whnf (← instantiateForall (← inferType head) (app.getAppArgs.extract 0 i))
      | return m!"premise {i} of {head}"
    let rule := name.eraseMacroScopes
    if let some (.str definition "fun_cases_unfolding") := head.constName? then
      return m!"branch {rule} of {.ofConstName definition}'s definition"
    forallTelescope premise fun ys conclusion => do
      if let some constructor := conclusion.getAppArgs.back?.bind (·.getAppFn.constName?) then
        if (← getEnv).isConstructor constructor then return m!"rule {.ofConstName constructor}"
      if head.isConstOf ``Or.elim then if let some side := ys[0]? then
        return ← addMessageContextFull m!"{← inferType side}"
      return m!"rule {rule}"
  leavesOut m!"the proof has a case for {← named}, but the text gives none"

/-! ## What the text has -/

/-- Whether `e` applies what its head proves to a further argument: the head takes as many as its type says, and what it
proves for these, that `q → p` or that something holds of each value, says another thing once it is applied. -/
def isAppliedFurther (e : Expr) : MetaM Bool := return e.getAppNumArgs > (← inferType e.getAppFn).getForallArity

/-- What says of a value only that it is itself, whatever fact the value is a proof of. -/
def reflexive : Array Name := #[``Eq.refl, ``HEq.refl, ``rfl, ``HEq.rfl]

/-- What says again, of things that are equal, what one of its arguments says, or a part of it, and which argument that
is. -/
def repeating : Array (Name × Nat) := #[(``id, 1), (``Rule.restated, 1), (``Eq.mp, 3), (``Eq.mpr, 3), (``cast, 3),
  (``Eq.ndrec, 3), (``Eq.rec, 3), (``Exists.intro, 3), (``And.left, 2), (``And.right, 2)]

/-- What says which branch of an `if` it is, by a fact that decides its condition (`decides`), which argument the condition
is, and which one that fact. -/
def deciding : Array (Name × Nat × Nat) := #[(``if_pos, 0, 2), (``if_neg, 0, 2), (``dif_pos, 0, 2), (``dif_neg, 0, 2),
  (``ite_cond_eq_true, 1, 5), (``ite_cond_eq_false, 1, 5), (``dite_cond_eq_true, 1, 5), (``dite_cond_eq_false, 1, 5)]

/-- What else a proof uses that adds no fact to those in scope: equations made of others. -/
def restating : Array Name := #[``Eq.symm, ``HEq.symm, ``Eq.trans, ``HEq.trans, ``eq_of_heq, ``heq_of_eq,
  ``Nat.succ.inj, ``congrArg, ``congrFun, ``congrFun', ``congr, ``funext, ``forall_congr, ``implies_congr,
  ``implies_congr_ctx, ``implies_dep_congr_ctx, ``forall_prop_domain_congr, ``propext, ``Iff.of_eq, ``of_eq_true, ``eq_self,
  ``iff_self]

/-- Whether the theorem `name` is one of Lean's equations of a definition or of a `match`. -/
def isDefining (name : Name) : MetaM Bool := do
  let defined := name.getPrefix
  if isMatcherCore (← getEnv) defined then return (← Match.genMatchCongrEqns defined).contains name
  if (← getEqnsFor? defined).any (·.contains name) then return true
  return (← getUnfoldEqnFor? defined (nonRec := true)) == some name

/-- Whether the theorem `name` is a congruence by which Lean's `simp` rewrites inside an application, as the reader does
where a case decides an `if`: one that Lean makes of the function, or one that a library has for it. -/
def isCongruence (name : Name) : MetaM Bool := do
  if (congrKindsExt.find? (← getEnv) name).isSome then return true
  return (← getSimpCongrTheorems).lemmas.fold (init := false) fun found _ of => found || of.any (·.theoremName == name)

/-- Whether a fact of the type `type` says that two statements are the same, for any values of its variables and by any
definitions, for the kernel unfolds them all, also in the type of what an equation equates. -/
def equatesStatements (type : Expr) : MetaM Bool := withTransparency .all do
  forallTelescopeReducing type fun _ claim => do
    let claim ← whnf claim
    let types := (claim.eq?.map fun (type, _) => [type]) <|> (claim.heq?.map fun (type, _, type', _) => [type, type'])
    return claim.isAppOfArity ``Iff 2 || (← (types.getD []).anyM fun type => isDefEq type (.sort .zero))

/-- `proof` without what is written around it and says nothing: metadata, on it or on what it applies, a `let`, a function
that is applied to arguments, and one that only hands its variable on. -/
partial def bare (proof : Expr) : Expr :=
  match proof.consumeMData.eta with
  | .letE _ _ value body _ => bare (body.instantiate1 value)
  | proof =>
    let (head, args) := (proof.getAppFn.consumeMData, proof.getAppArgs)
    if head.isLambda && !args.isEmpty then bare (head.beta args) else mkAppN head args

/-- The fact in scope that `proof` says again, or a part of (`repeating`), if it does so of one. -/
partial def restated? (proof : Expr) : MetaM (Option FVarId) := do
  let proof := bare proof
  match proof.getAppFn.constName?.bind fun name => repeating.find? (·.1 == name) with
  | some (_, i) => if ← isAppliedFurther proof then return none else (proof.getAppArgs[i]?).bindM restated?
  | none => return proof.fvarId?

/-- Whether `proof` decides an `if` with that `condition` as the reader does: it is a fact in scope as it stands or a part of
one, or an equation of the case on the `way`, or the condition is `x = x` as it is written and `proof` is `rfl`. Lean's `simp`
says of such a proof that the condition is true, or false. -/
def decides (way : Cases.Way) (condition proof : Expr) : Bool :=
  let proof := proof.consumeMData
  let proof := if proof.isAppOfArity ``eq_true 2 || proof.isAppOfArity ``eq_false 2 then proof.appArg!.consumeMData else proof
  let fact := (Cases.projections proof).1.eta
  way.provesEquation proof || (fact.isFVar && !way.ofReason fact) ||
    (proof.getAppFn.constName?.any reflexive.contains && (sameOnBothSides? condition).isSome)

/-- Whether `proof` says only what the facts in scope and the equations of the case on the `way` say (`Way.provesEquation`),
for what definitions and equations make of them (`restating`). It holds no case, then, and no fact that the text does not
have. A fact in scope is known as it stands: applied to a proof, or to a value, it proves another, and so does what is made of
it (`isAppliedFurther`). One that equates two statements can stand here as any other, and can decide an `if` (`decides`). But
where the proof `rewrites` by it, or by a part of a fact, that is a step, which the text has to say. So is an equation of two
statements for being true both (`eq_true`). -/
partial def isKnown (way : Cases.Way) (proof : Expr) (rewrites := false) : MetaM Bool := do
  let (whole, proof) := (proof, bare proof)
  -- An equation of the case can itself have such things around it.
  if way.provesEquation whole || way.provesEquation proof then return true
  if proof.isLambda then return ← lambdaTelescope proof fun _ body => isKnown way body rewrites
  if rewrites && (← restated? proof).isSome then
    if ← equatesStatements (← instantiateMVars (← inferType proof)) then return false
  let (head, args) := (proof.getAppFn, proof.getAppArgs)
  match head with
  | .fvar _ => return args.isEmpty && !way.ofReason head
  | .const name _ =>
    if reflexive.contains name then return true
    let restates := restating.contains name || repeating.any (·.1 == name) || deciding.any (·.1 == name)
    unless restates || (← isDefining name) || (← isCongruence name) do return false
    if ← isAppliedFurther proof then return false
  | _ => return false
  args.zipIdx.allM fun (arg, i) => do
    unless ← isProof arg do return true
    let type ← instantiateMVars (← inferType arg)
    -- That an earlier pattern of a `match` fails, the check finds itself.
    if Simp.isEqnThmHypothesis type then return (← Simp.dischargeEqnThmHypothesis? type).isSome
    if let some (_, condition, _) := deciding.find? fun (name, _, fact) => head.isConstOf name && i == fact then
      return decides way args[condition]! arg
    isKnown way arg (rewrites || !repeating.any fun (name, fact) => head.isConstOf name && i == fact)

/-- Whether the text has the fact of the type `type` that a function of the proof binds next on the `way`. The function
is applied to a proof of it that says nothing more, or to the text's reason, or it is the rule's whose case this is, or what
a constructor's being injective gives of an equation of the case, or that the variable which the proof takes for a value is
that value. -/
def isGiven (way : Cases.Way) (type : Expr) : MetaM Bool := do
  unless ← isProp type do return true
  match way.awaiting with
  | [] => return false
  | .argument proof :: _ => return way.reasons.contains proof || (← isKnown way proof)
  | .own k :: _ =>
    let sides? := (type.eq?.map fun (_, a, b) => (a, b)) <|> (type.heq?.map fun (_, a, _, b) => (a, b))
    return way.premises[k]?.any fun premise => premise.ofRule || premise.injected ||
      sides?.any fun (a, b) => premise.own.contains a || premise.own.contains b

/-- That what stands in `app`, on the `way`, beside the arguments `entered` holds no mark, and only proofs that say what the
text has. Some it gives itself: what proves the value `taken?` that is taken apart, an equation of the case, or a reason. What
the types of others speak of proves nothing there (`Cases.spokenOf`), for the premises have it only in what they speak of. -/
def checkBeside (way : Cases.Way) (app : Expr) (entered : Array Nat) (besides : Array Nat := #[])
    (taken? : Option Expr := none) : Judge Unit := do
  let head := app.getAppFn.consumeMData
  let own ← if head.isLambda || head.isLet then pure 0 else pure (← inferType head).getForallArity
  let spokenOf ← Cases.spokenOf head
  for (arg, i) in app.getAppArgs.zipIdx do
    if entered.contains i || taken? == some arg || way.provesEquation arg || way.reasons.contains arg then continue
    if hasMark arg then unread arg
    if spokenOf.contains i then continue
    unless besides.contains i || (← isProof arg) do continue
    -- A fact that the proof only hands on, to a function of it, stands after the head's own arguments.
    unless ← isKnown way arg (rewrites := i < own) do
      unknown m!"the proof goes on by the fact{indentExpr (← instantiateMVars (← inferType arg))}"

/-! ## From an opening to where its text goes on -/

/-- Goes on from an opening through the proof `e`, on the `way`, to where `found?` finds what the text goes on with. -/
partial def follow {α : Type} (found? : Cases.Way → Expr → Judge (Option α)) (way : Cases.Way) (e : Expr) : Judge α := do
  let e := e.consumeMData
  match e with
  | .lam _ type body info =>
    unless ← isGiven way type do
      unknown m!"the proof goes on where it has the fact{indentExpr type}"
    let (name, past) ← way.function type
    withLocalDecl name info type fun x => follow found? (past x) (body.instantiate1 x)
  | .letE name type value body _ =>
    if hasMark value then unread value
    -- `In each case` defines the variable that the cases are of again, as what it is there.
    let again := (way.outer.findFromUserName? name).any (way.here ·.toExpr == value)
    if ← isProp type then unless again || way.reasons.contains value || (← isKnown way value) do
      unknown m!"the proof goes on where it has the fact{indentExpr type}"
    let (name, past) ← way.definition name value
    withLetDecl name type value fun x => follow found? (past x) (body.instantiate1 x)
  | _ =>
    if let some found ← found? way e then return found
    if isMark e then unread e
    let (function, args) := (e.getAppFn.consumeMData, e.getAppArgs)
    let applied (args : Array Expr) : Cases.Way := { way with awaiting := args.toList.map .argument ++ way.awaiting }
    match function with
    -- `(fun P => P) k`, which a rule's equation between two values without fields leaves, is `k`.
    | .lam _ _ (.bvar 0) _ =>
      checkBeside way e #[0]
      follow found? (applied (args.extract 1 args.size)) args[0]!
    | .lam .. | .letE .. =>
      checkBeside way e #[]
      follow found? (applied args) function
    | _ =>
      let some onward ← onward? e | unread e
      match onward.premises with
      | #[] => unread e
      | #[i] =>
        -- What is missing here comes further out, where it would count as something that the proof only hands on.
        if args.size < (← inferType function).getForallArity then unread e
        if onward.supposes || !(← goesOnBy function) then unread e
        checkBeside way e #[i] onward.besides
        follow found? (← way.into e i) args[i]!
      | premises => withoutCase e ((premises.find? (!hasMark args[·]!)).getD premises[0]!)

/-- Goes on from an opening through the proof `e`, on the `way`, to where its text goes on, which `begins?` finds. The proof
applies what the text proves there to nothing: a proof of `q → p`, applied to one of q, proves p, and the text does not say so.
So what the proof has on the way for a variable, a function of it binds one for. No argument waits for one there still
(`Cases.Way.awaiting`), nor was it left on the way (`Cases.Way.dropped`). -/
def followToText {α : Type} (begins? : Cases.Way → Expr → Judge (Option α)) (way : Cases.Way) (e : Expr) : Judge α :=
  follow (way := way) (e := e) fun way e => do
    let some found ← begins? way e | return none
    match way.dropped ++ way.awaiting with
    | [] => return some found
    | .argument given :: _ => unknown m!"the proof applies what the text proves to{indentExpr given}"
    | .own _ :: _ => unknown m!"the proof of a case binds no variable for what its rule has"

/-- The way at an opening, where each variable stands for itself. -/
def opening : MetaM Cases.Way := return { outer := ← getLCtx, case? := some {} }

/-- `Without loss of generality, suppose p`: where p is supposed, the first side, the proof goes on to its mark. What the
other side proves, the sentence claims itself. -/
def toLessGeneral (way : Cases.Way) (e : Expr) (i j : Nat) : Judge Unit := do
  let (.lam _ supposed _ _, .lam _ other _ _) := ((e.getArg! i).consumeMData, (e.getArg! j).consumeMData) | unread e
  followToText (way := ← way.intoCase e i) (e := e.getArg! i) fun way e => do
    unless e.isAppOfArity ``Rule.withoutLoss 3 do return none
    let p := e.getArg! 0
    for (side, claimed) in [(supposed, p), (other, mkNot p)] do
      unless ← isDefEq (way.here side) claimed do
        leavesOut m!"the proof has a case for{indentExpr side}\nwhere the text supposes{indentExpr claimed}"
    return some ()

/-- The two sides of the term `e` that supposes something without loss of generality, if it is one: Mathlib's `wlog` splits
by whether that holds. Whether the mark in it stands where the text goes on, `toLessGeneral` asks. -/
def sidesOfLoss? (e : Expr) : Option (Nat × Nat) :=
  if e.isAppOf ``Classical.byCases && e.getAppNumArgs ≥ 4 && (e.find? (·.isAppOfArity ``Rule.withoutLoss 3)).isSome then
    some (2, 3)
  else none

/-- The number of the case that `e` is, if it is one. The proof of a case begins with what its text begins with, or goes on
in one way to a second mark, and the facts that the checks bind there again, as the case restates them, are the
text's. What begins there is to be as `begins` asks. -/
def case? (way : Cases.Way) (e : Expr) (begins : Nat → Cases.Way → Expr → Judge Unit := fun _ _ _ => return) :
    Judge (Option Nat) := do
  unless e.isAppOfArity ``Rule.case 3 do return none
  let some k := (e.getArg! 0).nat? | unknown m!"a case of the proof has the number{indentExpr (e.getArg! 0)}"
  followToText (way := way) (e := e.getArg! 2) fun way e => do
    -- What `Without loss of generality` splits, its own sentence accounts for. That it is such a split, its first side shows.
    if let some (i, j) := sidesOfLoss? e then return some (← toLessGeneral (← opening) e i j)
    unless isMark e do return none
    unless isSecondMark e do return some (← begins k way e)
    e.appArg!.forEach' fun e => do
      unless e.isAppOfArity ``Rule.restated 2 && !e.hasLooseBVars do return true
      unless ← isKnown way e do unknown m!"a case of the proof restates the fact{indentExpr (e.getArg! 0)}"
      return false
    return some (← begins k way e.appArg!.consumeMData)
  return some k

/-- Whether a case of a proposition needs no text, where `this` is what it supposes, the proposition if `positive` and else
its negation: once its `if`s are reduced by that, its goal closes, or a fact visibly refutes the case. -/
def needsNoText (goal this : Expr) (positive : Bool) : MetaM Bool := withoutModifyingState do
  withLCtx (Cases.naming (← getLCtx) this.fvarId! `this) (← getLocalInstances) do
    let some (reduced, _) ← rewriteIfsBy (← mkFreshExprMVar goal).mvarId! positive | return true
    return (← refuteByHypothesis? (← reduceMatches reduced)).isSome

/-! ## The analysis -/

/-- What the analysis `app` takes apart on the `way`, if that is `value`: the arguments that are, or the variable that the
proof has taken for the value first, `obtain ⟨x, h⟩ : ∃ x, value = x`. -/
def taken? (rule : Name) (value : Expr) (way : Cases.Way) (app : Expr) : MetaM (Option Expr) := do
  let args := app.getAppArgs
  let same (a b : Expr) : MetaM Bool := do
    let (a, b) := (way.here a, way.here b)
    -- Their types too: any two proofs of one statement are the same.
    return (← isDefEq (way.here (← inferType a)) (way.here (← inferType b))) && (← isDefEq a b)
  if rule == ``Rule.computation then
    let some principle := app.getAppFn.constName? | return none
    -- A redex around the principle can have its last arguments.
    let some given := (← Cases.computationShape principle).callPos.mapM (args[·]?) | return none
    return if ← same (mkAppN value.getAppFn given) value then some value else none
  let targets ← forallTelescope (← inferType app.getAppFn) fun xs conclusion =>
    return conclusion.getAppArgs.filterMap fun t => (xs.idxOf? t).bind (args[·]?)
  if let some target ← targets.findM? (same · value) then return some target
  -- A principle on several values.
  for count in [2:targets.size + 1] do
    let some values := Cases.markerTargets value count | continue
    if ← values.allM fun value => targets.anyM (same · value) then return some value
  let (some x, some equation) := (way.bound[0]?, way.bound[1]?) | return none
  let some (_, obtained, y) := (← instantiateMVars (← inferType equation)).eq? | return none
  unless y == x && (← same obtained value) do return none
  return targets.find? (way.here · == way.here x)

/-- Whether `app` is where the opening `rule` of `value` takes it apart, or another value in its place. -/
def isAnalysis (rule : Name) (value : Expr) (way : Cases.Way) (app : Expr) : MetaM Bool := do
  let some head := app.getAppFn.constName? | return false
  if rule == ``Rule.computation then
    return value.getAppFn.constName?.any fun f => head == f ++ `fun_cases_unfolding
  if (← whnfD (← inferType value)).getAppFn.constName?.any (head == mkCasesOnName ·) then return true
  return rule != ``Rule.inversion && (← taken? rule value way app).isSome

/-- Whether there is nothing to prove in argument `i` of the analysis `app`, for a rule of a type of which a simultaneous
induction claims nothing. -/
def claimsNothing (app : Expr) (i : Nat) : MetaM Bool := do
  let head ← inferType app.getAppFn
  let .forallE _ premise _ _ ← whnf (← instantiateForall head (app.getAppArgs.extract 0 i)) | return false
  forallTelescopeReducing premise fun _ claim => return (← whnfR claim).isConstOf ``True

/-- Whether the values rule out the rule that argument `i` of the inversion `app` proves, of a derivation of the type
`type`: Lean's `cases`, by which the elaborator takes one apart, leaves no goal for it. If it fails it rules out
nothing. -/
def ruledOut (app type : Expr) (i : Nat) : MetaM Bool := do
  let some (.inductInfo info) := app.getAppFn.constName?.bind ((← getEnv).find? ·.getPrefix) | return false
  let major := info.numParams + 1 + info.numIndices
  let left ← try Elab.Term.TermElabM.run' (Cases.casesLeft info type fun _ => pure ())
    catch e => do Unanswered.rethrow e; return false
  return i > major && (left[i - major - 1]?).any (·.isNone)

/-- That the text accounts for each case of the analysis `app` of `value`, which the opening `rule` marks. -/
def analysis (rule : Name) (value? : Option Expr) (way : Cases.Way) (app : Expr) : Judge Unit := do
  let some onward ← onward? app | unread app
  let target? ← value?.mapM fun value => do
    let some target ← taken? rule value way app
      | unknown m!"the proof takes apart another value than{indentExpr value}\nin{indentExpr app}"
    return target
  let holding := onward.premises ++ onward.besides
  checkBeside way app holding (taken? := target?)
  let mut seen := #[]
  for i in holding do
    unless hasMark app.getAppArgs[i]! do
      let needsNone ← match rule, value? with
        | ``Rule.inversion, some value => ruledOut app (← inferType value) i
        | ``Rule.simultaneous, _ | ``Rule.simultaneousParts, _ => claimsNothing app i
        | _, _ => pure false
      if needsNone then continue
      withoutCase app i
    let k ← follow case? (← way.intoCase app i) app.getAppArgs[i]!
    if seen.contains k then leavesOut m!"the proof has case {k} twice"
    seen := seen.push k

/-- The numbers of the cases of the disjunction `D`, which the proof `e` takes apart by `Or.elim`. It omits a case only of a
proposition, where that needs no text. -/
partial def disjuncts (D : Expr) (way : Cases.Way) (e : Expr) : Judge (Array Nat) :=
  follow (way := way) (e := e) fun way e => do
    if let some k ← case? way e omitting then return some #[k]
    unless e.isAppOfArity ``Or.elim 6 do return none
    return some ((← side way e 4) ++ (← side way e 5))
where
  side (way : Cases.Way) (e : Expr) (i : Nat) : Judge (Array Nat) := do
    unless hasMark (e.getArg! i) do withoutCase e i
    disjuncts D (← way.intoCase e i) (e.getArg! i)
  omitting (k : Nat) (way : Cases.Way) (e : Expr) : Judge Unit := do
    unless e.isAppOfArity ``Rule.omitted 2 do return
    let some this := way.premises.reverse.findSome? (·.own.back?) | unread e
    let ofProposition := D.app2? ``Or |>.any fun (p, q) => q == mkNot p
    unless ofProposition && (← needsNoText (e.getArg! 0) this (k == 0)) do
      leavesOut m!"the proof has a case for {← inferType this}, but the text gives none"

/-- The `count` binders with which a case of a stated motive begins, and nothing between them. -/
partial def beginsWith (count : Nat) (e : Expr) : Judge Unit := do
  match count, e.consumeMData with
  | 0, _ => return
  | count + 1, .lam _ _ body _ => beginsWith count body
  | _, .letE _ _ _ body _ => beginsWith count body
  | _, e => unread e

/-- That the text accounts for the simultaneous induction `proof` of a goal's parts, each proved by one of the recursors of
one induction. -/
partial def parts (way : Cases.Way) (proof : Expr) : Judge Unit := do
  let rec each (e : Expr) : List Expr :=
    let e := e.consumeMData
    if e.isAppOfArity ``And.intro 4 then e.appFn!.appArg! :: each e.appArg! else [e]
  let mut first? : Option (Array Expr) := none
  for part in each proof do
    let some (.recInfo r) := (← getEnv).find? (Cases.partRecursorName part) | unread part
    let some (app, _) := Cases.partRecursor? part (r.numParams + r.numMotives + r.numMinors) | unread part
    match first? with
    | some first => unless app.getAppArgs == first do unread part
    | none =>
      first? := some app.getAppArgs
      analysis ``Rule.simultaneousParts none way app

/-- The proofs that `equation` takes its equation from, if it is a part of a conjunction: the proof of that, what that is a
part of in turn, and so on. -/
partial def takenFrom (equation : Expr) : Array Expr :=
  let equation := equation.consumeMData
  if equation.isAppOfArity ``Eq.symm 4 then takenFrom equation.appArg!
  else if equation.isAppOfArity ``And.left 3 || equation.isAppOfArity ``And.right 3 then
    #[equation.appArg!] ++ takenFrom equation.appArg!
  else #[]

/-- That the text accounts for the substitution `e`, whose equation it states, the first of `count?` in its sentence. One
reason for several equations proves their conjunction, and can say more than they do. So the proof can hand it on, but only
to the next substitution of the sentence. The variables `handedOn` stand for such a reason here. -/
partial def substitution (e : Expr) (count? : Option Nat) (handedOn : Array Expr := #[]) : Judge Unit := do
  let equation := e.getArg! 3
  let way : Cases.Way := {
    outer := ← getLCtx
    case? := some { equations := if equation.isAppOfArity ``Eq.symm 4 then #[equation, equation.appArg!] else #[equation] }
    -- A fact in scope is the text's, whatever else it says.
    reasons := handedOn ++ (takenFrom equation).filter (!·.isFVar) }
  followToText (way := way) (e := e.getArg! 5) fun way e => do
    unless e.isAppOfArity ``Rule.substituted 2 do return none
    let (rest, handedOn) := (e.appArg!.consumeMData, way.reasons.filter (·.isFVar))
    let some used := handedOn.find? (rest.containsFVar ·.fvarId!) | return some ()
    unless rest.isAppOfArity ``Rule.substitution 6 && count?.all (· > 1) do
      unknown m!"the proof goes on by the fact{indentExpr (← inferType used)}"
    some <$> substitution rest (count?.map (· - 1)) handedOn

/-- The rules that open an analysis: of a value, the second argument, whose cases the last one proves. -/
def analyses : Array Name := #[``Rule.structural, ``Rule.structuralAt, ``Rule.casesOf, ``Rule.inversion,
  ``Rule.computation, ``Rule.simultaneous]

/-- That the text accounts for what the sentence that reads the proof `e` opens (`unaccounted?`). -/
def judge (e : Expr) (substitutions? : Option Nat) : Judge Unit := do
  let e := e.consumeMData
  let args := e.getAppArgs
  let way ← opening
  if let some rule := analyses.find? (e.isAppOfArity · 4) then
    let value := args[1]!.consumeMData
    follow (way := way) (e := args[3]!) fun way app => do
      unless ← isAnalysis rule value way app do return none
      some <$> analysis rule value way app
  else if e.isAppOfArity ``Rule.simultaneousParts 2 then parts way args[1]!
  else if e.isAppOfArity ``Rule.disjunctionCases 4 then
    let numbers ← disjuncts args[0]! way args[3]!
    unless numbers == Array.range numbers.size do
      leavesOut m!"the proof has the cases {numbers}, not each once in order"
  else if e.isAppOfArity ``Rule.statedMotive 7 then
    for (i, count) in [(4, 1), (5, 4), (6, 1)] do beginsWith count args[i]!
  else if e.isAppOfArity ``Rule.substitution 6 then substitution e substitutions?
  else if e.isAppOfArity ``Rule.unfolding 2 then
    followToText (way := way) (e := args[1]!) fun _ e => return if e.isAppOfArity ``Rule.unfolded 2 then some () else none
  else if let some (i, j) := sidesOfLoss? e then toLessGeneral way e i j
  else if hasMark e && (!isMark e || e.isAppOf ``Rule.induction) then
    -- A strong induction, of a variable or, in what takes one for its value first, of an expression.
    follow (way := way) (e := e) fun way e => do
      unless e.isAppOf ``Rule.induction && e.getAppNumArgs ≥ 3 do return none
      checkBeside way e #[2]
      some <$> followToText (way := ← way.intoCase e 2) (e := e.getArg! 2) fun _ e =>
        return if e.isAppOfArity ``Rule.inductionStep 3 then some () else none

/-- What a sentence that reads the proof `e` leaves out of it, if anything (`judge`), or why there is no answer
(`Unanswered.ofMessage?`). `substitutions?` is how many equations a sentence that substitutes states from there on, none if
the one who asks does not have the text. -/
def unaccounted? (e : Expr) (substitutions? : Option Nat) : MetaM (Option MessageData) := do
  match ← (judge e substitutions?).run with
  | .ok () => return none
  | .error what => return some what

end Arta.Accounted
