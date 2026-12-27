import ArtaReader.Structure
import ArtaReader.Blocks
import ArtaReader.Budget

/-!
# Reusing an argument

"We prove the assertion for f, u; the same argument applies to g, v." `Similarly, q` states the
conclusion of an argument the proof has given for other values, and ArtaReader gives that argument
again: the earlier block's sentences are elaborated once more where each name the substitution
changes is a `let` bound to its image, so that every claim, justification, and check of the
block is made again, and their proof must conclude `q`.

The substitution is found by matching. The replayed block's conclusion, its variables from
before the block made unknowns, is unified with `q`. A variable it leaves open is found from the
hypotheses the block uses, each by its statement under the substitution, as the supposition of
the case y ≤ x answers the one of the case x ≤ y; of the ways they can be found, the one that
changes fewest variables, so that a variable keeps its value where it may; and any variable
still open stays as it is. Under `By symmetry`, if its substituted type prevents that, a unique
reciprocal exchange with another open variable is inferred from their types. Where the match
leaves a choice, the text states the substitution,
`Similarly with g, v for f, u, q`.
-/

namespace Arta

open Lean Meta Elab Tactic

/-- A replay's substitution as the text states it, `with g, v for f, u,`: the images, then the
names of the replayed block's variables they replace, each followed by its comma, the last before
the claim. A name whose comma begins the claim's ending is the claim, not a name replaced: in
`Similarly with Q for P, Q, as desired` the claim is `Q`, which ends `, as desired`.
-/
syntax substitutionClause :=
  &"with" term:max,+ &"for" (atomic(ident notFollowedBy(claimEnding) ","))+

/-- What names a block: its label, `(A)` or `(a)`, or its number, `6.3` or `(6.3)`. -/
syntax blockName := ("(" (ident <|> scientific) ")") <|> scientific

/-- How a replay begins: `Similarly`, or its synonym `Likewise`; `As in (A)`; `By symmetry`; `By
the argument for 6.3`. -/
syntax replayLead := (&"Similarly" <|> &"similarly" <|> &"Likewise" <|> &"likewise") <|>
  ((&"As" <|> &"as") &"in" blockName) <|>
  ((&"By" <|> &"by") (&"symmetry" <|> (&"the" &"argument" &"for" blockName)))

/--
`Similarly, q`: the argument just completed is
given again, for `q`. The block of the claim, case, or part that ends just before the sentence at
its level, or, if the sentence is the first of a block, the block before that one ("Case y ≤ x.
Similarly, |y − x| ≤ M" replays the case x ≤ y), is elaborated again where each name the
substitution changes is a `let` bound to its image: every claim, justification, and check runs
again, a sentence that fails is an error naming it, and the block must conclude `q`. The
substitution unifies the block's conclusion, its variables from before the block unknowns, with `q`;
a variable it leaves open is found from the hypotheses the block uses, by their statements under the
substitution, the way that changes fewest variables; any other keeps its value. Where the match
leaves a choice the text states the substitution, `Similarly with g, v for f, u, q`. `As in (A), q`
and `By the argument for 6.3, q` replay the block labeled or numbered so, `(A) We claim that p` or
part `(a)`; `By symmetry, q` replays as `Similarly` does, by a substitution that exchanges
variables. If an open variable cannot keep its value at the substituted type, `By symmetry`
infers a unique reciprocal, type-correct exchange with another open variable; a choice must be
stated. A substitution that changes nothing is an error, since the sentence would repeat a claim,
and so is a justification: a `Similarly` that does not replay is written out. The claim may end as a
claim does, `, as desired`.
-/
syntax (name := similarlySentence) (priority := default + 1) replayLead
  ((ppSpace substitutionClause) <|> ",") ppSpace formula (atomic(claimEnding))? (justification)? :
  arta_sentence

/-- The name of a block a `blockName` gives: its label, or its number as a display names it. -/
def blockNameOf (stx : Syntax) : Name := Id.run do
  for x in stx.topDown do
    if x.isIdent then return x.getId
    if let some number := x.isLit? scientificLitKind then return .mkSimple number
  return .anonymous

/-- The block a replay's lead names, and whether it says the replay exchanges variables
(`By symmetry`). -/
def replayReference (lead : Syntax) : Blocks.Reference × Bool :=
  let atoms := atomsOf lead
  if atoms.contains "symmetry" then (.previous, true)
  else if ["Similarly", "similarly", "Likewise", "likewise"].any atoms.contains then
    (.previous, false)
  else (.named (blockNameOf lead), false)

/-- The substitution a replay states, `with g, v for f, u`: each name with its image. -/
def statedSubstitution (clause : Syntax) : Array (Syntax × Syntax) :=
  if clause.getKind != ``substitutionClause then #[] else
  let names := clause[3].getArgs.map (·[0])
  names.zip clause[1].getSepArgs

/-- The variables of `block`'s context that its proof or conclusion mentions, with those their
types and values mention, in the context's order: the variables a replay substitutes. -/
def replayedVariables (block : Blocks.Completed) : MetaM (Array LocalDecl) := do
  let decl ← block.goal.getDecl
  let proof ← instantiateMVars (mkMVar block.goal)
  let mut used := (collectFVars (collectFVars {} proof) (← instantiateMVars decl.type)).fvarSet
  for d in decl.lctx.decls.toArray.reverse do
    let some d := d | continue
    unless used.contains d.fvarId do continue
    let mentioned := collectFVars {} (← instantiateMVars d.type)
    let mentioned := match d.value? with
      | some value => collectFVars mentioned value
      | none => mentioned
    for x in mentioned.fvarIds do used := used.insert x
  return decl.lctx.decls.toArray.filterMap id |>.filter fun d =>
    used.contains d.fvarId && !d.isAuxDecl

/-- How a message names a replayed block: by the line that opens it, from its opening sentence
on, as `We claim that p` or `Case x ≤ y`. -/
def describeBlock (block : Blocks.Site) : CoreM MessageData := do
  let fileMap ← getFileMap
  let next := fileMap.lineStart ((fileMap.toPosition block.sentence).line + 1)
  let line := String.Pos.Raw.extract fileMap.source block.sentence next
  return m!"`{line.trimAscii}`"

/-- The first line of a sentence's text, as a message quotes it. -/
def firstLineOf (stx : Syntax) : String :=
  let text := ((stx.getSubstring?.map (·.toString)).getD "").splitOn "\n"
  text.head!.trimAscii.toString

/--
The images of the replayed `block`'s variables `vars` for which its conclusion is `claim`, the
text's `claim` of the sentence `stx`: those `stated` gives first, then by unifying the block's
conclusion with the claim. With `exchange`, as `By symmetry` says, a variable that takes
another's place gives that one its own, where nothing else has. Each hypothesis the block uses
must then be a hypothesis here, its statement under the substitution unifying with that one's;
of the ways they are found to be, the one that changes fewest of the block's variables is the
substitution, and two such are a choice, an error, the substitution to be stated. If none is found
and a limit stopped a comparison, there is no telling whether there is one. A variable
still open keeps its own value, if it is here. Under `By symmetry`, a variable whose substituted
type prevents keeping it may exchange with a unique other open variable of the required type;
both directions must typecheck. This also works when drafting erased justifications has removed
the hypotheses that would otherwise determine the same exchange.
-/
def substitution (stx : Syntax) (block : Blocks.Completed) (vars : Array LocalDecl)
    (claim : Expr) (stated : Array (Syntax × Syntax)) (exchange : Bool) :
    TacticM (Array Expr) := do
  let fvars := vars.map (·.toExpr)
  let isHypothesis ← block.goal.withContext (vars.mapM (isProp ·.type))
  let blockContext := (← block.goal.getDecl).lctx
  let what ← describeBlock block.site
  -- An unknown for each variable, of its type, the earlier variables in it replaced by theirs.
  let mut unknowns : Array Expr := #[]
  for d in vars do
    let type := (← instantiateMVars d.type).replaceFVars (fvars.extract 0 unknowns.size) unknowns
    unknowns := unknowns.push (← mkFreshExprMVar type (userName := d.userName))
  for (name, image) in stated do
    let some d := blockContext.findFromUserName? name.getId
      | throwErrorAt name m!"{name.getId} names no variable of {what}, which this sentence \
          replays"
    let some i := vars.findIdx? (·.fvarId == d.fvarId)
      | throwErrorAt name m!"{what}, which this sentence replays, does not use {name.getId}"
    let value ← classically <| elabTermEnsuringType image (← inferType unknowns[i]!)
    unless ← isDefEq unknowns[i]! value do
      throwErrorAt image m!"{image} cannot replace {name.getId}, of type\
        {indentExpr (← inferType unknowns[i]!)}"
  let conclusion ← instantiateMVars (← block.goal.getType)
  let concludes ← sameByDefinition (conclusion.replaceFVars fvars unknowns) claim
  unless ← concludes.at stx[2] m!"whether this claim is the conclusion of {what}, which this sentence replays" do
    throwErrorAt stx[2] m!"this claim is not the conclusion of {what}, which this sentence \
      replays,{indentExpr conclusion}\nfor any values of that block's variables\
      {if stated.isEmpty then m!"" else m!" with the substitution stated"}"
  let open_ (i : Nat) : TacticM Bool := return (← instantiateMVars unknowns[i]!).isMVar
  -- `By symmetry`: the roles exchanged, each variable that took another's place giving it its
  -- own.
  if exchange then
    for i in [:vars.size] do
      let .fvar taken := ← instantiateMVars unknowns[i]! | continue
      let some j := vars.findIdx? (·.fvarId == taken) | continue
      if j != i && (← open_ j) then discard <| isDefEq unknowns[j]! fvars[i]!
  -- The hypotheses, each by its statement under the substitution so far: of the ways they can
  -- be hypotheses here, the one that changes fewest of the block's variables.
  let hypotheses := (List.range vars.size).filter (isHypothesis[·]!)
  let (found, missing?) ← solutions unknowns vars hypotheses 16
  if found.isEmpty then
    if let some (i, statement, answer) := missing? then
      unless ← answer.at stx m!"whether a hypothesis here states{indentExpr statement}\nwhich the replay of \
          {what} needs for its {vars[i]!.userName}" do
        throwErrorAt stx m!"the replay of {what} needs a hypothesis{indentExpr statement}\nfor its \
          {vars[i]!.userName}, but none is known here"
  let data := ((List.range vars.size).filter (!isHypothesis[·]!)).toArray
  let mut ranked : Array (Nat × Array Expr × MetavarContext) := #[]
  for mctx in found do
    setMCtx mctx
    let values ← data.mapM fun i => instantiateMVars unknowns[i]!
    let changed := (data.zip values).filter fun (i, v) => !v.isMVar && v != fvars[i]!
    ranked := ranked.push (changed.size, values, mctx)
  if let some (least, _, _) := ranked[0]? then
    let best := ranked.filter (·.1 == ranked.foldl (fun m r => min m r.1) least)
    let (_, values, mctx) := best[0]!
    if let some (_, other, _) := best.find? (·.2.1 != values) then
      let j := ((List.range values.size).find? fun j => values[j]! != other[j]!).getD 0
      let name := vars[data[j]!]!.userName
      throwErrorAt stx m!"the replay of {what} can take its {name} to{indentExpr values[j]!}\n\
        or to{indentExpr other[j]!}\nwhich the hypotheses it uses allow alike; state the \
        substitution, `Similarly with t for {name}, q`"
    setMCtx mctx
  -- A variable still open keeps its own value, if it is here.
  for (d, i) in vars.zipIdx do
    unless ← open_ i do continue
    let saved ← saveState
    if (← getLCtx).contains d.fvarId && (← isDefEq unknowns[i]! d.toExpr) then continue
    saved.restore
    if exchange && !isHypothesis[i]! then
      let choices ← exchanges unknowns vars isHypothesis i
      match choices.toList with
      | [(_, mctx)] =>
        setMCtx mctx
        continue
      | (first, _) :: (second, _) :: _ =>
        throwErrorAt stx m!"the replay of {what} can exchange its {d.userName} with \
          {vars[first]!.userName} or {vars[second]!.userName}; state the substitution, \
          `By symmetry with t for {d.userName}, q`"
      | [] => pure ()
    throwErrorAt stx m!"the replay of {what} needs a value for its {d.userName}, which neither \
      the claim nor a hypothesis it uses determines; state it, \
      `Similarly with t for {d.userName}, q`"
  let images ← unknowns.mapM instantiateMVars
  if let some image := images.find? (·.hasExprMVar) then
    throwErrorAt stx m!"the replay of {what} leaves part of its substitution undetermined:\
      {indentExpr image}"
  return images
where
  /-- At most two reciprocal, type-correct exchanges for an open data variable: one is unique,
  two are ambiguous. Trying a pair cannot constrain the next pair's metavariables. -/
  exchanges (unknowns : Array Expr) (vars : Array LocalDecl) (isHypothesis : Array Bool)
      (i : Nat) : MetaM (Array (Nat × MetavarContext)) := do
    unless (← getLCtx).contains vars[i]!.fvarId do return #[]
    let mut found := #[]
    for (other, j) in vars.zipIdx do
      if i == j || isHypothesis[j]! || !(← getLCtx).contains other.fvarId then continue
      unless (← instantiateMVars unknowns[j]!).isMVar do continue
      let saved ← saveState
      if (← isDefEq unknowns[i]! other.toExpr) && (← isDefEq unknowns[j]! vars[i]!.toExpr) then
        found := found.push (j, ← getMCtx)
      saved.restore
      if found.size == 2 then break
    return found
  /-- The ways the block's hypotheses `pending` can each be a hypothesis here, at most `limit`,
  each the metavariable context its unifications leave; if there is none, the first hypothesis
  that none is, with its statement then and `.no`, or one that a limit kept from being compared
  with some, with what stopped it. -/
  solutions (unknowns : Array Expr) (vars : Array LocalDecl) (pending : List Nat) (limit : Nat) :
      MetaM (Array MetavarContext × Option (Nat × Expr × Answer)) := do
    match pending with
    | [] => return (#[← getMCtx], none)
    | i :: rest =>
      unless (← instantiateMVars unknowns[i]!).isMVar do
        return ← solutions unknowns vars rest limit
      let (groups, another) ← candidates unknowns i vars[i]!
      let mut missing := #[]
      if groups.isEmpty || another matches .stopped _ then
        missing := #[(i, ← instantiateMVars (← inferType unknowns[i]!), another)]
      let saved ← getMCtx
      let mut found := #[]
      for (_, mctx) in groups do
        setMCtx mctx
        let (more, missing?) ← solutions unknowns vars rest (limit - found.size)
        found := found ++ more
        missing := missing ++ missing?.toArray
        if found.size ≥ limit then break
      setMCtx saved
      unless found.isEmpty do return (found, none)
      return (found, missing.find? (·.2.2 matches .stopped _) <|> missing[0]?)
  /-- The hypotheses here that the block's hypothesis `d`, unknown `i`, may be, grouped by the
  values they give the variables, each group with the metavariable context its first
  unification leaves: the hypothesis itself first where it is here, then the latest first. And
  whether another may be: `.no`, or what stopped the comparison with one. -/
  candidates (unknowns : Array Expr) (i : Nat) (d : LocalDecl) :
      MetaM (List (List FVarId × MetavarContext) × Answer) := do
    let data ← unknowns.filterM fun u => return !(← isProp (← inferType u))
    let here := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isAuxDecl) |>.reverse
    let ordered := here.filter (·.fvarId == d.fvarId) ++ here.filter (·.fvarId != d.fvarId)
    let mut groups : Array (Array Expr × List FVarId × MetavarContext) := #[]
    let mut another := Answer.no
    for c in ordered do
      let saved ← saveState
      match ← sameByDefinition unknowns[i]! c.toExpr with
      | .yes =>
        let values ← data.mapM instantiateMVars
        let mctx ← getMCtx
        groups := match groups.findIdx? (·.1 == values) with
          | some j => groups.modify j fun (v, cs, m) => (v, cs ++ [c.fvarId], m)
          | none => groups.push (values, [c.fvarId], mctx)
      | .no => pure ()
      | stopped => another := stopped
      saved.restore
    return (groups.toList.map fun (_, cs, m) => (cs, m), another)

/-- The first of `lets` that does not exchange two variables, if one does not. `lets` are the
names a replay binds, each with its value and whether it is a variable's, not a hypothesis's. A
variable's name `x` exchanges when its value is the variable another name `y` denotes `outside`
the `let`s, and `y` is bound to the variable `x` denotes there, as `x` to `y` and `y` to `x`. -/
def unexchanged? (outside : LocalContext) (lets : Array (Name × Expr × Bool)) :
    Option (Name × Expr) :=
  let denoted (n : Name) : Option Expr := (outside.findFromUserName? n).map (·.toExpr)
  lets.findSome? fun (n, value, ofVariable) =>
    if !ofVariable then none else
    let back := match value with
      | .fvar f => (outside.find? f).bind fun other =>
        lets.find? (·.1 == other.userName) |>.map fun (_, v, _) => some v == denoted n
      | _ => none
    if back == some true then none else some (n, value)

/-- The goal of a replay: in the context `lets` extend, the block's sentences, run with
nothing recovered, must prove `goal`. A sentence that fails, by an error it throws or one it
reports, is an error at `stx`, the replaying sentence, naming that sentence; what the replay
reports otherwise, as a draft's suggestion, is the block's, already reported. -/
def runReplay (stx : Syntax) (what : MessageData) (sentences : List Syntax) (goal : MVarId) :
    TacticM Unit := do
  let goals ← getGoals
  let saved ← Core.getMessageLog
  Core.resetMessageLog
  let fails (s : Syntax) (message : MessageData) : TacticM Unit :=
    throwErrorAt stx m!"the replay of {what} fails at its sentence `{firstLineOf s}`:\
      {indentD message}"
  let reported : TacticM (Option MessageData) := do
    return ((← Core.getMessageLog).toList.find? (·.severity == .error)).map (·.data)
  try
    setGoals [goal]
    withoutRecover <| withEnableInfoTree false <|
        withOptions (·.set logReplayed true) do
      for s in sentences do
        tryCatchRuntimeEx (evalTactic s) fun e => do
          fails s ((← reported).getD e.toMessageData)
        if let some message ← reported then fails s message
    let remaining ← getUnsolvedGoals
    unless remaining.isEmpty do
      throwErrorAt stx m!"the replay of {what} leaves a goal open:\
        {indentD (MessageData.ofGoal remaining[0]!)}"
  finally
    Core.setMessageLog saved
    setGoals goals

/-- Replay `block` for the sentence `stx`, its variables `vars` taken to `images`: the block's
sentences elaborated again where each name the substitution changes is a `let` bound to its
image, and its proof, of the block's conclusion read there, `Rule.similarly` inside the `let`s.
With `exchange`, the `let`s must exchange variables (`By symmetry`). -/
def replay (stx : Syntax) (block : Blocks.Completed) (vars : Array LocalDecl)
    (images : Array Expr) (exchange : Bool) : TacticM Expr := do
  let what ← describeBlock block.site
  let sentences ← block.allSentences
  let conclusion ← instantiateMVars (← block.goal.getType)
  let fvars := vars.map (·.toExpr)
  let outside ← getLCtx
  -- A `let` for each variable the substitution changes, in the context's order, its type the
  -- variable's with the earlier ones replaced: its name then denotes its image, even where the
  -- image has the name already, as a case's supposition `this` answers another case's.
  let rec bind (i : Nat) (lets : Array (Name × Expr × Bool)) (bound replacements : Array Expr) :
      TacticM Expr := do
    if h : i < vars.size then
      let d := vars[i]
      let image := images[i]!
      if image == d.toExpr then return ← bind (i + 1) lets bound (replacements.push image)
      let n := d.userName
      let type := (← instantiateMVars d.type).replaceFVars (fvars.extract 0 i) replacements
      let ofVariable := !(← isProp type)
      withLetDecl n type image (kind := .implDetail) fun x =>
        bind (i + 1) (lets.push (n, image, ofVariable)) (bound.push x) (replacements.push x)
    else
      if exchange then
        if let some (n, value) := unexchanged? outside lets then
          throwErrorAt stx[0] m!"`By symmetry` exchanges variables, but the replay of {what} \
            takes its {n} to{indentExpr value}\nwhich it does not take back to {n}"
      let target := conclusion.replaceFVars fvars replacements
      let goal ← mkFreshExprSyntheticOpaqueMVar target
      Blocks.preservingRecord do
        Blocks.openBlocks.modify (·.push block.site)
        runReplay stx what sentences goal.mvarId!
      let proof ← instantiateMVars goal
      if proof.hasExprMVar then
        throwErrorAt stx m!"the replay of {what} leaves part of its proof undetermined"
      mkLetFVars bound (mkApp2 (mkConst ``Rule.similarly) target proof) (usedLetOnly := false)
  bind 0 #[] #[] #[]

@[tactic similarlySentence] def elabSimilarly : Tactic := fun stx => withMainContext do
  if let some j := justificationTerm stx[4] then
    throwErrorAt j "a replay takes no justification: its proof is the block it replays, \
      elaborated again; a claim with a justification of its own begins with another word, as \
      `Also, q := j`"
  if (optionalArg stx[3]).bind namingOfEnding? |>.isSome then
    throwErrorAt stx[3] "a replay names no fact: certification reads a named fact from a step that \
      continues once, and a replay continues into its block as well. State it with another word \
      to name it, as `Also, q, and call this h := j`"
  let (reference, exchange) := replayReference stx[0]
  let claim ← elabProposition stx[2]
  if claim.hasExprMVar then
    throwErrorAt stx[2] m!"the claim is not fully determined:{indentExpr claim}"
  let some pos := stx.getPos? | throwError "a replay is read from the source"
  let completed ← Blocks.liveCompleted
  let some i ← Blocks.find? (completed.map (·.site)) (← Blocks.liveOpened) reference pos
    | throwErrorAt stx[0] (match reference with
        | .previous => m!"nothing to replay: `{firstLineOf stx[0]}` replays the block of the \
            claim, case, or part that ends just before it at its level, or, as the first \
            sentence of a block, the block before that one, and no block does here"
        | .named label => m!"nothing to replay: no earlier block of the proof is labeled \
            ({label.toString (escape := false)})")
  let block := completed[i]!
  let vars ← replayedVariables block
  let images ← substitution stx block vars claim (statedSubstitution stx[1]) exchange
  if images == vars.map (·.toExpr) then
    throwErrorAt stx m!"this replay changes nothing: every variable of \
      {← describeBlock block.site} keeps its value, so that the sentence would repeat the \
      block's conclusion"
  let proof ← replay stx block vars images exchange
  unless ← isDefEq (← inferType proof) claim do
    throwErrorAt stx m!"the replay of {← describeBlock block.site} concludes\
      {indentExpr (← inferType proof)}\nwhich is not the claim{indentExpr claim}"
  useClaim { claim, proof, ending := endingOf stx[3],
             named? := (optionalArg stx[3]).bind namingOfEnding? }

end Arta
