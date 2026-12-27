import ArtaReader.Completion
import ArtaReader.ReadText
import ArtaReader.Standing
import ArtaReader.VisibleNames
import Mathlib.Tactic.SetNotationForOrder

/-!
# The names a text may not choose

`this`, `ih`, and `ih` followed by the name of a variable in scope are the names ArtaReader gives
the implicit facts inside justifications (`ArtaReader/Hygiene.lean`), so the text may not choose
them, wherever it chooses a name. A naming clause, `, and call this h`, and a label, `(h) S`, are
checked where they name the fact (`namedHypothesis`, `nameFact`), and a statement's variables
where it is read (`Preamble.sentenceItems`). The names a sentence binds, its variables, a case's
fields and labels, and what `Define` defines, are checked here, before each sentence
(`refuseReservedNames`), from its parse tree: each identifier in a slot that chooses a name.
-/

namespace Arta

open Lean Elab Tactic Command

/-- The syntax kinds whose own identifiers are names the text chooses: a binder's name, `Let`'s
variables, what `Define` defines, a witness's name, a range's variables, and a label. -/
def choosingKinds : List SyntaxNodeKind :=
  [`Arta.Preamble.bindingName, ``defineTermSentence,
    ``defineByMove, ``defineBySentence, ``typedWitness, ``eachDefine, ``defineApplied, ``eachChoose,
    ``eachArgument, ``witness, ``ranging, ``caseLabel, ``casePremise, ``partSentence]

/-- The identifiers among the arguments of `stx`, through the null nodes that hold a list's
items, but not inside any other node. -/
partial def ownIdents (stx : Syntax) : Array Syntax :=
  stx.getArgs.flatMap fun x =>
    if x.isIdent then #[x] else if x.isOfKind nullKind then ownIdents x else #[]

/-- The constructors a case's pattern `p` names, which the pattern does not choose: the head of
an application, `.c` and `@c`, and the pattern itself where it is one identifier, as `Case zero`.
`Case note aliasTerm H p rest` chooses `aliasTerm`, `H`, `p` and `rest`, not `note`. -/
partial def patternConstructors (p : Syntax) (root := true) : Array Syntax :=
  if p.isIdent then (if root then #[p] else #[])
  else if p.isOfKind ``Lean.Parser.Term.dotIdent || p.isOfKind ``Lean.Parser.Term.explicit then
    Names.identsIn p
  else if p.isOfKind ``Lean.Parser.Term.app then
    let head := if p[0].isIdent then #[p[0]] else patternConstructors p[0] (root := false)
    head ++ p[1].getArgs.flatMap (patternConstructors · (root := false))
  else p.getArgs.flatMap (patternConstructors · (root := false))

/-- The names the sentence `stx` chooses (`choosingKinds`), and a case's pattern's identifiers,
outside its justifications and the sentences of its blocks, which are checked as sentences of
their own; each with whether the text chooses it as a name, which a pattern's constructors
(`patternConstructors`) are not. -/
private partial def chosenNamesWith (isSentence : Syntax → Bool)
    (stx : Syntax) (root : Bool) : Array (Syntax × Bool) :=
  if stx.isOfKind `Arta.justification then #[]
  else if !root && isSentence stx then #[]
  else
    let own := if choosingKinds.contains stx.getKind then ownIdents stx
      else if stx.isOfKind ``sizeInductionSentence then (sizeName? stx).toArray
      else if stx.isOfKind ``strongInductionSentence then
        ((namedInducted? stx[5]).map (·.1)).toArray
      -- `a basis v of V`: only its names are chosen, among the words of its noun phrase.
      else if stx.isOfKind Binders.nounFirstKind then stx[4].getSepArgs
      else #[]
    let pattern := if stx.isOfKind ``caseSentence then
        let constructors := patternConstructors (casePattern stx)
        (Names.identsIn (casePattern stx)).map fun x =>
          (x, !constructors.any fun c => c.getPos? == x.getPos? && c.getId == x.getId)
      else #[]
    own.map (·, true) ++ pattern ++ stx.getArgs.flatMap (chosenNamesWith isSentence · false)

/-- The names chosen in one syntax tree, with the sentence registry read once
for the entire walk. The environment and its grammar stay fixed during it. -/
def chosenNames (env : Environment) (stx : Syntax) (root := true) : Array (Syntax × Bool) :=
  let kinds := NameSet.ofList (sentenceFormKinds env)
  chosenNamesWith (isSentenceSyntaxWithKinds kinds) stx root

/-! ## One meaning for each name -/

/-- A phrase that binds groups of names, `Choose`, `for every` or a formula's `for all`: its words before them, the
groups, and what it says that they satisfy together, `such that p`. -/
structure BinderPhrase where
  lead : String
  groups : Array Binders.Group
  own? : Option Syntax

/-- The first `n` parts of `stx` as the text writes them. -/
private def firstWords? (stx : Syntax) (n : Nat) : Option String :=
  Binders.written? (mkNullNode (stx.getArgs.extract 0 n))

/-- `stx` as such a phrase, if it is one of a sentence's. -/
def sentencePhrase? (stx : Syntax) : Option BinderPhrase := do
  match stx.getKind with
  | ``chooseSentence | ``existSentence | ``choiceMove =>
    return { lead := ← firstWords? stx 1, groups := witnessGroups stx[1], own? := some stx[4] }
  | ``eachPrefix =>
    let (groups, own?) := eachBinders stx
    return { lead := ← firstWords? stx 2, groups, own? }
  | ``forEvery =>
    let .ok range := bindingOf stx | none
    return { lead := ← firstWords? (rangeWords stx) 2, groups := range.groups, own? := range.condition?.map (·.raw) }
  | _ => none

/-- `stx` as such a phrase, if it is one of a formula's. -/
def formulaPhrase? (stx : Syntax) : Option BinderPhrase := do
  if let some (groups, own?, _) := WordFormulas.forAllParts? stx then
    return { lead := ← firstWords? stx 2, groups := Binders.groupsOf groups, own? }
  let (groups, body) ← WordFormulas.thereExistsParts? stx
  return { lead := ← firstWords? stx 2, groups := Binders.groupsOf groups, own? := some body }

/-- What to write where a later group of the phrase says more of the variable that an earlier one binds, as `n > 5` does
in `Choose n ∈ ℕ and n > 5 such that p`: `Choose n ∈ ℕ such that n > 5 ∧ p`. -/
def BinderPhrase.sayMore? (phrase : BinderPhrase) : TermElabM (Option String) := do
  let (new, said) ← Preamble.splitGroups (fun _ => false) phrase.groups
  if said.isEmpty then return none
  let own := (phrase.own?.bind fun p => Preamble.conditionOf? ⟨p⟩).toArray
  return (Preamble.suchThat? new (said ++ own)).map fun whole =>
    s!"To say more about it, write `{phrase.lead} {whole}`."

/-- The first name in a group's bound that has no meaning yet, since only a later group of the phrase binds it, as x in
`Choose y ≤ x and x ∈ ℕ such that p`, and the phrase with that group first: `Choose x ∈ ℕ and y ≤ x such that p`. -/
def BinderPhrase.readEarly? (phrase : BinderPhrase) (hasMeaning : Name → Bool) : Option (Syntax × String) := do
  let groups := phrase.groups
  let (i, j, x) ← (List.range groups.size).findSome? fun i => do
    let stated ← groups[i]!.stated?
    (Names.identsIn stated).findSome? fun x => do
      guard <| !hasMeaning x.getId.getRoot
      let j ← (groups.extract (i + 1) groups.size).findIdx? (·.names.any (·.getId == x.getId.getRoot))
      return (i, i + 1 + j, x)
  let moved := groups.extract 0 i ++ #[groups[j]!] ++ (groups.extract i groups.size).eraseIdx! (j - i)
  let bound ← moved.mapM (Binders.written? ·.ref)
  let own := (phrase.own?.bind Binders.written?).elim "" (s!" such that {·}")
  return (x, s!"{phrase.lead} {" and ".intercalate bound.toList}{own}")

/-- Names that a sentence binds together, each where the text writes it, and whether they keep their
meaning after it: a choice's witnesses, a definition and a named fact do, a claim's range and the
prefix `For each k` do not. -/
structure Bound where
  names : Array (Name × Syntax)
  stays : Bool
  /-- Whether they name facts, and no values. -/
  areFacts : Bool := false
  phrase? : Option BinderPhrase := none
  /-- What to write instead of a name that a variable has already; nothing for a range, `for every
  y ∈ ℝ`, whose names are new whatever had the letters before the sentence. -/
  instead? : Option String := some Names.chooseAnother

/-- `names` bound together (`Bound`). -/
private def bound (names : Array Syntax) (stays : Bool) : Bound :=
  { names := names.map fun x => (x.getId, x), stays }

/-- A defined name, with the name of its equation, `x_def` (`defineAs`). -/
private def defined (x : Syntax) : Bound :=
  { names := #[(x.getId, x), ((defIdent ⟨x⟩).getId, x)], stays := true }

/-- What the node `stx` of a sentence binds itself: variables, apart from a `Let`'s
(`Preamble.refuseBoundAgain`), definitions, and the facts it names (`VisibleNames.sitesHere`). A
name that a sentence takes up rather than binds is not among them: a witness that `taking x = t`
supplies, and the arguments in `define w k`, which repeat the prefix's. A case's fields are named
where the case opens (`nameCaseBinders`), since what is in scope there depends on the case. -/
private def boundHere (env : Environment) (stx : Syntax) : Array Bound :=
  let idents (names : Array Ident) : Array Syntax := names.map (·.raw)
  if let some phrase := sentencePhrase? stx then
    let names := idents (Binders.namesOf phrase.groups)
    let isRange := stx.isOfKind ``forEvery
    let isChoice := !isRange && !stx.isOfKind ``eachPrefix
    let instead? := if isRange then none else some Names.chooseAnother
    #[{ bound names isChoice with phrase? := some phrase, instead? }]
  else match stx.getKind with
  -- The names that a list binds in any scope. What else an `If` binds depends on what is in scope
  -- (`underBinding`).
  | ``ifSentence | ``ifBinding => match bindingOf stx[1] with
    | .ok binding => #[bound (idents binding.alwaysBinds) false]
    | .error _ => #[]
  | ``statedMotive => #[bound #[stx[4]] false]
  | ``sizeInductionSentence => #[bound (sizeName? stx).toArray true]
  | ``strongInductionSentence => #[bound ((namedInducted? stx[5]).map (·.1)).toArray true]
  | ``defineTermSentence | ``eachDefine | ``eachChoose => (ownIdents stx)[0]?.toArray.map defined
  -- `Let x = t` and `Let x : τ = t` define.
  | ``letSentence => (letDefinition? stx).toArray.map fun (x, _) => defined x
  | ``defineApplied =>
    -- `Define w k = e`: the parameters are bound in the definition.
    let names := ownIdents stx
    names[0]?.toArray.map defined ++ #[bound (names.extract 1 names.size) false]
  | ``defineBySentence | ``defineByMove =>
    -- `Define w : τ by w k = e`: so are the formula's arguments.
    (ownIdents stx)[0]?.toArray.map defined ++ #[bound (stx.getArgs.flatMap formulaArguments) false]
  | ``definePropertiesSentence | ``definePropertiesBlock =>
    let (x, witness, _, _) := propertyDefinitionParts env stx
    #[bound #[witness] false, defined x]
  | _ => (VisibleNames.sitesHere stx).map fun site =>
    { names := #[(site.name, site.named)], stays := true, areFacts := true }

/-- What the sentence `stx` binds, in order, outside its justifications and the sentences of its
blocks, which bind their own. The move of a sentence with reasons, `By X, there exist …`, is the
sentence's. -/
private partial def boundIn (env : Environment) (isSentence : Syntax → Bool) (stx : Syntax)
    (root := true) : Array Bound :=
  if stx.isOfKind `Arta.justification || (!root && isSentence stx) then #[]
  else if isGeneralSentence stx then
    let parts := generalParts stx
    parts.reasons.flatMap (boundIn env isSentence · false) ++ boundIn env isSentence parts.move
  else boundHere env stx ++ stx.getArgs.flatMap (boundIn env isSentence · false)

/-- How many variables `goal` is about, two for `∀ x, x > 0 → ∀ y, p`: as many as a proof's `Let`s can introduce. -/
private def variablesOf (goal : Expr) : MetaM Nat :=
  Meta.forallTelescopeReducing goal fun xs _ => return (← xs.filterM fun x => do
    return !(← x.fvarId!.getBinderInfo).isInstImplicit && !(← Meta.isProof x)).size

/-- Refuse a name that the sentence `stx` binds where it already has a meaning, in the argument or
from the same sentence (`Names.meaning?`). The proof's goal there is `goal`. -/
def refuseBoundNames (stx : Syntax) (goal : Expr) : TermElabM Unit := do
  let mut scope ← Names.scopeHere
  if stx.isOfKind ``letSentence && (letDefinition? stx).isNone then
    return ← Preamble.refuseBoundAgain scope (← Preamble.letItems stx[1]) (.proof (← variablesOf goal))
  let env ← getEnv
  let kinds := NameSet.ofList (sentenceFormKinds env)
  for binding in boundIn env (isSentenceSyntaxWithKinds kinds) stx do
    let mut within := scope
    if let some (x, instead) := binding.phrase?.bind (·.readEarly? fun n => (Names.meaning? scope n).isSome) then
      throwErrorAt x (Bounds.unbound x.getId.getRoot s!". Write `{instead}`.")
    for (n, ref) in binding.names, i in [0:binding.names.size] do
      let isAgain := (binding.names.extract 0 i).any (·.1 == n)
      let more? ← if isAgain then binding.phrase?.elim (pure none) (·.sayMore?) else pure none
      Names.refuseBoundName within n ref (more? <|> binding.instead?) (pure binding.areFacts)
      within := within.enter n (isFact := binding.areFacts)
    if binding.stays then scope := within

/-- Before each sentence: a name it chooses that is reserved (`Hygiene.reservedMessage?`), or that
already has a meaning (`refuseBoundNames`), is refused there, its error final (`no_fallback`).
Otherwise the sentence's own elaborators run. A case's constructor is checked only against
ArtaReader's own names, `this` and `ih…`. -/
@[no_fallback] def refuseReservedNames : Tactic := fun stx => do
  unless ← Hygiene.enabled do throwUnsupportedSyntax
  if (← getUnsolvedGoals).isEmpty then throwUnsupportedSyntax
  withMainContext do
    for (x, chosen) in chosenNames (← getEnv) stx do
      Hygiene.checkChosenName x x.getId (asWord := chosen)
    refuseBoundNames stx (← getMainTarget)
  throwUnsupportedSyntax

/-! ## Binders inside formulas -/

-- Mathlib declares `x ⊆ S`, `x ⊂ S`, `x ⊇ S` and `x ⊃ S` for the order of sets. These bounds too are
-- read before their variable is bound: the latest macro is tried first.
attribute [macro Lean.«termSatisfies_binder_pred%__»] Bounds.readPredicateBefore

/-- The names in `stx` that its sentences and headings bind or take up. Each is decided before its
sentence runs (`refuseBoundNames`), where the heading is read (`Preamble.refuseBoundAgain`) or where
the case opens (`nameCaseBinders`). -/
private partial def sentenceNamesIn (env : Environment) (stx : Syntax) : Array Syntax :=
  if stx.isOfKind `Arta.justification then #[] else
  let own := (boundHere env stx).flatMap (·.names.map (·.2)) ++
    (if stx.isOfKind ``Binders.letBinders || stx.isOfKind ``proofLetBinders then
      (Binders.namesOf (Binders.groupsOf stx)).map (·.raw)
    else if stx.isOfKind ``caseSentence then (casePatterns stx).flatMap Names.identsIn
    else #[])
  own ++ stx.getArgs.flatMap (sentenceNamesIn env)

/-- Whether `place` stands in `stx`. -/
private def isAround (place : String.Pos.Raw) (stx : Syntax) : Bool :=
  stx.getPos?.any (· ≤ place) && stx.getTailPos?.any (place < ·)

/-- The innermost node of `stx` around `place` for which `p` holds. -/
private partial def innermostAround? (p : Syntax → Bool) (place : String.Pos.Raw) (stx : Syntax) :
    Option Syntax :=
  (stx.getArgs.find? (isAround place)).bind (innermostAround? p place) <|>
    if p stx then some stx else none

/-- The tokens of `stx` outside its justifications. -/
private partial def tokensOutside (stx : Syntax) : Array Syntax :=
  if stx.isOfKind `Arta.justification then #[]
  else if stx.isIdent || stx.isAtom then #[stx]
  else stx.getArgs.flatMap tokensOutside

/-- The defining sentences that bind names with no binder in the text: the fields of a structure, and
the names that a clause of a smallest set leaves unbound. -/
private def bindingWithoutBinder : List Name :=
  [`Arta.Structures.structureSentence, `Arta.Definitions.inductiveSentence]

/-- What a sum or a product is called, `∑ i, x i`; its body is the node's last argument. -/
private def sumWord? (stx : Syntax) : Option String :=
  if stx.getNumArgs < 3 || !stx[0].isAtom then none
  else if stx[0].getAtomVal.startsWith "∑" then some "sum"
  else if stx[0].getAtomVal.startsWith "∏" then some "product"
  else none

/-- The innermost sum or product around `place` in `stx`, and what follows it in its formula, nearest
first, up to a closing bracket; and whether one closed, or the formula ended. -/
private partial def sumAround? (place : String.Pos.Raw) (stx : Syntax) (inText := true) :
    Option (Syntax × Array Syntax × Bool) := do
  -- A node of the text's own, or a list of its formulas, is no part of a formula.
  let inText := stx.getKind.getRoot == `Arta || (inText && stx.isOfKind nullKind)
  let i ← stx.getArgs.findIdx? (isAround place)
  match sumAround? place stx[i] inText with
  | none => if (sumWord? stx).isSome then some (stx, #[], false) else none
  | some (sum, after, true) => some (sum, after, true)
  | some (sum, after, false) =>
    if inText then return (sum, after, true)
    let rest := stx.getArgs.extract (i + 1) stx.getNumArgs
    let closes (x : Syntax) : Bool := x.isAtom &&
      [")", "]", "}", "⟩", "|", "‖", "⌋", "⌉"].contains x.getAtomVal.trimAscii.toString
    match rest.findIdx? closes with
    | some j => some (sum, after ++ rest.extract 0 j, true)
    | none => some (sum, after ++ rest, false)

/-- What to write where the index `n` of the sum around `place` comes again after it, with no bracket
closed between, for an earlier variable (`isEarlier`), as the second i of `∑ i, x i + y i` does:
another letter for the sum, or the sum with its brackets, `∑ i, (x i + y i)`, where that takes in
each such i. -/
private def sumAdvice? (n : Name) (place : String.Pos.Raw) (sentence : Syntax)
    (isEarlier : Syntax → Bool) : Option String := do
  let (sum, after, _) ← sumAround? place sentence
  let word ← sumWord? sum
  let body := sum[sum.getNumArgs - 1]
  guard <| (← body.getPos?) > place
  let fromLast ← after.reverse.findIdx? fun x => (Names.identsIn x).any isEarlier
  let rest := after.extract 0 (after.size - fromLast)
  let whole? : Option String := do
    guard <| rest.all fun x => !x.isAtom || ["+", "-"].contains x.getAtomVal.trimAscii.toString
    let head := mkNullNode (sum.getArgs.extract 0 (sum.getNumArgs - 1))
    return s!"{← Binders.written? head} ({← Binders.written? (mkNullNode (#[body] ++ rest))})"
  let write := (whole?.map (s!"write `{·}`, or ")).getD ""
  return s!"The {n} after the {word} is that one: {write}choose another letter for the {word}."

/-- **Binders inside a formula.** A name that a formula binds is its own until the formula ends, so
the formula may take the letter of a variable that an earlier sentence bound, as mathematics does:
after n is chosen, `Then ∃ n : ℕ, p n`. It may not where a reader could take the one for the other:
where the same sentence bound the earlier one, where the binder's own bound uses it, `∃ n ≥ n`, and
where it is a sum's index and the sum is followed by the earlier one (`sumAdvice?`). A standing
definition's name, and a name under which another has it as its subscript (`Names.subscripted?`), no
formula binds.

The refusals for the binders of a text, each with its place. `texts` are the text and then the parts
of it that were read later (`ReadText.textsOf`). `trees` are what elaborating it recorded, each binder
with its own scope, and `names` the other names in force. The names `decided`, which its sentences bind,
are left out. Where the text is a part of a sentence, `taken` are the names that the sentence has bound
before it. -/
def misleadingBinders (env : Environment) (texts : Array Syntax) (decided : Array Syntax)
    (names : Names.Scope) (trees : PersistentArray InfoTree) (taken : Array Name := #[]) :
    IO (Array (Syntax × String)) := do
  let places (names : Array Syntax) : Std.HashSet String.Pos.Raw :=
    Std.HashSet.ofArray (names.filterMap (·.getPos?))
  -- A name is written where a token stands around it: its own, or a clause that the command keeps as one
  -- token, as `with` does. The whole text does not tell: one that the reader puts together, as the condition
  -- of a choice for each k, does not stand around its names.
  let tokens := texts.flatMap tokensOutside
  let written := places (tokens.filter (·.isIdent))
  let clauses := tokens.filter fun token => token.isAtom && token.getAtomVal.any Char.isWhitespace
  let isWritten (place : String.Pos.Raw) : Bool :=
    written.contains place || clauses.any (isAround place)
  let decided := places decided
  let kinds := NameSet.ofList (textSentenceKinds env)
  -- A text that was read later may hold a sentence, and it stands in one of the text that keeps it.
  let sentenceAt (place : String.Pos.Raw) : Syntax :=
    (texts.findSomeRev? fun text => do
      guard (isAround place text)
      innermostAround? (kinds.contains ·.getKind) place text).getD (texts[0]?.getD .missing)
  let mut found : Array (Syntax × String) := #[]
  let mut refused : Std.HashSet String.Pos.Raw := {}
  for tree in trees do
    let variables := tree.foldInfo (init := #[]) fun ctx info found => match info with
      | .ofTermInfo ti => if ti.expr.consumeMData.isFVar then found.push (ctx, ti) else found
      | _ => found
    let binders := variables.filterMap fun (ctx, ti) => do
      guard ti.isBinder
      return (ctx, ti, ti.expr.consumeMData.fvarId!, ← ti.stx.getPos? (canonicalOnly := true))
    -- A structure's set and an axiom's element stand here at their words, though the text's binders
    -- are not theirs: any binder's place counts.
    let boundAt := variables.foldl (init := (∅ : Std.HashMap FVarId String.Pos.Raw))
      fun found (_, ti) => match ti.isBinder, ti.stx.getPos? with
        | true, some place => found.insert ti.expr.consumeMData.fvarId! place
        | _, _ => found
    for (ctx, ti, x, place) in binders do
      unless isWritten place && !decided.contains place && !refused.contains place do continue
      let some d := ti.lctx.find? x | continue
      let scope := { names with context := ti.lctx }.before d
      let sentence := sentenceAt place
      -- `For all x ∈ ℝ and x > 0`: the phrase says more of its own variable.
      let more? ← match innermostAround? (formulaPhrase? · |>.isSome) place sentence |>.bind formulaPhrase? with
        | some phrase => ctx.runMetaM ti.lctx phrase.sayMore?.run'
        | none => pure none
      let advice? : Option String := do
        let some (.declared earlier) := Names.meaning? scope d.userName | none
        let isOwn := match boundAt[earlier.fvarId]? with
          | some bound => isAround bound sentence
          | none => bindingWithoutBinder.contains sentence.getKind
        if isOwn || taken.contains d.userName then return more?.getD Names.chooseAnother
        let uses := variables.filter fun (_, use) => use.expr.consumeMData == .fvar earlier.fvarId
        -- In its own bound `d` is out of the text's reach (`Bounds.readBefore`).
        if uses.any fun (_, use) => (use.lctx.find? x).any (·.userName != d.userName) then
          return Names.chooseAnother
        let isEarlier (stx : Syntax) : Bool := uses.any fun (_, use) => use.stx.getPos? == stx.getPos?
        sumAdvice? d.userName place sentence isEarlier
      try ctx.runMetaM ti.lctx (Names.refuseBoundName scope d.userName ti.stx advice? (Names.isFact d))
      catch e =>
        refused := refused.insert place
        found := found.push (ti.stx, toString e)
  return found

/-- Refuse each misleading binder of a command of Arta's (`misleadingBinders`), in every text that it
writes, and of each that stands in one of Lean's, as a heading under `set_option … in` does. Like the clash
guard, this cannot be switched off. -/
def formulaNamesLinter : Linter where
  run stx := do
    let isArtas (command : Syntax) : Bool := command.getKind.getRoot == `Arta
    let commands := if isArtas stx then #[stx] else (Validate.commandsIn stx).filter isArtas
    if commands.isEmpty then return
    let env ← getEnv
    let trees ← getInfoTrees
    let later := (← ReadText.textsOf stx trees).filter (·.isLater)
    let texts := commands ++ later.map (·.stx)
    for (binder, said) in ← misleadingBinders env texts (texts.flatMap (sentenceNamesIn env))
        (← Names.namesInForce) trees do
      logErrorAt binder said
  name := `arta.formulaNames

initialize addLinter formulaNamesLinter

-- Check, before each sentence of every form declared so far, the names it chooses
-- (`refuseReservedNames`). Not a sentence, so not documented as one in the vocabulary.
run_cmd do
  for kind in (sentenceFormKinds (← getEnv)).filter (!productionKinds.contains ·) do
    elabCommand (← `(attribute [tactic $(mkIdent kind)] Arta.refuseReservedNames))

end Arta
