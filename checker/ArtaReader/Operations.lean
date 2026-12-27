import ArtaReader.Words
import ArtaReader.OperationSyntax

/-!
# Operations on facts

"Applying T to both sides of this equation, we get Tv = b₁Tv₁ + ⋯": an operation on a fact
derives a new fact, from which the claim follows. The derived fact is computed from the
text, by congruence: applying `f` to both sides of `a = b` gives `f a = f b`, adding `t`
gives `a + t = b + t`, and adding two equations gives the sums of their sides. The claim's
justification must use the derived fact, as `Because` requires of its reason (`Rule.because`).
The derived fact is the latest fact there, and is named `this`, as every fact a sentence
leaves is; the equations operated on are not seen. An equation is a fact that states one,
as written or once the definitions at its head are unfolded: `SameDim u v`, defined as
`dimOf u = dimOf v`, is an equation, but `x ∈ null T` is a membership.
-/

namespace Arta

open Lean Meta Elab Term Tactic

/-- The latest equation: "the equation above", "this equation", "the last equation". -/
syntax latestFact := (&"the" <|> &"this") (&"last")? (&"equation" <|> &"inequality") (&"above")?

/-- The equation an operation applies to: the latest, or one named by a term, as `hx`. -/
syntax factRef := atomic(latestFact) <|> term:max

/-- The two latest equations, in order: "these two equations", "the last two equations". -/
syntax factPair := (&"these" <|> (&"the" &"last")) &"two" (&"equations" <|> &"inequalities")

/-- One replacement of a variable by a value: `w with u`. -/
syntax replacement := ident &"with" replacementTerm

/-- The closed operand shapes of a library-declared operation. The verb is an identifier;
its meaning comes from `@[operation]`, never from a fixed list of gerunds. -/
syntax operationUnary := ident bothSidesTerm (&"to" <|> &"from") &"both" &"sides" &"of" factRef
syntax operationPair := ident factPair
syntax operationDifference := ident factRef &"from" factRef
syntax operationScale := ident &"both" &"sides" &"of" factRef " by" factorTerm
  (&"on" &"the" (&"left" <|> &"right"))?
syntax operationTakeValue := &"Taking" ident " = " valueTerm (" in" factRef)?
syntax operationTakeNamed := &"Taking"
  (atomic(ident ident &"of") <|> (ident &"of")) &"both" &"sides" &"of" factRef
syntax operationTakeBare := &"Taking" ident ident (&"now")?
syntax operationReplace := &"Replacing"
  sepBy1(replacement, ",", (", " (&"and")?) <|> &"and") " in" factRef
syntax operation := unindexedOperation(atomic(operationUnary) <|> atomic(operationPair) <|>
  atomic(operationDifference) <|> atomic(operationScale) <|> atomic(operationTakeValue) <|>
  atomic(operationTakeNamed) <|> atomic(operationTakeBare) <|> operationReplace)

/-- The operand form inside an operation's parser alias. -/
def operationForm (op : Syntax) : Syntax :=
  if op.getKind == ``operation then op[0] else op

/-- How an operation leads to its claim. -/
syntax operationLead :=
  (", " ((&"we" (&"get" <|> &"have" <|> &"obtain" <|> (&"find" &"that") <|> (&"see" &"that"))) <|>
    &"getting")) <|>
  &"gives" <|> &"produces" <|> &"yields" <|> (&"shows" &"that")

/--
`Applying f to both sides of the equation above, we get q` (also `Apply f …, getting q`,
and `gives`, `produces`, `yields`, `shows that`): the operation derives a fact from an
equation, and `q` follows from it, not from the equation operated on, which the
justification of `q` does not see; it must use the fact derived, which it calls `this`. The
equation is the latest ("the equation above", "this equation", "the last equation") or a
named one; "the equation above" is the latest fact that is an equation, as written or once
its definitions are unfolded, and "these two equations" the latest two. A relation with
notation of its own, as the congruence `a ≡ b [ZMOD n]`, is no equation, though its definition
is one. Applying `f` to both sides of `a = b` gives `f a = f b`; `Adding t to both sides`,
`a + t = b + t`; `Subtracting t from both sides`, `a - t = b - t`; `Multiplying both sides
… by t`, `t * a = t * b` (or `t • a = t • b`; `on the right`, `a * t = b * t`); `Dividing
both sides … by t`, `a / t = b / t`; `Adding these two equations` (or `the last two`),
`a₁ + a₂ = b₁ + b₂`; `Subtracting these two equations`, `a₁ - a₂ = b₁ - b₂`, the earlier
first; `Subtracting the last equation from 2.29`, the display numbered 2.29 minus it. `Taking x = t` (optionally `in` a fact) and `Replacing x with t in` a fact give a fact
"for all x, …" at `t`: "taking u = v₁ − v₂ shows that v₁ − v₂ = 0", the latest fact about
an `x` if none is named; `Replacing w with u, S with I, and T with I in 3.81` replaces several
variables of a fact or of a result the book numbers. `Taking square roots of both sides of
the inequality above` applies the monotonicity a book declares for the phrase
(`@[operation "square roots"]`), and to an equation the function; `Taking square roots now`
(or without `now`) takes the latest equation or inequality. An operand that is not a name is
parenthesized.
-/
syntax (name := operationSentence) operation operationLead claimChain : arta_sentence

/-- Whether the text writes applications of `head` in notation of its own, as
`a ≡ b [ZMOD n]` writes `Int.ModEq n a b`: Lean's `notation` gives the constant an unexpander. -/
def hasNotation (head : Name) : CoreM Bool :=
  return !(PrettyPrinter.Delaborator.appUnexpanderAttribute.getValues (← getEnv) head).isEmpty

/-- The equation the proposition `type` states, as written, or once the definitions at its
head are unfolded: `SameDim u v`, defined as `dimOf u = dimOf v`, states that equation. A
class's operation is not unfolded, nor an instance: `x ∈ null T` is a membership, not the
equation `T x = 0` it unfolds to, as a reader sees it. Nor is a relation with notation of its
own: `a ≡ b [ZMOD n]` is a congruence, not the equation `a % n = b % n`. -/
def equationType? (type : Expr) : MetaM (Option Expr) := do
  let mut type := (← instantiateMVars type).consumeMData
  if type.isAppOfArity ``Eq 3 then return some type
  unless ← isProp type do return none
  for _ in [:8] do
    let reduced ← whnfR type
    if reduced.isAppOfArity ``Eq 3 then return some reduced
    let some head := type.getAppFn.constName? | return none
    if (← isProjectionFn head) || (← isInstance head) || (← hasNotation head) then return none
    let some unfolded ← unfoldDefinition? type | return none
    type := unfolded.headBeta
    if type.isAppOfArity ``Eq 3 then return some type
  return none

/-- The latest `count` equations of the local context (`equationType?`), earliest first. -/
def latestEquations (count : Nat) : MetaM (Array LocalDecl) := do
  let definitions ← definitionEquations.get
  let mut equations := #[]
  -- Latest first, so that only the facts after the equations sought are unfolded.
  for decl in (← getLCtx).decls.toArray.reverse.filterMap id do
    if equations.size == count then break
    -- A definition's equation is never the latest (`definitionEquations`).
    if decl.isImplementationDetail || definitions.contains decl.fvarId then continue
    if (← equationType? decl.type).isSome then equations := equations.push decl
  return equations.reverse

/-- What an operation derives: the fact, its proof, and the equations it operated on,
in the order the text names them. -/
structure Derivation where
  proof : Expr
  fact : Expr
  sources : Array Expr
  /-- The chosen library declaration, or the logical rule for instantiation/replacement. -/
  operationName : Name := .anonymous
  /-- Typed operands resolved by the source declaration application, before expansion. -/
  operands : Array Expr := #[]

/-- An operation's operand grammar, independent of its mathematical meaning. -/
inductive OperationSlots where
  | both_sides | from_both_sides | equations | from_equations | both_sides_by | left | right | taking
  deriving BEq, Inhabited, Repr

/-- A declared congruence or monotonicity, and the syntax it reads. Reducible declarations
expand once, preserving the congruence proof a reader independently recomputes. -/
structure OperationDecl where
  name : Name
  phrase : String
  slots : OperationSlots
  functionOperand : Bool := false
  deriving Inhabited

initialize operationExtension : SimpleScopedEnvExtension OperationDecl (Array OperationDecl) ←
  registerSimpleScopedEnvExtension { addEntry := Array.push, initial := #[] }

/-- Declare the phrase and a closed operand shape on a congruence or monotonicity lemma.
The default shape is `Taking phrase of both sides`. Arithmetic declarations use `to :=`
`both_sides`, `from_both_sides`, `equations`, `left`, or `right`. -/
syntax (name := operationAttribute) "operation" str ("(" &"to" ":=" ident ")")?
  ("(" &"operand" ":=" ident ")")? : attr

initialize registerBuiltinAttribute {
  name := `operationAttribute
  descr := "a library-declared operation on facts"
  add := fun decl stx kind => do
    let some phrase := stx[1].isStrLit? | throwError "write an operation phrase as a string"
    if phrase.isEmpty || phrase != phrase.trimAscii.toString then
      throwError "an operation phrase is nonempty and has no surrounding spaces"
    let slots ← if stx[2].getNumArgs == 0 then pure OperationSlots.taking else
      match stx[2][3].getId with
      | `both_sides => pure .both_sides
      | `from_both_sides => pure .from_both_sides
      | `equations => pure .equations
      | `from_equations => pure .from_equations
      | `both_sides_by => pure .both_sides_by
      | `left => pure .left
      | `right => pure .right
      | `taking => pure .taking
      | _ => throwError "unknown operation slot shape"
    let functionOperand ← if stx[3].getNumArgs == 0 then pure false else
      if stx[3][3].getId == `function then pure true
      else throwError "the operand modifier is `function`"
    let phrase := if slots == .taking then phrase else phrase.toLower
    operationExtension.add { name := decl, phrase, slots, functionOperand } kind
}

/-- The library part of an operation, read without elaborating any formula. Instantiation
and replacement are logical rules and have no library declaration. -/
structure OperationCall where
  phrase : String
  slots : OperationSlots
  operand? : Option Syntax := none
  references : Array Syntax := #[]
  latestTwo : Bool := false
  deriving Inhabited

/-- The written operation, normalized to its phrase and slots. -/
def operationCall? (op : Syntax) : Option OperationCall := Id.run do
  let op := operationForm op
  let verb := op[0].getId.toString.toLower
  match op.getKind with
  | ``operationUnary => return some {
      phrase := verb, slots := if firstAtom op[2] == "from" then .from_both_sides else .both_sides
      operand? := some op[1], references := #[op[6]] }
  | ``operationPair => return some { phrase := verb, slots := .equations, latestTwo := true }
  | ``operationDifference => return some {
      phrase := verb, slots := .from_equations, references := #[op[1], op[3]] }
  | ``operationScale => return some {
      phrase := verb, slots := if op[7].getNumArgs == 0 then .both_sides_by
        else if firstAtom op[7][2] == "right" then .right else .left
      operand? := some op[6], references := #[op[4]] }
  | ``operationTakeNamed =>
    let words := op[1].getArgs.pop
    return some {
      phrase := " ".intercalate (words.toList.map (·.getId.toString))
      slots := .taking, references := #[op[5]] }
  | ``operationTakeBare => return some {
      phrase := s!"{op[1].getId} {op[2].getId}", slots := .taking }
  | _ => return none

/-- Candidate declarations, in library order. `Apply` is the imperative spelling of `applying`. -/
def operationCandidates (env : Environment) (call : OperationCall) : Array OperationDecl :=
  let phrase := if call.slots != .taking && call.phrase == "apply" then "applying" else call.phrase
  (operationExtension.getState env).filter fun entry =>
    entry.phrase == phrase && (entry.slots == call.slots ||
      -- A left operation supplies the conventional unqualified spelling too. A neutral
      -- `by` operation (division) does not thereby acquire an `on the left` spelling.
      call.slots == .both_sides_by && entry.slots == .left)

/-- What the implicit-reference words select, before a formula is elaborated. -/
inductive OperationSelection where
  | equations | equation | inequality | relation | about (name : Name)

/-- Retain the native reference rule independently of declaration lookup. -/
def operationSelectionOf (op : Syntax) : OperationSelection :=
  let op := operationForm op
  if op.getKind == ``operationTakeValue then
    if op[4].getNumArgs == 0 || op[4][1][0].getKind == ``latestFact
      then .about op[1].getId else .equations
  else if op.getKind == ``operationReplace then
    if op[3][0].getKind == ``latestFact
      then .about op[1].getSepArgs[0]![0].getId else .equations
  else if op.getKind == ``operationTakeNamed then
    if op[5][0].getKind != ``latestFact then .equations else
      if firstAtom op[5][0][2] == "inequality" then .inequality else .equation
  else if op.getKind == ``operationTakeBare then .relation
  else .equations

/-- A declaration's metadata, only while its attribute is in scope. -/
def operationDeclaration? (env : Environment) (name : Name) : Option OperationDecl :=
  (operationExtension.getState env).find? (·.name == name)

/-- The latest fact relating two sides: the latest equation, or for "the inequality above"
the latest inequality; with `either`, the latest fact of either kind. -/
def latestRelation (inequality : Bool) (either := false) : MetaM (Option LocalDecl) := do
  let mut found := none
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    let isInequality := type.isAppOfArity ``LE.le 4 || type.isAppOfArity ``LT.lt 4 ||
      type.isAppOfArity ``GE.ge 4 || type.isAppOfArity ``GT.gt 4
    let isEquation := type.isAppOfArity ``Eq 3
    if (either && (isInequality || isEquation)) || (inequality && isInequality) ||
        (!inequality && isEquation) then
      found := some decl
  return found

/-- The equation a `factRef` names, as its proof, type, and sides. -/
def referredEquation (ref : Syntax) : TermElabM (Expr × Expr × Expr × Expr) := do
  let proof ← if ref[0].getKind == ``latestFact then match ← latestEquations 1 with
        | #[fact] => pure fact.toExpr
        | _ => throwErrorAt ref "the text operates on the latest equation, but there is none"
      else if let some number := ref[0].isLit? scientificLitKind then
        -- A display the proof has numbered.
        match (← getLCtx).findFromUserName? (.mkSimple number) with
        | some decl => pure decl.toExpr
        | none => throwErrorAt ref m!"no display of the proof is numbered {number}"
      else instantiateMVars (← elabTerm ((← Hygiene.visibleReason? ref[0]).getD ref[0]) none)
  equationOf ref proof

where
  /-- `proof`, stating its equation (`equationType?`), and the equation's type and sides. -/
  equationOf (ref : Syntax) (proof : Expr) : TermElabM (Expr × Expr × Expr × Expr) := do
    let some equation ← equationType? (← inferType proof)
      | throwErrorAt ref m!"the text operates on both sides of an equation, but the fact is\
          {indentExpr (← inferType proof)}"
    let some (type, a, b) := equation.eq? | unreachable!
    let stated := (← instantiateMVars (← inferType proof)).consumeMData
    let proof ← if stated == equation then pure proof else mkExpectedTypeHint proof equation
    return (proof, type, a, b)

/-- `proof` with its type's sides beta-reduced: what a congruence derives, stated as the
text computes it. -/
def derived (proof : Expr) : MetaM (Expr × Expr) := do
  let some (_, a, b) := (← instantiateMVars (← inferType proof)).eq?
    | throwError "a congruence derives an equation"
  return (proof, ← mkEq a.headBeta b.headBeta)

/-- The proof `stx` elaborates to, an error thrown rather than logged. -/
def elabProof (stx : Term) : TermElabM Expr := withoutErrToSorry do
  let proof ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars proof

/-- The fact `fn`, applied to both sides of the equation `h` of type `type`, derives. -/
def congruence (h type : Expr) (fn : Term → TermElabM Term) : TermElabM (Expr × Expr) := do
  let x := mkIdent `x
  let f ← `(fun ($x : $(← exprToSyntax type)) => $(← fn x))
  derived (← elabProof (← `(congrArg $f $(← exprToSyntax h))))

/-- The variables a leading "for every" binds, `∀ k j, …` or `∀ (k : Fin n), …`, through
nested ones and the wrappers a claim's term is parsed in. -/
partial def forallBinders (t : Syntax) : Array Name :=
  if t.getKind == ``Lean.Parser.Term.forall then
    -- `∀`, its binders, an optional type, the comma, the body.
    let names := t[1].getArgs.flatMap fun b =>
      if b.isIdent then #[b.getId]
      else if b.getKind == ``Lean.Parser.Term.binderIdent then
        if b[0].isIdent then #[b[0].getId] else #[]
      else b[1].getArgs.filterMap fun n =>
        if n.isIdent then some n.getId
        else if n.getKind == ``Lean.Parser.Term.binderIdent && n[0].isIdent then some n[0].getId
        else none
    names ++ forallBinders t[4]
  else if t.getNumArgs == 1 then forallBinders t[0]
  else #[]

/-- The variables a claim's leading "for every" binds: `k` of `∀ k, T (v k) = w k`. -/
def claimBinders (chain : Syntax) : Array Name :=
  if chain.getNumArgs == 0 then #[] else forallBinders chain[0][0]

/-- Run `k` with a local variable for each name, of a type left for elaboration to find. -/
def withVariables {α : Type} (names : List Name) (k : Array Expr → TermElabM α)
    (vars : Array Expr := #[]) : TermElabM α :=
  match names with
  | [] => k vars
  | name :: rest => do
    withLocalDeclD name (← mkFreshTypeMVar) fun x => withVariables rest k (vars.push x)

/-- The fact `fact`, of the form `∀ …, P`, at `x := t`: Axler's "taking x = t" and
"replacing x with t". The value is elaborated where the sentence is, not under the fact's
binders, so that "replacing T with T*" means the T of the argument; the claim's own variables
`bound` that it mentions are in scope too, and the fact derived is about every value of them. -/
def instantiated (ref : Syntax) (fact : Expr) (x : Name) (t : Syntax)
    (bound : Array Name := #[]) : TermElabM Derivation := do
  let type ← instantiateMVars (← inferType fact)
  -- Which variable, and its type, which must not depend on the fact's other variables.
  let (i, variableType) ← forallTelescopeReducing type fun binders _ => do
    let some i ← binders.findIdxM? fun b => return (← b.fvarId!.getUserName).eraseMacroScopes == x
      | throwErrorAt ref m!"the fact{indentExpr type}\nis about no `{x}`"
    let variableType ← inferType binders[i]!
    if ← binders.anyM fun b => return variableType.containsFVar b.fvarId! then
      throwErrorAt ref m!"the type of `{x}` depends on the fact's other variables"
    return (i, variableType)
  -- The claim's own variables that `t` mentions, as `k` in "taking c = Pi.single k 1 in the
  -- equation above shows that ∀ k, T (v k) = w k": in scope in `t`, as they are in the
  -- witness of `taking a = t`, and the derived fact is about every value of them.
  let lctx ← getLCtx
  let mentioned := bound.filter fun n =>
    (t.find? fun s => s.isIdent && s.getId == n).isSome && (lctx.findFromUserName? n).isNone
  withVariables mentioned.toList fun vars => do
  let value ← withoutErrToSorry do
    let value ← elabTermEnsuringType t variableType
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars value
  for var in vars do
    if (← instantiateMVars (← inferType var)).hasExprMVar then
      throwErrorAt ref m!"the type of `{var}` is not determined by `{t}`"
  forallTelescopeReducing type fun binders _ => do
    let others := binders.eraseIdx! i
    let proof := ((← mkLambdaFVars others (mkAppN fact binders)).replaceFVar binders[i]! value)
    let proof ← instantiateMVars (← mkLambdaFVars vars proof)
    let derivedType ← instantiateMVars ((← mkForallFVars others (← inferType (mkAppN fact binders))).replaceFVar binders[i]! value)
    let derivedType ← instantiateMVars (← mkForallFVars vars derivedType)
    return { proof, fact := derivedType.headBeta, sources := #[fact] }

/-- The latest fact about a variable named `x`, as "taking x = t" means. -/
def latestFactAbout (ref : Syntax) (x : Name) : TermElabM Expr := do
  let mut found := none
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    unless ← isProp type do continue
    let about ← forallTelescopeReducing type fun binders _ =>
      binders.anyM fun b => return (← b.fvarId!.getUserName).eraseMacroScopes == x
    if about then found := some decl.toExpr
  let some fact := found | throwErrorAt ref m!"no fact of the argument is about a `{x}`"
  return fact

/-- "Taking square roots of both sides of the inequality above": the function or the
monotonicity lemma the book declares for the phrase, applied to the fact. "Taking square
roots now" (or without `now`) names no fact and takes the latest equation or inequality. -/
def takingBothSides (alternative : Syntax) (call : OperationCall)
    (declarations : Array OperationDecl) : TermElabM Derivation := do
  -- `Taking w₁ w₂ (now)?`, or `Taking words both sides of ref`.
  let bare := call.references.isEmpty
  let words := alternative
  let phrase := call.phrase
  let fact ← if bare then
      match ← latestRelation false (either := true) with
      | some decl => pure decl.toExpr
      | none => throwErrorAt alternative "the text operates on the latest equation or \
          inequality, but there is none"
    else
    let ref := alternative[5]
    if ref[0].getKind == ``latestFact then
      let inequality := firstAtom ref[0][2] == "inequality"
      match ← latestRelation inequality with
      | some decl => pure decl.toExpr
      | none => throwErrorAt ref "the text operates on the latest such fact, but there is none"
    else if let some number := ref[0].isLit? scientificLitKind then
      match (← getLCtx).findFromUserName? (.mkSimple number) with
      | some decl => pure decl.toExpr
      | none => throwErrorAt ref m!"no display of the proof is numbered {number}"
    else instantiateMVars (← elabTerm ((← Hygiene.visibleReason? ref[0]).getD ref[0]) none)
  let factType ← instantiateMVars (← inferType fact)
  if factType.consumeMData.isAppOfArity ``Eq 3 then
    -- An equation: the function a lemma applies, to both sides; the first lemma whose
    -- function applies to the equation's sides.
    for entry in declarations do
      let lemma := entry.name
      let lemmaType ← inferType (← mkConstWithFreshMVarLevels lemma)
      -- The function, if the lemma's first variable is the side it applies to.
      let f? ← forallTelescopeReducing lemmaType fun xs conclusion => do
        let some x := xs[0]? | throwErrorAt words "the lemma has no variable"
        let f ← mkLambdaFVars #[x] conclusion.appFn!.appArg!
        return if xs.any (f.containsFVar ·.fvarId!) then none else some f
      let saved ← saveState
      if let some f := f? then
        try
          let proof ← mkAppM ``congrArg #[f, fact]
          let (proof, derivedFact) ← derived proof
          return { proof, fact := derivedFact, sources := #[fact], operationName := entry.name }
        catch _ => saved.restore
      -- A lemma whose first variable is not the side, as one about a field the book fixes:
      -- the monotonicity both ways, `f x ≤ f y` and `f y ≤ f x`, by the order lemmas of the
      -- book's library (Mathlib's; ArtaReader itself has no order).
      try
        let up ← mkAppM lemma #[← mkAppM `le_of_eq #[fact]]
        let down ← mkAppM lemma #[← mkAppM `ge_of_eq #[fact]]
        let proof ← mkAppM `le_antisymm #[up, down]
        let derivedFact ← instantiateMVars (← inferType proof)
        return { proof, fact := derivedFact.headBeta, sources := #[fact], operationName := entry.name }
      catch _ => saved.restore
  for entry in declarations do
    let lemma := entry.name
    let saved ← saveState
    try
      let proof ← mkAppM lemma #[fact]
      let derivedFact ← instantiateMVars (← inferType proof)
      return { proof, fact := derivedFact.headBeta, sources := #[fact], operationName := entry.name }
    catch _ => saved.restore
  throwErrorAt words m!"no result the book assumes takes {phrase} of both sides of{indentExpr factType}"

/-- Expand a reducible congruence once; monotonicity theorems retain their declared head. -/
def operationProof (entry : OperationDecl) (arguments : Array Term) (operandCount : Nat) :
    TermElabM (Expr × Array Expr) := do
  let proof ← elabProof (Syntax.mkApp (mkCIdent entry.name) arguments)
  let mut type ← inferType proof.getAppFn
  let mut explicit : Array Expr := #[]
  for argument in proof.getAppArgs do
    let .forallE _ _ body info ← whnfD type | throwError "an operation argument has no binder"
    if info == .default then explicit := explicit.push argument
    type := body.instantiate1 argument
  unless explicit.size == arguments.size do
    throwError "the operation declaration must take its operands, then its source facts explicitly"
  let operands := explicit.extract 0 operandCount
  if (← getConstInfo entry.name).isDefinition then
    let some expanded ← unfoldDefinition? proof
      | throwError "cannot expand operation declaration {entry.name}"
    return (expanded.headBeta, operands)
  return (proof, operands)

/-- Resolve the sources once, preserving their textual order even for `F from F`. -/
def operationEquations (op : Syntax) (call : OperationCall) :
    TermElabM (Array Expr × Expr) := do
  let refs ← if call.latestTwo then
      let equations ← latestEquations 2
      unless equations.size == 2 do
        throwErrorAt op "the text operates on the two latest equations, but there are not two"
      equations.mapM fun equation => return (← referredEquation.equationOf op equation.toExpr).1
    else call.references.mapM fun ref => return (← referredEquation ref).1
  let some h := refs[0]? | throwErrorAt op "the operation has no source equation"
  let some equation ← equationType? (← inferType h)
    | throwErrorAt op "the operation source is not an equation"
  let some (type, _, _) := equation.eq? | unreachable!
  return (refs, type)

/-- Apply the first declaration whose typed operands fit. Failed alternatives restore all
elaboration state; multiplication and scalar multiplication are ordinary ordered overloads. -/
def deriveDeclared (op : Syntax) (call : OperationCall) : TermElabM Derivation := do
  let declarations := operationCandidates (← getEnv) call
  if declarations.isEmpty then
    throwErrorAt op m!"no operation is declared for {call.phrase} with these slots; declare one \
      with @[operation \"{call.phrase}\"]"
  if call.slots == .taking then return ← takingBothSides op call declarations
  let (sources, type) ← operationEquations op call
  let equations ← sources.mapM exprToSyntax
  let mut failures : Array MessageData := #[]
  for entry in declarations do
    let saved ← saveState
    try
      let operands ← match call.operand? with
        | none => pure #[]
        | some operand =>
          if entry.functionOperand then
            -- The `x` here is no name of the text's, so an `x` in the operand is the text's own.
            pure #[← `(fun (x : $(← exprToSyntax type)) => $(⟨operand⟩) x)]
          else pure #[⟨operand⟩]
      let (proof, operands) ← operationProof entry (operands ++ equations) operands.size
      let (proof, fact) ← derived proof
      return { proof, fact, sources, operationName := entry.name, operands }
    catch error =>
      saved.restore
      Unanswered.rethrow error
      failures := failures.push m!"{entry.name}: {error.toMessageData}"
  throwErrorAt op m!"no declaration of @[operation \"{call.phrase}\"] applies:\n{MessageData.joinSep failures.toList "\n"}"

/-- What an `operation` derives, by the declarations the library has put in scope. -/
def derive (op : Syntax) (bound : Array Name := #[]) : TermElabM Derivation := do
  let op := operationForm op
  if let some call := operationCall? op then return ← deriveDeclared op call
  if op.getKind == ``operationTakeValue || op.getKind == ``operationReplace then
    -- The replacements: one for "taking x = t", any number for "replacing … with …".
    let pairs : Array (Name × Syntax) := if op.getKind == ``operationTakeValue then #[(op[1].getId, op[3])]
      else op[1].getSepArgs.map fun r => (r[0].getId, r[2])
    let ref? := if op.getKind == ``operationTakeValue then
        (if op[4].getNumArgs == 0 then none else some op[4][1])
      else some op[3]
    let x := pairs[0]!.1
    let fact ← match ref? with
      | none => latestFactAbout op x
      | some ref =>
        if ref[0].getKind == ``latestFact then latestFactAbout ref x
        else if let some number := ref[0].isLit? scientificLitKind then
          -- A display the proof has numbered, or a result the book numbers.
          match (← getLCtx).findFromUserName? (.mkSimple number) with
          | some decl => pure decl.toExpr
          | none => match ← Numbering.resolve? number with
            | some name => instantiateMVars (← elabTerm (mkCIdent name) none)
            | none => throwErrorAt ref m!"no display or result is numbered {number}"
        else instantiateMVars (← elabTerm ((← Hygiene.visibleReason? ref[0]).getD ref[0]) none)
    let first ← instantiated op fact x pairs[0]!.2 (if op.getKind == ``operationTakeValue then bound else #[])
    let first := { first with operationName := if op.getKind == ``operationTakeValue then `instantiate else `replace }
    pairs.extract 1 pairs.size |>.foldlM (init := first) fun derived (x, t) => do
      let next ← instantiated op derived.proof x t
      return { next with sources := derived.sources, operationName := derived.operationName }
  else throwErrorAt op "unknown operation; declare library operations with @[operation]"

/-- An operation is also a reason before the general sentence's claim. The standalone
form retains its priority, so existing sentences keep their census cells and rows. -/
syntax (name := operationReason) atomic(operation operationLead) : arta_reason

/-- The source facts a claim after an operation cannot cite. -/
def Derivation.hidden (derived : Derivation) : Array FVarId :=
  derived.sources.filterMap fun source =>
    let source := if source.isAppOfArity ``id 2 then source.appArg! else source
    if source.isFVar then some source.fvarId! else none

@[arta_reason_elab operationReason] def readOperationReason : ReasonElab := fun ref =>
    withMainContext do
  let derived ← derive ref[0]
  return .proof derived.fact derived.proof `this derived.hidden ref

/-- Operations use the reason registry; the ordinary claim reader still handles claims
without a derived reason. -/
@[arta_move_elab claimMove] def elabOperationClaim : MoveElab := fun move reasons => do
  let some (fact, proof, name, hidden, ref) := reasons.proof?
    | return ← elabClaimMove move reasons
  unless reasons.words.isEmpty && reasons.cited.isEmpty && reasons.known?.isNone do
    throwErrorAt ref "a claim after an operation takes no other reason"
  sinceWith reasons.sentence fact proof move[0]
    m!"the operation gives{indentExpr fact}\nbut the justification of the claim does not use it"
    (hidden := hidden) (reasonName := name)

@[tactic operationSentence] def elabOperation : Tactic := fun stx => withMainContext do
  let derived ← derive stx[0] (claimBinders stx[2])
  -- The claim uses the derived fact, without the source equations the operation transforms.
  sinceWith stx derived.fact derived.proof stx[2]
    m!"the operation gives{indentExpr derived.fact}\nbut the justification of the claim does not \
      use it"
    (hidden := derived.hidden) (reasonName := `this)

end Arta
