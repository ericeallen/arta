import ArtaReader.ControlTexts
import ArtaReader.Almanac.Group
import ArtaReader.Almanac.VectorSpace

/-!
# Right texts that a program makes

The check of what a text leaves out (`Accounted`) lists what a proof can hold beside its text, and accepts nothing else.
So it may not accept a right text, if Lean's tactics put into its proof what the list lacks. This program looks for such
texts. The rule that it tries: **what the reader makes of a text, both checks accept.** It writes texts of three kinds.

1. For each inductive type and relation of the Almanac, of Mathlib and of Lean's own library, a theorem by `We consider
   the cases of x`, `We use induction on x`, `We consider how h was derived` or `We use induction on h`. The indices are
   variables, or one of them is what a constructor makes (`0`, `n + 1`, `a :: l`, `(a, b)`) of new variables, or of
   what it makes, or is a variable that stands there twice. Where a type takes a statement for a type, the texts speak of
   its proofs too. A parameter or an index that is a statement or a proof of it is a variable, or `True` or its proof. No
   formula of a text names a proof, so such a theorem is also stated in Lean.
2. Each way to open an analysis (`analyses`), alone, in the cases of another, in its last case alone, also where the
   variables of the other are standing ones, and some in the cases of two others.
3. Substitutions (`substitutions`): of one, two or three things, by each kind of reason, at the top and in a case.

Many of them come again with a fact that the text does not need. What a text claims is `Fine v` of the values that its
cases make, and that has a proof at once. A text that the reader itself refuses is counted, with what the reader says,
and is not tried. An error in a check of a text that the reader has taken, or in this program, answers nothing: the run
fails by it.

`python3 -m scripts.right_texts` runs it.
-/

namespace Arta.RightTexts

open Lean Elab Command Meta Tactic WitnessControls

/-- Holds of every value, so that a text can claim it of whatever a case makes of one. By no definition does it say the
same of two values. -/
inductive Fine {α : Sort u} (a : α) : Prop
  | of_any : Fine a

theorem fine₁ {α : Sort u} (a : α) : Fine a := .of_any
theorem fine₂ {α : Sort u} {β : Sort v} (a : α) (b : β) : Fine a ∧ Fine b := ⟨.of_any, .of_any⟩
theorem fine₃ {α : Sort u} {β : Sort v} {γ : Sort w} (a : α) (b : β) (c : γ) : Fine a ∧ Fine b ∧ Fine c :=
  ⟨.of_any, .of_any, .of_any⟩
theorem fine₄ {α : Sort u} {β : Sort v} {γ : Sort w} {δ : Sort x} (a : α) (b : β) (c : γ) (d : δ) :
    Fine a ∧ Fine b ∧ Fine c ∧ Fine d := ⟨.of_any, .of_any, .of_any, .of_any⟩

/-- The same, by a fact that the claim does not need. -/
theorem fine_since₁ {p : Prop} (_ : p) {α : Sort u} (a : α) : Fine a := fine₁ a
theorem fine_since₂ {p : Prop} (_ : p) {α : Sort u} {β : Sort v} (a : α) (b : β) : Fine a ∧ Fine b :=
  fine₂ a b
theorem fine_since₃ {p : Prop} (_ : p) {α : Sort u} {β : Sort v} {γ : Sort w} (a : α) (b : β) (c : γ) :
    Fine a ∧ Fine b ∧ Fine c := fine₃ a b c
theorem fine_since₄ {p : Prop} (_ : p) {α : Sort u} {β : Sort v} {γ : Sort w} {δ : Sort x} (a : α) (b : β) (c : γ)
    (d : δ) : Fine a ∧ Fine b ∧ Fine c ∧ Fine d := fine₄ a b c d

/-- The same, by a value that the claim does not need. -/
theorem fine_of {β : Sort v} (_ : β) {α : Sort u} (a : α) : Fine a := fine₁ a

/-- A digit below the line, for the names of variables. -/
def below (n : Nat) : String :=
  String.ofList ((toString n).toList.map fun c => Char.ofNat (c.toNat - '0'.toNat + 0x2080))

/-- The reason for a claim of `count` parts, by `fact?` if there is one. -/
def reasonFor (count : Nat) (fact? : Option String) : String :=
  let blanks := String.join (List.replicate count " _")
  match fact? with
  | none => s!"fine{below count}{blanks}"
  | some fact => s!"fine_since{below count} {fact}{blanks}"

/-! ## The cases that a text has to give -/

/-- Records each open case (`Case`), and gives up the goals. -/
syntax (name := recordCases) "record_the_cases" : tactic

/-- What a text has to say of a case: its pattern, the parts of its claim, each with whether a proof stands in it, which
no formula may name, and the induction hypotheses that it has. -/
structure Case where
  pattern : String
  parts : List (String × Bool)
  hypotheses : List String
  deriving ToJson, FromJson

/-- `e` on one line, as a text writes it. -/
def shown (e : Expr) : MetaM String := do
  let options (o : Options) := [`pp.proofs, `pp.deepTerms, `pp.unicode.fun].foldl (·.setBool · true)
    ([`pp.structureInstances, `pp.anonymousConstructorNotations, `pp.sanitizeNames, `pp.mvars].foldl
      (·.setBool · false) o)
  return (← withOptions options (ppExpr e)).pretty (width := 100000)

/-- Whether a proof stands in `e`: a variable, or one that a function is given there, by this program (`known?`) or by a
rule. No formula may name it. -/
partial def holdsProof (e : Expr) : MetaM Bool := do
  if ← (collectFVars {} e).fvarIds.anyM fun x => isProof (.fvar x) then return true
  given e
where
  /-- One in an instance does not count, for no text shows it. -/
  given (e : Expr) : MetaM Bool := do
    if ← isProof e then return true
    let params := (← getFunInfoNArgs e.getAppFn e.getAppNumArgs).paramInfo
    (e.getAppArgs.zip params).anyM fun (arg, param) => return !param.isInstImplicit && (← given arg)

/-- The values of which `claim` says that they are `Fine`, each with its type if it is no variable, and with whether a
proof stands in it. -/
partial def partsOf (claim : Expr) : MetaM (List (String × Bool)) := do
  let claim := (← instantiateMVars claim).consumeMData
  if let some (p, q) := claim.app2? ``And then return (← partsOf p) ++ (← partsOf q)
  let some (type, value) := claim.app2? ``Fine | throwError "the claim is another:{indentExpr claim}"
  let holds ← holdsProof value
  if value.isFVar then return [(← shown value, holds)]
  return [(s!"({← shown value} : {← shown type})", holds)]

/-- The case `goal` as its sentences meet it, if its pattern names each field. -/
def openCase (goal : MVarId) (alt : Cases.Alt) : TacticM Case := goal.withContext do
  let mut fields := #[]
  for h : i in [:alt.binders.size] do
    if alt.isField i then fields := fields.push (if alt.binders[i].isFVar then s!"c{below (i + 1)}" else "_")
  let implicit := (List.range alt.binders.size).any fun i => alt.isField i && !(alt.isExplicit[i]?.getD true)
  let rule := alt.name.eraseMacroScopes.getString!
  let pattern := " ".intercalate ((if implicit then "@" ++ rule else rule) :: fields.toList)
  let .ok written := Parser.runParserCategory (← getEnv) `term pattern | throwError "no pattern: {pattern}"
  let some names ← Cases.patternNames? written alt | throwError "the pattern {pattern} names another rule"
  let opened ← unifyCase (← nameCaseBinders goal alt names) goal alt
  opened.withContext do
    let mut hypotheses := []
    for h : i in [:names.size] do
      if alt.isHypothesis[i]?.getD false then
        if let some hypothesis := (← getLCtx).findFromUserName? names[i] then
          hypotheses := hypotheses ++ [← shown (← instantiateMVars hypothesis.type)]
    return { pattern, parts := ← partsOf (← opened.getType), hypotheses }

@[tactic recordCases] def elabRecordCases : Tactic := fun _ => do
  let table ← openCases.get
  for goal in ← getUnsolvedGoals do
    let some (_, alt) := table[goal]? | throwError "record: a goal is no case"
    let saved ← saveState
    let case ← openCase goal alt
    saved.restore
    logInfo m!"CASE {(toJson case).compress}"
  for goal in ← getUnsolvedGoals do admitGoal goal
  setGoals []

/-! ## The texts -/

/-- What a theorem has before its claim: sentences, or the binders of a heading in Lean, which can name a proof. -/
inductive Statement where
  | sentences (said : Array String)
  | lean (binders : String)

/-- A theorem to write: its `variable`s, what it has before its claim, what it claims `Fine`, and its opening. -/
structure Plan where
  /-- How it opens, and of what type, for the report. -/
  form : String
  of : String
  /-- Whether the text has to use an induction hypothesis. -/
  inducts : Bool
  /-- The classes of which the `variable`s have an instance, which the validator is to take from the Lean setup. -/
  classes : Array Name
  parameters : String
  statement : Statement
  subjects : Array String
  opening : String

def claimOf (subjects : Array String) : String := " ∧ ".intercalate (subjects.toList.map ("Fine " ++ ·))

/-- The text of the plan with the proof `sentences`. -/
def Plan.text (plan : Plan) (sentences : Array String) : String :=
  let heading := match plan.statement with
    | .sentences said =>
      ["Theorem t"] ++ said.toList.map ("  " ++ ·) ++ [s!"  Then {claimOf plan.subjects}", "Proof"]
    | .lean binders => [s!"theorem t {binders} : {claimOf plan.subjects} := by"]
  "\n".intercalate <| heading ++ [s!"  {plan.opening}"] ++ sentences.toList ++ [""]

/-- The syntax of `text`. -/
def parse (text : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `command text "<text>" with
  | .ok text => return text
  | .error error => throwError "{error}"

/-- `act`, with the positions of `text`, and with the names of the controls and of this file. -/
def inText {α : Type} (text : String) (act : CommandElabM α) : CommandElabM α :=
  let opened := [`Arta.WitnessControls, `Arta.RightTexts].map (OpenDecl.simple · [])
  withReader ({ · with fileMap := text.toFileMap, fileName := "<text>" }) <|
    withScope (fun scope => { scope with openDecls := opened ++ scope.openDecls }) act

/-- Elaborate `command`, whose variables the texts after it have, or say what is wrong with it. -/
def declare (command : String) : CommandElabM (Option String) := do
  modify ({ · with messages := {} })
  let syntax_ ← parse command
  -- Not `inText`: that ends the scope which gets the variables.
  withReader ({ · with fileMap := command.toFileMap, fileName := "<text>" }) (elabCommand syntax_)
  ((← get).messages.toList.find? (·.severity == .error)).mapM (·.data.toString)

/-- What became of a text: the reader refuses it, both checks accept it, they say something of it, or an error ended the
trial, which is an answer of none of them. -/
inductive Outcome where
  | refused (why : String)
  | accepted
  | said (validator certificate : List Objection)
  | failed (why : String)

/-- What `act` finds of a text, and the text, or the error that ends it, with `text`. Nothing of it is kept. -/
def trying (text : String) (act : CommandElabM (String × Outcome)) : CommandElabM (String × Outcome) := undone do
  modify ({ · with messages := {} })
  try act catch e => return (text, .failed (← e.toMessageData.toString))

/-- The cases that the reader opens for the plan, or what it says against the text. -/
def casesOf (plan : Plan) : CommandElabM (Except String (Array Case)) := undone do
  let text := plan.text #["  record_the_cases"]
  let syntax_ ← try parse text catch e => return .error (← e.toMessageData.toString)
  modify ({ · with messages := {} })
  inText text do withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) (elabCommand syntax_)
  let mut found := #[]
  for message in (← get).messages.toList do
    let said ← message.data.toString
    if message.severity == .error then return .error said
    if said.startsWith "CASE " then
      match Json.parse (said.drop 5).toString >>= fromJson? with
      | .ok case => found := found.push case
      | .error why => return .error why
  return .ok found

/-- What becomes of `text`, by what `check` says of the theorem that the reader makes of it. -/
def tryText (text : String) (check := objectionsTo) : CommandElabM (String × Outcome) := trying text do
  let syntax_ ← try parse text catch e => return (text, .refused (← e.toMessageData.toString))
  inText text do
    match ← proved syntax_ with
    | .error [] => throwError "the reader says nothing against the text, and makes no theorem of it"
    | .error (why :: _) => return (text, .refused why)
    | .ok info =>
      match ← check syntax_ info with
      | ([], []) => return (text, .accepted)
      | (validator, certificate) => return (text, .said validator certificate)

-- The run hides nothing that goes wrong in a check.
run_cmd do
  let text := "Theorem t\n  Let n ∈ ℕ\n  Then Fine n\nProof\n  Then Fine n, as desired\n    := fine₁ n\n"
  let (tried, outcome) ← tryText text fun _ _ => throwError "no answer"
  unless tried == text && outcome matches .failed "no answer" do
    throwError "an error in a check does not count as a failure of the run"

/-- The plan's text, and what becomes of it. -/
partial def tryPlan (plan : Plan) : CommandElabM (String × Outcome) := do
  let unfinished := plan.text #["  …"]
  for cls in plan.classes do elabCommand (← `(attribute [$(mkIdent `plumbing_class):ident] $(mkIdent cls)))
  if !plan.parameters.isEmpty then
    if let some why ← declare s!"variable {plan.parameters}" then return (unfinished, .refused why)
  let cases ← match ← casesOf plan with
    | .error why => return (unfinished, .refused why)
    | .ok cases => pure cases
  if plan.inducts && cases.all (·.hypotheses.isEmpty) then
    return (unfinished, .refused "no case has an induction hypothesis")
  -- A formula names no proof, so the text claims nothing of a value that holds one in some case.
  let kept := plan.subjects.zipIdx.filter fun (_, i) => cases.all fun case => (case.parts[i]?).all (!·.2)
  if kept.isEmpty && plan.subjects != #["(0 : ℕ)"] then return ← restarted { plan with subjects := #["(0 : ℕ)"] }
  if !kept.isEmpty && kept.size < plan.subjects.size then
    return ← restarted { plan with subjects := kept.map (·.1) }
  let text := plan.text <| cases.flatMap fun case =>
    let reason := reasonFor case.parts.length (case.hypotheses.head?.map fun hypothesis => s!"‹{hypothesis}›")
    #[s!"  Case {case.pattern}", s!"    Then {claimOf (case.parts.map (·.1)).toArray}, as desired",
      s!"      := {reason}"]
  tryText text
where
  /-- The classes and the `variable`s are declared already. -/
  restarted (plan : Plan) : CommandElabM (String × Outcome) := tryPlan { plan with parameters := "", classes := #[] }

/-! ## The types and relations that Lean has -/

/-- How an index of the type stands in a text. -/
inductive Index where
  | variable
  /-- A constructor's value of new variables. -/
  | made (constructor : Name)
  /-- The same, with such a value again in the constructor's first field of the same type. -/
  | twice (constructor : Name)
  /-- The variable that stands for the index of that number. -/
  | again (index : Nat)
  /-- `True`, or its proof. -/
  | known
  deriving Inhabited

def Index.name : Index → String
  | .variable => "v"
  | .made c => c.getString!
  | .twice c => s!"{c.getString!}²"
  | .again i => s!"={i + 1}"
  | .known => "True"

/-- `True` for a statement, and its proof for a proof of it. -/
def known? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnf type
  return if type.isProp then some (.const ``True []) else if type.isConstOf ``True then some (.const ``trivial [])
    else none

/-- Whether a text of mathematics could speak of the type: one of the Almanac or of Mathlib, or a basic one of Lean. -/
def isSubject (env : Environment) (name : Name) : Bool :=
  let module := ((env.getModuleIdxFor? name).bind (env.header.moduleNames[·.toNat]?)).getD env.mainModule
  let within (modules : List Name) := modules.any (·.isPrefixOf module)
  let programs : List Name := [`Mathlib.Tactic, `Mathlib.Lean, `Mathlib.Util, `Mathlib.Mathport, `Mathlib.Testing,
    `Init.Data.Iterators, `Init.Data.String, `Init.Data.Slice, `Init.Data.Format, `Init.Data.ToString,
    `Init.Data.Stream]
  within [`Mathlib, `Init.Core, `Init.Prelude, `Init.Data, `ArtaReader.Almanac, `ArtaReader.ControlTexts] &&
    !within programs && !(`Lean).isPrefixOf name && !name.isInternalDetail && !isPrivateName name &&
    !isClass env name && !(name matches .str _ "below")

/-- A value of `type` that `constructor` makes of new variables, which `named` names from `next` on, for `k`. -/
partial def withMade {α : Type} (constructor : Name) (type : Expr) (next : Nat) (k : Array Expr → Expr → MetaM α) :
    MetaM α := do
  let type ← whnf type
  let .const typeName levels := type.getAppFn | throwError "no constructor"
  let some (.inductInfo info) := (← getEnv).find? typeName | throwError "no constructor"
  let applied := mkAppN (.const constructor levels) (type.getAppArgs.extract 0 info.numParams)
  let rec go (value : Expr) (made : Array Expr) : MetaM α := do
    match ← whnf (← inferType value) with
    | .forallE _ domain _ _ =>
      withLocalDeclD (.mkSimple s!"v{below (next + made.size)}") domain fun x => go (.app value x) (made.push x)
    | result =>
      unless ← isDefEq result type do throwError "the constructor's value has other indices"
      let value := match constructor, made with
        | ``Nat.zero, #[] => mkNatLit 0
        | ``Nat.succ, #[n] => mkNatAdd n (mkNatLit 1)
        | _, _ => value
      k made value
  go applied #[]

/-- The type `value : type` of an inductive type or relation at the `indices`, with new variables for `k`. -/
partial def withIndices {α : Type} (indices : List Index) (value type : Expr) (made : Array Expr) (values : Array Expr)
    (k : Array Expr → Expr → MetaM α) (next : Nat := 1) : MetaM α := do
  let index :: rest := indices | k made value
  let .forallE _ domain body _ ← whnf type | throwError "no index"
  let on (more : Array Expr) (x : Expr) : MetaM α :=
    withIndices rest (.app value x) (body.instantiate1 x) (made ++ more) (values.push x) k (next + more.size + 1)
  match index with
  | .variable => withLocalDeclD (.mkSimple s!"v{below next}") domain fun x => on #[x] x
  | .made c => withMade c domain next on
  | .twice c => withMade c domain next fun first x => do
      let some at_ ← first.findIdxM? fun y => do return (← isDefEq (← inferType y) domain) && y.isFVar
        | throwError "no field of the type"
      let y := first[at_]!
      withMade c domain (next + first.size) fun second z => do
        let kept := first.filter (· != y)
        let uses ← kept.anyM fun v => return (← inferType v).containsFVar y.fvarId!
        if uses then throwError "a later field speaks of it"
        on (kept ++ second) (x.replaceFVar y z)
  | .again i =>
      let x := values[i]!
      unless ← isDefEq (← inferType x) domain do throwError "another type"
      on #[] x
  | .known =>
      let some x ← known? domain | throwError "no statement, and no proof of one"
      on #[] x

/-- The ways in which the texts write the indices of a type, `type` its own type after its parameters. -/
def waysOf (type : Expr) (count : Nat) : MetaM (Array (List Index)) := forallBoundedTelescope type count fun xs _ => do
  let domains ← xs.mapM inferType
  let constructors ← domains.mapM fun domain => do
    let some name := (← whnfR domain).getAppFn.constName? | return #[]
    let some (.inductInfo info) := (← getEnv).find? name | return #[]
    if isClass (← getEnv) name || info.numIndices > 0 || info.type.isProp then return #[]
    if (← isProp domain) then return #[]
    return info.ctors.toArray.extract 0 4
  let free := List.replicate count Index.variable
  let mut ways := #[free]
  for k in [:count] do
    for c in constructors[k]! do ways := ways.push (free.set k (.made c))
    for c in constructors[k]! do
      let some (.ctorInfo info) := (← getEnv).find? c | continue
      let recursive ← forallTelescope info.type fun fields result => fields.anyM fun x =>
        return (← inferType x).getAppFn == result.getAppFn
      if recursive then ways := ways.push (free.set k (.twice c))
  let most (k : Nat) : MetaM Index := do
    let mut best : Index × Nat := (.variable, 0)
    for c in constructors[k]! do
      let some (.ctorInfo info) := (← getEnv).find? c | continue
      if info.numFields ≥ best.2 then best := (.made c, info.numFields)
    return best.1
  if (constructors.filter (!·.isEmpty)).size > 1 then ways := ways.push (← (List.range count).mapM most)
  let mut pairs := 0
  for k in [:count] do
    for j in [:k] do
      if pairs < 3 then if ← isDefEq domains[j]! domains[k]! then
        ways := ways.push (free.set k (.again j)); pairs := pairs + 1
  let statements := xs.zip domains |>.filterMap fun (x, domain) => if domain.isProp then some x else none
  if domains.any statements.contains then
    ways := ways.push <| domains.toList.map fun domain =>
      if domain.isProp || statements.contains domain then .known else .variable
  return ways

/-- The universe levels at which the texts speak of a type: `Type` for a `Type u`, and for a `Sort u` both `Type` and
`Prop`, where the values are proofs. Each has the names of those at `Prop`, for the report. -/
def levelsOf (info : InductiveVal) : List (String × List Level) :=
  let alone (u : Name) := (info.type.find? fun e => match e with | .sort (.param v) => v == u | _ => false).isSome
  info.levelParams.foldr (init := [("", [])]) fun u (rest : List (String × List Level)) =>
    let at_ (said : String) (level : Level) : List (String × List Level) :=
      rest.map fun (names, levels) => (said ++ names, level :: levels)
    if alone u then at_ "" (.succ .zero) ++ at_ s!" at {u} = 0" .zero else at_ "" .zero

/-- The `variable`s of a file for the parameters `xs`. -/
def parametersOf (xs : Array Expr) : MetaM String := do
  let mut parts := #[]
  for x in xs do
    let decl ← x.fvarId!.getDecl
    let type ← shown (← instantiateMVars decl.type).cleanupAnnotations
    parts := parts.push <| match decl.binderInfo with
      | .instImplicit => s!"[{type}]"
      | _ => s!"({decl.userName} : {type})"
  return " ".intercalate parts.toList

/-- The sentence that introduces the variable `x`. -/
def introduced (x : Expr) : MetaM String := do
  let type := (← instantiateMVars (← inferType x)).cleanupAnnotations
  if (← isClass? type).isSome then throwError "a structure on a type is no value that a text introduces"
  let name ← x.fvarId!.getUserName
  if ← isProp type then return s!"Suppose {← shown type}, and call this {name}"
  let plain := !(← whnfR type).isForall && !(← whnfR type).isSort
  return s!"Let {name} {if plain then "∈" else ":"} {← shown type}"

/-- The texts of the inductive type or relation `info`, or why there is none for its parameters or its indices as one of
the ways has them. -/
partial def plansOf (info : InductiveVal) : MetaM (Array (Except String Plan)) :=
  (levelsOf info).toArray.flatMapM fun (at_, levels) => #[false, true].flatMapM fun known => do
    let name := s!"{info.name}{at_}{if known then " of True" else ""}"
    let type := info.type.instantiateLevelParams info.levelParams levels
    try
      withParameters known info.numParams type #[] fun params type => do
        -- Without a proof among them, the variables say more.
        if known && !params.contains (.const ``trivial []) then return #[]
        plansFor name (.const info.name levels) params type
    catch e => return #[.error s!"{name}: {← e.toMessageData.toString}"]
where
  /-- `count` parameters of `type`, with the names `A₁`, `A₂`, …. If `known`, those that are a statement or a proof of it
  are `True` and its proof. -/
  withParameters {α : Type} (known : Bool) (count : Nat) (type : Expr) (xs : Array Expr)
      (k : Array Expr → Expr → MetaM α) : MetaM α := do
    if xs.size == count then return ← k xs type
    let .forallE _ domain body binder ← whnf type | throwError "no parameter"
    let on (x : Expr) := withParameters known count (body.instantiate1 x) (xs.push x) k
    match ← if known then known? domain else pure none with
    | some x => on x
    | none => withLocalDecl (.mkSimple s!"A{below (xs.size + 1)}") binder domain on
  /-- Those of `family`, which the report calls `name`, with the parameters `params`. The rest of its type is `type`. -/
  plansFor (name : String) (family : Expr) (params : Array Expr) (type : Expr) :
      MetaM (Array (Except String Plan)) := do
    -- The Lean setup declares the instances and what they speak of. The statement introduces the other parameters.
    let letters := params.filter (·.isFVar)
    let setup ← letters.foldrM (init := #[]) fun x setup => do
      let needed ← setup.anyM fun y => return (← inferType y).containsFVar x.fvarId!
      return if needed || (← x.fvarId!.getBinderInfo).isInstImplicit then #[x] ++ setup else setup
    let classes ← setup.filterMapM fun x => do isClass? (← inferType x)
    let parameters ← parametersOf setup
    let relation ← forallBoundedTelescope type info.numIndices fun _ sort => return (← whnf sort).isProp
    let openings := if relation then
        #[("derived", "We consider how h was derived"), ("induction on a derivation", "We use induction on h")]
      else #[("cases", "We consider the cases of x")] ++
        (if info.isRec then #[("induction", "We use induction on x")] else #[]) ++
        (if info.numIndices > 0 then #[("a value derived", "We consider how x was derived")] else #[])
    (← waysOf type info.numIndices).flatMapM fun indices => do
      let indexed := " ".intercalate (indices.map Index.name)
      try
        withIndices indices (mkAppN family params) type #[] #[] fun made subject => do
          let stated := letters.filter (!setup.contains ·) ++ made
          let data ← made.filterM fun x => return !(← isProof x)
          let names ← data.mapM fun x => return toString (← x.fvarId!.getUserName)
          let stands ← shown subject
          let subjects := if relation then (if names.isEmpty then #["(0 : ℕ)"] else names.extract 0 4)
            else (names.extract 0 3).push "x"
          let extras := #[("", #[])] ++ names[0]?.elim #[] fun v =>
            #[("with a fact", #[s!"Fine {v}"]), ("with an equivalence", #[s!"Fine {v} ↔ Fine (0 : ℕ)"])]
          let lets ← stated.mapM introduced
          let last := if relation then s!"Suppose {stands}, and call this h" else s!"Let x ∈ {stands}"
          let binders := s!"{← parametersOf stated} ({if relation then "h" else "x"} : {stands})"
          let namesProof ← holdsProof subject
          return openings.flatMap fun (form, opening) => extras.flatMap fun (extra, facts) =>
            let sentences := .sentences (lets ++ #[last] ++ facts.map (s!"Suppose {·}, and call this k₀"))
            let heading := .lean (" ".intercalate (binders :: facts.toList.map (s!"(k₀ : {·})")))
            let statements := #[("", sentences)] ++ if namesProof then #[("stated in Lean", heading)] else #[]
            statements.map fun (how, statement) => .ok
              { form := " ".intercalate ([form, extra, how].filter (!·.isEmpty)), of := s!"{name} {indexed}"
                inducts := form.startsWith "induction", classes, parameters, statement, subjects, opening }
      catch e => return #[.error s!"{name} {indexed}: {← e.toMessageData.toString}"]

/-! ## Openings, one in another, and substitutions -/

/-- A case of an opening: its heading, if it has one, what the claim speaks of there, and a reason that uses a fact of
the case, if it has one. -/
structure Branch where
  heading : String := ""
  values : List String
  uses : String := ""

/-- Sentences that open an analysis or a substitution: what the statement introduces for them, what the claim speaks of,
and their cases. The names end in `#`, which a text gives a number. `@claim` stands for the claim, and `@reason` for a
proof of it. -/
structure Opening where
  name : String
  statement : List String
  speaks : List String
  sentences : List String
  branches : List Branch

def Opening.numbered (o : Opening) (n : String) : Opening :=
  let at_ (s : String) := s.replace "#" n
  { o with
    statement := o.statement.map at_, speaks := o.speaks.map at_, sentences := o.sentences.map at_
    branches := o.branches.map fun b => ⟨at_ b.heading, b.values.map at_, at_ b.uses⟩ }

def claiming (values : List String) : String := claimOf values.toArray

/-- A text, with what it is of, for the report, and with what stands before it. -/
structure Composed where
  form : String
  of : String
  before : List String := []
  text : String

/-- The text whose proof opens each of `openings` in the cases of those before it, or if `inLast` in the last case alone
of the first, and proves the claim there. If `standing`, the variables of the first are standing ones. -/
def textOf (form : String) (openings : List Opening) (inLast standing := false) : Composed :=
  let of := ", then ".intercalate (openings.map (·.name))
  let openings := openings.zipIdx.map fun (o, i) => o.numbered (below (i + 1))
  let (lets, ofFirst) := ((openings.head?.map (·.statement)).getD []).partition (standing && ·.startsWith "Let ")
  let statement := ofFirst ++ (openings.drop 1).flatMap (·.statement) ++
    [s!"Then {claiming (openings.flatMap (·.speaks))}"]
  { form, of, before := lets.map fun sentence => s!"Throughout, let {sentence.drop 4}"
    text := "\n".intercalate <|
      ["Theorem t"] ++ statement.map ("  " ++ ·) ++ ["Proof"] ++ inside inLast "  " [] [] openings ++ [""] }
where
  /-- The last sentence of a case, where the claim speaks of `reached` in place of the openings' values. It uses the
  `facts` that the text has claimed. -/
  close (indent : String) (reached facts : List String) : List String :=
    let fact? := match facts.reverse.map (s!"‹{·}›") with
      | [] => none
      | fact :: rest => some (rest.foldl (fun all fact => s!"(And.intro {all} {fact})") fact)
    [s!"{indent}Then {claiming reached}, as desired", s!"{indent}  := {reasonFor reached.length fact?}"]
  /-- The sentences inside the cases of the openings before. -/
  inside (inLast : Bool) (indent : String) (reached facts : List String) : List Opening → List String
    | [] => close indent reached facts
    | o :: rest =>
      let others := rest.flatMap (·.speaks)
      let goal := reached ++ o.speaks ++ others
      let sentences := o.sentences.map fun sentence =>
        indent ++ (sentence.replace "@reason" (reasonFor goal.length none)).replace "@claim" (claiming goal)
      sentences ++ o.branches.zipIdx.flatMap fun (b, i) =>
        let within := if b.heading.isEmpty then indent else indent ++ "  "
        let claimed := if b.uses.isEmpty then [] else [s!"Fine {10 * (facts.length + 1)}"]
        let goesOn := !inLast || i + 1 == o.branches.length
        (if b.heading.isEmpty then [] else (b.heading.splitOn "\n").map (indent ++ ·)) ++
          claimed.flatMap (fun claim => [s!"{within}Then {claim}", s!"{within}  := {b.uses}"]) ++
          if goesOn then inside false within (reached ++ b.values) (facts ++ claimed) rest
          else close within (reached ++ b.values ++ others) (facts ++ claimed)

/-- The ways to open an analysis. -/
def analyses : List Opening := [
  ⟨"the cases of a number", ["Let n# ∈ ℕ"], ["n#"], ["We consider the cases of n#"],
    [⟨"Case 0", ["0"], ""⟩, ⟨"Case k# + 1", ["(k# + 1)"], ""⟩]⟩,
  ⟨"the cases of a list", ["Let l# ∈ List ℕ"], ["l#"], ["We consider the cases of l#"],
    [⟨"Case []", ["([] : List ℕ)"], ""⟩, ⟨"Case a# :: t#", ["(a# :: t#)"], ""⟩]⟩,
  ⟨"the cases of a pair", ["Let p# ∈ ℕ × ℕ"], ["p#"], ["We consider the cases of p#"],
    [⟨"Case (a#, b#)", ["(a#, b#)"], ""⟩]⟩,
  ⟨"the cases of a proposition", ["Let n# ∈ ℕ"], ["n#"], ["We consider the cases n# = 0 and n# ≠ 0"],
    [⟨"Case n# = 0, and call this d#", ["n#"], "fine_since₁ d# _"⟩,
     ⟨"Case n# ≠ 0, and call this d#", ["n#"], "fine_since₁ d# _"⟩]⟩,
  ⟨"the cases of a proposition that an if asks for", ["Let n# ∈ ℕ"], ["(if n# = 0 then (1 : ℕ) else n#)"],
    ["We consider the cases n# = 0 and n# ≠ 0"],
    [⟨"Case n# = 0, and call this d#", ["(1 : ℕ)"], "fine_since₁ d# _"⟩,
     ⟨"Case n# ≠ 0, and call this d#", ["n#"], "fine_since₁ d# _"⟩]⟩,
  ⟨"the cases of an equivalence that an if asks for", ["Let m#, n# ∈ ℕ"], ["(if m# = 0 ↔ n# = 0 then m# else n#)"],
    ["We consider the cases m# = 0 ↔ n# = 0 and ¬ (m# = 0 ↔ n# = 0)"],
    [⟨"Case m# = 0 ↔ n# = 0, and call this d#", ["m#"], "fine_since₁ d# _"⟩,
     ⟨"Case ¬ (m# = 0 ↔ n# = 0), and call this d#", ["n#"], "fine_since₁ d# _"⟩]⟩,
  ⟨"the cases of a disjunction", ["Let n# ∈ ℕ", "Suppose n# ≤ 3 ∨ 3 < n#"], ["n#"],
    ["We consider the cases n# ≤ 3 and 3 < n#", "  := ‹n# ≤ 3 ∨ 3 < n#›"],
    [⟨"Case n# ≤ 3", ["n#"], "fine_since₁ ‹n# ≤ 3› _"⟩, ⟨"Case 3 < n#", ["n#"], "fine_since₁ ‹3 < n#› _"⟩]⟩,
  ⟨"the cases of a known disjunction", ["Let n# ∈ ℕ", "Suppose n# = 0 ∨ n# = 1 ∨ 2 ≤ n#, and call this c#"], ["n#"],
    ["We consider the cases of c#"],
    [⟨"Case n# = 0", ["n#"], "fine_since₁ ‹n# = 0› _"⟩, ⟨"Case n# = 1", ["n#"], "fine_since₁ ‹n# = 1› _"⟩,
     ⟨"Case 2 ≤ n#", ["n#"], "fine_since₁ ‹2 ≤ n#› _"⟩]⟩,
  ⟨"the cases of a derivation", ["Let n# ∈ ℕ", "Suppose Ev n#, and call this d#"], ["n#"],
    ["We consider how d# was derived"],
    [⟨"Case zero", ["0"], ""⟩, ⟨"Case step k# e#", ["(k# + 2)"], "fine_since₁ e# _"⟩]⟩,
  ⟨"the cases of a derivation at n + 2", ["Let n# ∈ ℕ", "Suppose Ev (n# + 2), and call this d#"], ["n#"],
    ["We consider how d# was derived"], [⟨"Case step k# e#", ["n#"], "fine_since₁ e# _"⟩]⟩,
  ⟨"the cases of a derivation with a reflexive rule",
    ["Let m#, n# ∈ ℕ", "Suppose Relation.ReflTransGen (fun a b : ℕ => a < b) m# n#, and call this d#"], ["n#"],
    ["We consider how d# was derived"], [⟨"Case refl", ["m#"], ""⟩, ⟨"Case tail u# v#", ["n#"], ""⟩]⟩,
  ⟨"the cases of how a value was computed", ["Let m#, n# ∈ ℕ"], ["(pick m# n#)"],
    ["We consider how pick m# n# was computed"], [⟨"Case 0, n#", ["n#"], ""⟩, ⟨"Case i# + 1, n#", ["(i# + n#)"], ""⟩]⟩,
  ⟨"the cases of how a value was computed with an if", ["Let n# ∈ ℕ"], ["(capped n#)"],
    ["We consider how capped n# was computed"],
    [⟨"Case 0", ["0"], ""⟩, ⟨"Case i# + 1, where i# ≤ 7", ["i#"], "fine_since₁ ‹i# ≤ 7› _"⟩,
     ⟨"Case i# + 1, where ¬ i# ≤ 7", ["0"], "fine_since₁ ‹¬ i# ≤ 7› _"⟩]⟩,
  ⟨"the cases of an expression", ["Let m#, n# ∈ ℕ"], ["(m# + n#)"], ["We consider the cases of m# + n#"],
    [⟨"Case 0", ["(m# + n#)"], "fine_since₁ ‹m# + n# = 0› _"⟩,
     ⟨"Case k# + 1", ["(m# + n#)"], "fine_since₁ ‹m# + n# = k# + 1› _"⟩]⟩,
  ⟨"the cases of a proposition after an unfolding", ["Let n# ∈ ℕ"], ["(cut n#)"],
    ["Unfolding cut, we consider the cases n# = 0 and n# ≠ 0"],
    [⟨"Case n# = 0, and call this d#", ["1"], "fine_since₁ d# _"⟩,
     ⟨"Case n# ≠ 0, and call this d#", ["n#"], "fine_since₁ d# _"⟩]⟩,
  ⟨"each case at once", ["Let n# ∈ ℕ"], ["n#"], ["We consider the cases of n#"],
    [⟨"In the cases zero and succ i#,", ["n#"], ""⟩]⟩,
  ⟨"one case in a sentence", ["Let n# ∈ ℕ"], ["n#"], ["If n# = 0, then @claim", "  := @reason"],
    [⟨"Now suppose n# ≠ 0\n  := by inspection", ["n#"], "fine_since₁ ‹n# ≠ 0› _"⟩]⟩,
  ⟨"an induction on a number", ["Let n# ∈ ℕ"], ["n#"], ["We use induction on n#"],
    [⟨"Case 0", ["0"], ""⟩, ⟨"Case k# + 1", ["(k# + 1)"], "fine_since₁ ihk# _"⟩]⟩,
  ⟨"an induction on a list", ["Let l# ∈ List ℕ"], ["l#"], ["We use induction on l#"],
    [⟨"Case []", ["([] : List ℕ)"], ""⟩, ⟨"Case a# :: t#", ["(a# :: t#)"], "fine_since₁ iht# _"⟩]⟩,
  ⟨"an induction on a derivation", ["Let n# ∈ ℕ", "Suppose Ev n#, and call this d#"], ["n#"],
    ["We use induction on d#"],
    [⟨"Case zero", ["0"], ""⟩, ⟨"Case step k# e#", ["(k# + 2)"], "fine_since₁ ihe# _"⟩]⟩,
  ⟨"a strong induction", ["Let n# ∈ ℕ"], ["n#"], ["We use strong induction on n#"],
    [⟨"", ["n#"], "fine_since₁ ih _"⟩]⟩,
  ⟨"a strong induction on an expression", ["Let m#, n# ∈ ℕ"], ["(m# + n#)"],
    ["We use strong induction on k# = m# + n#"],
    [⟨"", ["(m# + n#)"], "fine_since₁ ih _"⟩]⟩,
  ⟨"an induction by a principle", ["Let m#, n# ∈ ℕ", "Suppose m# ≤ n#, and call this d#"], ["n#"],
    ["We use induction on n# and d# using Nat.le_induction"],
    [⟨"Case base", ["m#"], ""⟩, ⟨"Case succ i# e#", ["(i# + 1)"], "fine_since₁ ih _"⟩]⟩,
  ⟨"an induction up to a value", ["Let n# ∈ ℕ", "Suppose 1 ≤ n#"], ["n#"],
    ["We use induction on i#, proving Fine i# for i# = 1, …, n#",
     "Case 1", "  Then Fine 1, as desired", "    := fine₁ _",
     "Case i# + 1", "  Then Fine (i# + 1), as desired", "    := fine_since₁ ‹Fine i#› _"],
    [⟨"", ["n#"], "fine_since₁ ‹1 ≤ n# → Fine n#› _"⟩]⟩,
  ⟨"a claim by cases", ["Let n# ∈ ℕ"], ["n#"],
    ["We claim that Fine n#", "  We consider the cases of n#",
     "  Case 0", "    Then Fine 0, as desired", "      := fine₁ _",
     "  Case k# + 1", "    Then Fine (k# + 1), as desired", "      := fine₁ _"],
    [⟨"", ["n#"], "fine_since₁ ‹Fine n#› _"⟩]⟩,
  ⟨"a claim by a simultaneous induction", ["Let n# ∈ ℕ", "Suppose EvenBy n#, and call this d#"], ["n#"],
    ["We claim that Fine n#", "  We prove the following simultaneously, by induction on d#:",
     "    (a) ∀ n (h : EvenBy n), Fine n", "    (b) ∀ n (h : OddBy n), Fine n",
     "  Case EvenBy.zero", "    Then Fine 0, as desired", "      := fine₁ _",
     "  Case EvenBy.step m# h#", "    Then Fine (m# + 1), as desired", "      := fine_since₁ ‹Fine m#› _",
     "  Case OddBy.step m# h#", "    Then Fine (m# + 1), as desired", "      := fine_since₁ ‹Fine m#› _"],
    [⟨"", ["n#"], "fine_since₁ ‹Fine n#› _"⟩]⟩,
  ⟨"a loss of generality", ["Let n# ∈ ℕ"], ["n#"], ["Without loss of generality, suppose 0 < n#", "  := @reason"],
    [⟨"", ["n#"], "fine_since₁ ‹0 < n#› _"⟩]⟩,
  ⟨"a substitution", ["Let n# ∈ ℕ", "Suppose n# = 7"], ["n#"], ["Substituting 7 for n#"], [⟨"", ["7"], ""⟩]⟩,
  ⟨"two substitutions by one reason", ["Let m#, n# ∈ ℕ", "Suppose m# = 7 ∧ n# = 0"], ["m#"],
    ["Substituting 7 for m# and 0 for n#", "  := ‹m# = 7 ∧ n# = 0›"], [⟨"", ["7"], ""⟩]⟩,
  ⟨"a choice", ["Let n# ∈ ℕ", "Suppose there exists j ∈ ℕ such that n# = j + 1"], ["n#"],
    ["Choose j# ∈ ℕ such that n# = j# + 1", "  := ‹there exists j ∈ ℕ such that n# = j + 1›"],
    [⟨"", ["n#"], "fine_since₁ ‹n# = j# + 1› _"⟩]⟩,
  ⟨"a definition", ["Let n# ∈ ℕ"], ["n#"], ["Define e# = n# + 1"], [⟨"", ["n#"], "fine_of e# _"⟩]⟩,
  ⟨"a group in scope", ["Let G# be a group", "Let x# ∈ G#"], ["x#"], [], [⟨"", ["x#"], ""⟩]⟩,
  ⟨"the cases of a proposition in a group", ["Let G# be a group", "Let x# ∈ G#"], ["x#"],
    ["We consider the cases x# = 1 and x# ≠ 1"],
    [⟨"Case x# = 1, and call this d#", ["x#"], "fine_since₁ d# _"⟩,
     ⟨"Case x# ≠ 1, and call this d#", ["x#"], "fine_since₁ d# _"⟩]⟩,
  ⟨"a loss of generality in a group", ["Let G# be a group", "Let x# ∈ G#"], ["x#"],
    ["Without loss of generality, suppose x# ≠ 1", "  := @reason"], [⟨"", ["x#"], "fine_since₁ ‹x# ≠ 1› _"⟩]⟩,
  ⟨"a substitution in a group", ["Let G# be a group", "Let x#, y# ∈ G#", "Suppose x# = y# ⋅ y#"], ["x#"],
    ["Substituting y# ⋅ y# for x#"], [⟨"", ["(y# ⋅ y#)"], ""⟩]⟩,
  ⟨"the cases of a proposition in a vector space",
    ["Let F# be a field", "Let V# be a vector space over F#", "Let x# ∈ V#"], ["x#"],
    ["We consider the cases x# = 0 and x# ≠ 0"],
    [⟨"Case x# = 0, and call this d#", ["x#"], "fine_since₁ d# _"⟩,
     ⟨"Case x# ≠ 0, and call this d#", ["x#"], "fine_since₁ d# _"⟩]⟩,
  ⟨"a substitution in a vector space",
    ["Let F# be a field", "Let V# be a vector space over F#", "Let x#, y# ∈ V#", "Suppose x# = y# + y#"], ["x#"],
    ["Substituting y# + y# for x#"], [⟨"", ["(y# + y#)"], ""⟩]⟩]

def analysesOf (names : List String) : List Opening := analyses.filter (names.contains ·.name)

/-- Those of the `analyses` that stand three deep. -/
def deep : List Opening := analysesOf ["the cases of a number", "the cases of a pair",
  "the cases of a derivation at n + 2", "the cases of how a value was computed", "an induction on a list",
  "a loss of generality", "a substitution"]

/-- What a substitution replaces, by what, and the values that its text speaks of, before it and after it. -/
structure Equation where
  introduced : String
  replaced : String
  by_ : String
  speaks : List (String × String)

def equations : List Equation := [
  ⟨"Let x# ∈ ℕ", "x#", "0", [("x#", "0")]⟩,
  ⟨"Let x#, y# ∈ ℕ", "x#", "y#", [("x#", "y#"), ("y#", "y#")]⟩,
  ⟨"Let x#, y# ∈ ℕ", "x#", "(y# + 1)", [("x#", "(y# + 1)"), ("y#", "y#")]⟩,
  ⟨"Let x#, y# ∈ List ℕ and a# ∈ ℕ", "x#", "(a# :: y#)", [("x#", "(a# :: y#)"), ("y#", "y#")]⟩,
  ⟨"Let x# ∈ ℕ × ℕ and a#, b# ∈ ℕ", "x#", "(a#, b#)", [("x#", "(a#, b#)"), ("a#", "a#")]⟩,
  ⟨"Let a#, b# ∈ ℕ", "(a# + b#)", "b#", [("(a# + b#)", "b#"), ("b#", "b#")]⟩,
  ⟨"Let f# : ℕ → ℕ", "(f# 1)", "(f# 2)", [("(f# 1)", "(f# 2)")]⟩,
  ⟨"Let f#, g# : ℕ → ℕ", "f#", "g#", [("(f# 3)", "(g# 3)"), ("g#", "g#")]⟩,
  ⟨"Let p#, q# : Prop", "p#", "q#", [("p#", "q#"), ("q#", "q#")]⟩]

/-- The same of other names, for a second and a third substitution by one reason. -/
def Equation.marked (e : Equation) (marks : String) : Equation :=
  let at_ (s : String) := s.replace "#" ("#" ++ marks)
  ⟨at_ e.introduced, at_ e.replaced, at_ e.by_, e.speaks.map fun (a, b) => (at_ a, at_ b)⟩

/-- Says what `p` says, but not as a text states it. -/
structure Given (p : Prop) : Prop where
  proof : p

theorem given_by {p : Prop} (h : Given p) : p := h.proof

/-- How a text gives the reason for its substitutions: what the statement supposes of the equations `e`, and the reason,
from that fact. -/
structure Reason where
  name : String
  supposes : String → String
  gives? : Option (String → String)

def reasons : List Reason := [
  ⟨"no reason", id, none⟩,
  ⟨"a fact", id, some id⟩,
  ⟨"a part of a fact", (s!"Fine 7 ∧ ({·})"), some (s!"{·}.2")⟩,
  ⟨"the first part of a fact", (s!"({·}) ∧ Fine 7"), some (s!"{·}.1")⟩,
  ⟨"a cited result", (s!"Given ({·})"), some (s!"given_by {·}")⟩,
  ⟨"a part of a cited result", (s!"Given (Fine 7 ∧ ({·}))"), some (s!"(given_by {·}).2")⟩,
  ⟨"the first part of a cited result", (s!"Given (({·}) ∧ Fine 7)"), some (s!"(given_by {·}).1")⟩]

/-- What a text can suppose of a value beside what it proves of it. -/
def facts : List (String × (String → String)) := [
  ("a fact", (s!"Suppose Fine ({·}, (0 : ℕ))")),
  ("an equivalence", (s!"Suppose Fine {·} ↔ Fine (0 : ℕ)")),
  ("an equation of statements", (s!"Suppose Fine {·} = Fine (0 : ℕ)")),
  ("an existence", (s!"Suppose there exists w ∈ ℕ such that Fine w ↔ Fine {·}"))]

def Opening.beside (o : Opening) (fact : String × (String → String)) : Opening :=
  { o with name := s!"{o.name} with {fact.1}", statement := o.statement ++ o.speaks.map fact.2 }

/-- The substitutions `es` by one reason. The text names the fact that the reason is of, or states it, and it can have a
fact about what is replaced. -/
def substituting (es : List Equation) (reversed : Bool) (reason : Reason) (names : Bool)
    (about? : Option (String × (String → String))) : Opening :=
  let es := es.zip ["", "'", "''"] |>.map fun (e, marks) => e.marked marks
  let equation (e : Equation) := if reversed then s!"{e.by_} = {e.replaced}" else s!"{e.replaced} = {e.by_}"
  let stated := reason.supposes <| match es with
    | [e] => equation e
    | _ => " ∧ ".intercalate (es.map fun e => s!"({equation e})")
  let speaks := (es.flatMap (·.speaks)).take 3
  let pairs := es.map fun e => s!"{e.by_} for {e.replaced}"
  let sentence := match pairs with
    | [p, q] => s!"Substituting {p} and {q}"
    | [p, q, r] => s!"Substituting {p}, {q}, and {r}"
    | _ => s!"Substituting {" ".intercalate pairs}"
  let said := [", ".intercalate pairs, s!"by {reason.name}"] ++ (if reversed then ["reversed"] else []) ++
    (if names then ["by its name"] else []) ++ (about?.map (s!"with {·.1}")).toList
  { name := ", ".intercalate said
    statement := es.map (·.introduced) ++ [s!"Suppose {stated}{if names then ", and call this h#" else ""}"] ++
      about?.elim [] fun fact => es.map (fact.2 ·.replaced)
    speaks := speaks.map (·.1)
    sentences := [sentence] ++
      reason.gives?.toList.map fun gives => s!"  := {gives (if names then "h#" else s!"‹{stated}›")}"
    branches := [⟨"", speaks.map (·.2), ""⟩] }

def substitutions : List Opening :=
  let of (numbers : List Nat) := numbers.filterMap (equations[·]?)
  let one := equations.map ([·])
  let two := [[0, 0], [0, 3], [2, 1], [6, 0], [4, 7], [5, 8]].map of
  let three := [[0, 0, 0], [1, 3, 4], [6, 8, 2]].map of
  (one ++ two ++ three).flatMap fun es => [false, true].flatMap fun reversed => reasons.flatMap fun reason =>
    (if reason.gives?.isNone then [false] else [false, true]).flatMap fun names =>
      ([none] ++ (facts.take 3).map some).map (substituting es reversed reason names)

/-- The openings in which a substitution stands. Their number has no divisor in common with those of the reasons and the
facts, so that each stands with each. -/
def places : Array Opening := (analysesOf ["the cases of a number", "the cases of an expression",
  "an induction on a number", "the cases of a proposition", "the cases of a derivation", "a loss of generality",
  "a substitution"]).toArray

/-- The texts of the openings and substitutions. -/
def composed : List Composed :=
  (analyses.flatMap fun o =>
    textOf "an opening" [o] :: facts.map fun fact => textOf "an opening with a fact" [o.beside fact]) ++
  (analyses.flatMap fun a => analyses.flatMap fun b => textOf "an opening in another" [a, b] ::
    (facts.take 2).map fun fact => textOf s!"an opening in another, with {fact.1}" [a, b.beside fact]) ++
  -- What a check says of the first case can hide what it would say of the last.
  (analyses.flatMap fun a => analyses.flatMap fun b =>
    textOf "an opening on standing variables, with another in its last case" [a, b] true true ::
      if a.branches.length > 1 then [textOf "an opening in the last case of another" [a, b] true] else []) ++
  (deep.flatMap fun a => deep.flatMap fun b => deep.map fun c => textOf "an opening in two others" [a, b, c]) ++
  substitutions.zipIdx.flatMap fun (o, i) => textOf "a substitution" [o] ::
    (places[i % places.size]?).toList.map fun place => textOf "a substitution in an opening" [place, o]

/-! ## A run -/

/-- A line of what the run writes. -/
def lineOf (form of text : String) (outcome : Outcome) : String :=
  let (outcome, said) := match outcome with
    | .accepted => ("accepted", [])
    | .refused why => ("refused", [s!"reader: {why}"])
    | .said validator certificate =>
      (if (validator ++ certificate).any (·.refuses) then "objected" else "unanswered",
        validator.map (s!"validator: {·}") ++ certificate.map (s!"certificate: {·}"))
    | .failed why => ("failed", [s!"error: {why}"])
  let texts := if said.isEmpty then [] else [("said", toJson said), ("text", .str text)]
  (Json.mkObj ([("form", .str form), ("of", .str of), ("outcome", .str outcome)] ++ texts)).compress

/-- The types to try, in the order of their names. -/
def subjects : CommandElabM (Array Name) := do
  let env ← getEnv
  let found := env.constants.fold (init := #[]) fun found name info =>
    if info matches .inductInfo _ then if isSubject env name then found.push name else found else found
  return found.qsort Name.lt

/-- Try the texts whose numbers are `part` modulo `parts`, where ARTA_RIGHT_TEXTS_PART is `part/parts`, and write a line
of each to the file ARTA_RIGHT_TEXTS_OUT. -/
elab "#right_texts" : command => do
  let some part ← IO.getEnv "ARTA_RIGHT_TEXTS_PART" | throwError "ARTA_RIGHT_TEXTS_PART is not set"
  let some path ← IO.getEnv "ARTA_RIGHT_TEXTS_OUT" | throwError "ARTA_RIGHT_TEXTS_OUT is not set"
  let [some part, some parts] := (part.splitOn "/").map (·.toNat?) | throwError "a part is written as in 0/4"
  let out ← IO.FS.Handle.mk path .write
  let report (line : String) : CommandElabM Unit := do out.putStrLn line; out.flush
  for (c, i) in composed.zipIdx do
    if i % parts == part then
      let (_, outcome) ← trying c.text do
        for sentence in c.before do
          if let some why ← declare sentence then return (c.text, .refused why)
        tryText c.text
      report (lineOf c.form c.of ("\n".intercalate (c.before ++ [c.text])) outcome)
  for name in ← subjects, i in [:(← subjects).size] do
    unless i % parts == part do continue
    let some (.inductInfo info) := (← getEnv).find? name | continue
    for plan in ← liftTermElabM (plansOf info) do
      match plan with
      | .error why => report (lineOf "a type for which the program has no text" why "" (.refused why))
      | .ok plan =>
        let (text, outcome) ← trying (plan.text #["  …"]) (tryPlan plan)
        let setup := if plan.parameters.isEmpty then "" else s!"variable {plan.parameters}\n\n"
        report (lineOf plan.form plan.of (setup ++ text) outcome)

end Arta.RightTexts

open scoped Arta.Almanac.Group Arta.Almanac.Field Arta.Almanac.VectorSpace

-- The texts are many, and what one costs shall not end the run.
set_option maxHeartbeats 1000000

#right_texts
