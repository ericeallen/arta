import ArtaReader
import ArtaReader.Certify.Certify
import ArtaReader.Almanac.IntegerArithmetic
import ArtaReader.Almanac.Reals

/-!
# What the controls of texts share

What their texts speak of, and the commands by which they judge a text: with the proof that the reader makes of it, with the
proof of another text, or with one that no text gives, which the kernel takes (`#refuses_edited`). The control files
`WitnessControls` and `CaseControls` are made of these, and `Certify.AdmissionControls` ends with two.
-/

namespace Arta.WitnessControls

open Lean Elab Command

/-! ## What the texts speak of -/

/-- A notion whose definition says that something exists, and calls it `half`. -/
def IsDouble (n : ℕ) : Prop := ∃ half : ℕ, n = 2 * half

/-- What a rule derives, for the cases of a derivation. -/
inductive Ev : ℕ → Prop
  | zero : Ev 0
  | step (n : ℕ) (h : Ev n) : Ev (n + 2)

/-- What a rule of two numbers derives. -/
inductive Both : ℕ → Prop
  | pair (a b : ℕ) : Both (a + b)

/-- What a rule derives that says the same of its two numbers. -/
inductive Pairs : ℕ → Prop
  | pair (a b : ℕ) (ha : Ev a) (hb : Ev b) : Pairs (a + b)

/-- The same, of the second number alone. -/
inductive Last : ℕ → Prop
  | mk (a b : ℕ) (ha : Ev a) (hb : Ev b) : Last b

/-- What a rule derives twice of its second number, of which it says what it says of the first. -/
inductive Twice : ℕ → ℕ → Prop
  | pair (a b : ℕ) (ha : Ev a) (hb : Ev b) : Twice (b + 1) (b + 1)

/-- What a rule derives of its second number, of which it says so already, and another rule of any number. -/
inductive Kept : ℕ → Prop
  | any (m : ℕ) : Kept m
  | again (a b : ℕ) (ha : Kept a) (hb : Kept b) : Kept (b + 0)

/-- What a rule derives of one of its numbers and asks of the other. -/
inductive Next : ℕ → Prop
  | mk (a b : ℕ) (ha : 5 ≤ a + 1) : Next (b + 1)

theorem ev_four : Ev 4 := .step 2 (.step 0 .zero)

theorem ev_double {n : ℕ} (h : Ev n) : ∃ j, n = 2 * j := by
  induction h with
  | zero => exact ⟨0, rfl⟩
  | step n _ ih => obtain ⟨j, rfl⟩ := ih; exact ⟨j + 1, rfl⟩

/-- What equations compute, for the cases of a computation. -/
def pick : ℕ → ℕ → ℕ
  | 0, b => b
  | a + 1, b => a + b

/-- What equations and a condition compute, for a case that states the condition. -/
def capped : ℕ → ℕ
  | 0 => 0
  | a + 1 => if a ≤ 7 then a else 0

/-- What two conditions compute that say the same of its two numbers. -/
def bounded : ℕ → ℕ → ℕ
  | a, b => if a ≤ 7 then if b ≤ 7 then a + b else 0 else 0

/-- What a proposition says, though no elaboration finds it. The kernel does. -/
@[irreducible] def Veiled (p : Prop) : Prop := p

theorem three_le_seven : 3 ≤ 7 := by decide

/-- What a condition defines, for the cases that follow an unfolding. -/
def cut (n : ℕ) : ℕ := if n = 0 then 1 else n

/-- A notion that says something else in each case, and calls it by another letter. -/
def Splits : ℕ → Prop
  | 0 => ∃ least : ℕ, least = 0
  | n + 1 => ∃ half : ℕ, half = n + 1

/-- The same, by a condition. -/
def Settled (n : ℕ) : Prop := if n = 0 then ∃ least : ℕ, least = 0 else ∃ half : ℕ, half = n

/-- What a proof can record where a text writes `∃ j : ℕ, j ⋅ 0 = 0`. -/
def ZeroProduct : Prop := ∃ k : ℕ, k * 0 = 0

mutual
/-- One of two notions, each derived by the other. -/
inductive EvenBy : ℕ → Prop
  | zero : EvenBy 0
  | step (n : ℕ) (h : OddBy n) : EvenBy (n + 1)
/-- The other. -/
inductive OddBy : ℕ → Prop
  | step (n : ℕ) (h : EvenBy n) : OddBy (n + 1)
end

mutual
/-- A list with an even number of members of a type, one of two notions with a parameter. -/
inductive EvenList (α : Type) : ℕ → Prop
  | nil : EvenList α 0
  | cons (n : ℕ) (a : α) (h : OddList α n) : EvenList α (n + 1)
/-- The other. -/
inductive OddList (α : Type) : ℕ → Prop
  | cons (n : ℕ) (a : α) (h : EvenList α n) : OddList α (n + 1)
end

/-- Two values, for a statement and a proof of it. -/
inductive Mark (p : Prop) (hp : p) : Type
  | red
  | blue

/-- The same, for a number and a proof of what it is. -/
inductive Small (n : ℕ) (hn : n ≤ 7) : Type
  | red
  | blue

/-- What rules derive for a statement and a proof of it, both parameters. -/
inductive Marked (p : Prop) (hp : p) : ℕ → Prop
  | zero : Marked p hp 0
  | step (n : ℕ) (h : Marked p hp n) : Marked p hp (n + 1)

/-- The same, where both are indices. -/
inductive MarkedBy : (p : Prop) → p → ℕ → Prop
  | zero (p : Prop) (hp : p) : MarkedBy p hp 0
  | step (p : Prop) (hp : p) (n : ℕ) (h : MarkedBy p hp n) : MarkedBy p hp (n + 1)

/-- What a rule derives of a number with a proof of what it is. The rule has a proof of its own. -/
inductive Least : {n : ℕ // n ≤ 7} → Prop
  | zero : Least ⟨0, Nat.zero_le 7⟩

/-- Values of two kinds, for the cases of a value of a given kind. -/
inductive Tree : Bool → Type
  | leaf (n : ℕ) : Tree false
  | node (n : ℕ) (t : Tree false) : Tree true

def Tree.size : {b : Bool} → Tree b → ℕ
  | _, .leaf n => n
  | _, .node n _ => n

theorem use_fact {p q : Prop} (hp : p) (h : p → q) : q := h hp

/-- What needs no fact, and uses one. -/
theorem mul_zero_of {p : Prop} (_ : p) (n : ℕ) : n * 0 = 0 := Nat.mul_zero n

theorem mul_zero_of_both {p q : Prop} (_ : p) (_ : q) (n : ℕ) : n * 0 = 0 := Nat.mul_zero n

theorem le_double {n k : ℕ} (h : n ≤ k) : n ≤ k + k := Nat.le_add_right_of_le h

theorem lt_of_between {m n : ℕ} : (∃ k, m < k ∧ k < n) → m < n
  | ⟨_, below, above⟩ => below.trans above

theorem zero_of_sum {m : ℕ} : (∃ k, m + k = 0) → m = 0
  | ⟨_, sum⟩ => Nat.eq_zero_of_add_eq_zero_right sum

/-- A value that is computed by cases, and made of an argument. -/
def keeping (s : Set ℕ) : ℕ → Set ℕ
  | 0 => s
  | _ + 1 => s

/-- The numbers that have a bound. -/
def Bounded : Set ℕ := {n : ℕ | ∃ k : ℕ, n ≤ k}

/-- A number that stands for n, and that only a bound of n lets us write as 0. -/
structure Stand (n : ℕ) where
  value : ℕ

instance {n : ℕ} [Fact (n ∈ Bounded)] : Zero (Stand n) := ⟨⟨0⟩⟩

attribute [premise_name "the first premise" 0] use_fact
attribute [premise_name "the first inclusion" 0] Set.Subset.antisymm

/-- The end of the `attribute`, which reads each name after it as one more. -/
example : True := trivial

/-- A function that gives a quantifier its variable, and calls it k. -/
def bring (Q : (ℕ → Prop) → Prop) : Prop := Q fun k => k * 0 = 0

/-- What asks for a fact, and calls it h. -/
def Grounded (n : ℕ) : Prop := ∃ h : 0 < n, (⟨n, h⟩ : {m : ℕ // 0 < m}).1 * 0 = 0

/-- The natural numbers, with an order that says that something exists. -/
def Back : Type := ℕ
instance : LE Back := ⟨fun x _ => ∃ k : ℕ, k * 0 = (0 : ℕ) ∧ x = x⟩

/-- A notion that says the same of 0 and of any other number, by two letters. -/
def Named : ℕ → Prop
  | 0 => ∃ k : ℕ, k * 0 = 0
  | _ + 1 => ∃ j : ℕ, j * 0 = 0

/-- A notation that says that something exists. Lean marks its letter, so that no text can write it. -/
notation "somezero" => ∃ x : ℕ, x * 0 = 0

/-- The same, around a proposition. -/
notation "somebeside " p => ∃ x : ℕ, p

/-! ## Reading a text -/

/-- Run `act`, and keep nothing of it but which names of variables it used up: the reader remembers
variables by those (`definitionEquations`), so a later text must have others. -/
def undone {α : Type} (act : CommandElabM α) : CommandElabM α := do
  let saved ← get
  try act finally modify fun now => { saved with ngen := now.ngen }

/-- The errors of `text`, and what `read` finds once it is elaborated. Nothing of it is kept. -/
def reading {α : Type} (text : Syntax) (read : CommandElabM α) : CommandElabM (List String × α) := undone do
  modify ({ · with messages := {} })
  -- In turn, so that a proof's errors are among the command's messages.
  withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) (elabCommand text)
  let errors ← ((← get).messages.toList.filter (·.severity == .error)).mapM (·.data.toString)
  return (errors, ← read)

/-- The errors of `text` where a file states it: the reader's, and those of the linters, which judge it once it is
read. A warning is none, also where `check-controls` reads its files with `warningAsError`. Nothing of it is kept. -/
def errorsInFile (text : Syntax) : CommandElabM (List String) := undone do
  modify ({ · with messages := {} })
  let options (opts : Options) : Options := warningAsError.set (Elab.async.set opts false) false
  withScope (fun scope => { scope with opts := options scope.opts }) (elabCommandTopLevel text)
  ((← get).messages.toList.filter (·.severity == .error)).mapM (·.data.toString)

/-- The terms that Lean recorded in `trees` and that nobody can read again: a metavariable in them, or in the scope
recorded with them, is one that the context recorded with them does not know. -/
def unreadable (trees : PersistentArray InfoTree) : Array String :=
  trees.foldl (init := #[]) fun found tree => tree.foldInfo (init := found) fun context info found => Id.run do
    let .ofTermInfo term := info | return found
    let unknown (e : Expr) : Bool := (e.find? fun
      | .mvar id => (context.mctx.findDecl? id).isNone
      | _ => false).isSome
    let inScope := term.lctx.foldl (init := #[]) fun terms x => (terms.push x.type).append x.value?.toArray
    return if (inScope.push term.expr |>.append term.expectedType?.toArray).any unknown then
      found.push (toString (term.stx.reprint.getD "a term without a source").trimAscii) else found

/-- What one of the two checks says of a text that it does not accept: something against the text, or, if `unanswered?`,
why it gives no verdict. -/
structure Objection where
  message : String
  unanswered? : Option Unanswered := none

instance : ToString Objection where
  toString objection := (if objection.unanswered?.isSome then "no verdict: " else "") ++ objection.message

/-- Whether the check says something against the text, and `words` in it. -/
def Objection.refuses (objection : Objection) (words : String := "") : Bool :=
  objection.unanswered?.isNone && objection.message.contains words

/-- Whether the check gives no verdict for a step that it does not know, and says `words` of it. -/
def Objection.doesNotKnow (objection : Objection) (words : String := "") : Bool :=
  objection.unanswered? == some .unknownStep && objection.message.contains words

/-- What a check says of a proof that a text does not give: something against the text (`saying`), or which step it does
not know, so that there is no verdict (`no_verdict`). -/
syntax said := (" saying " <|> " no_verdict ") str

/-- Whether `said` is a refusal. -/
def isRefusal (said : TSyntax ``said) : Bool := (said.raw.find? (·.isToken "saying")).isSome

/-- Whether the check says that. -/
def Objection.saysSo (objection : Objection) (said : TSyntax ``said) : Bool :=
  let words := (⟨said.raw[1]⟩ : StrLit).getString
  if isRefusal said then objection.refuses words else objection.doesNotKnow words

/-- What the validator says of `text`, whose theorem is declared, and what the certificate says. What the
validator leaves recorded must be readable, for the check of a chapter reads it next (`Setup.Known.after`). -/
def objections (text : Syntax) : CommandElabM (List Objection × List Objection) := do
  modifyInfoState fun _ => { enabled := true }
  let validator ← try
      let (names, mismatches) ← Validate.validateCommand text
      if names.isEmpty then throwError "no theorem is found in the text"
      mismatches.toList.mapM fun mismatch => return { message := ← mismatch.message.toString : Objection }
    catch error =>
      let some why := Unanswered.ofMessage? error.toMessageData | throw error
      pure [{ message := ← error.toMessageData.toString, unanswered? := why }]
  let lost := unreadable (← IO.wait (← getInfoState).substituteLazy).trees
  unless lost.isEmpty do throwError "the validator leaves terms recorded that cannot be read: {lost}"
  let verdicts ← Certify.Certificates.certifyCommand text
  if verdicts.isEmpty then throwError "no theorem is found in the text"
  return (validator, (verdicts.toList.filter (·.stage != .checked)).map fun verdict =>
    { message := s!"{verdict.stage.name}: {verdict.why}", unanswered? := verdict.unanswered })

/-- The identifier and the name of the theorem that `text` declares. -/
def theoremOf (text : Syntax) : CommandElabM (Syntax × Name) := do
  let some (id, _) := Validate.theoremBlockIn? (← getEnv) text | throwError "no theorem is found"
  return (id, (← getCurrNamespace) ++ id.getId)

/-- The theorem that `text` declares, its proof with the lemmas that Lean made of its parts written out; or
the reader's errors. -/
def proved (text : Syntax) : CommandElabM (Except (List String) TheoremVal) := do
  let (errors, info?) ← reading text do
    let (_, name) ← theoremOf text
    let some (.thmInfo info) := (← getEnv).find? name | return none
    let value ← liftCoreM <| Core.transform info.value (pre := fun e => do
      let .const part levels := e.getAppFn | return .continue
      unless name.isPrefixOf part do return .continue
      return .visit ((← Core.instantiateValueLevelParams (allowOpaque := true) (← getConstInfo part) levels).beta e.getAppArgs))
    return some { info with value }
  match errors, info? with
  | [], some info => return .ok info
  | _, _ => return .error errors

/-- `objections` to `text` where its theorem is `info`. The kernel takes that proof, or this is an error. -/
def objectionsTo (text : Syntax) (info : TheoremVal) : CommandElabM (List Objection × List Objection) := undone do
  -- In turn, so that what the kernel says against the proof is an error here.
  withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) <| liftCoreM <| addDecl (.thmDecl info)
  addDeclarationRangesFromSyntax info.name text (← theoremOf text).1
  objections text

/-- `e` with `letter` for the variable of each ∃ that a statement writes or that a step takes apart. -/
def withLetter (letter : Name) (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => do
    let properties := match e.getAppFn.constName? with
      | some ``Exists | some ``ExistsUnique | some ``Exists.intro | some ``Rule.take
      | some ``Rule.takeUnique | some ``Rule.choose => [1]
      | some ``Rule.takeBounded | some ``Rule.takeUniqueBounded => [1, 2]
      | _ => []
    return .done <| mkAppN e.getAppFn <| e.getAppArgs.mapIdx fun i arg => match arg with
      | .lam _ type body info => if properties.contains i then .lam letter type body info else arg
      | _ => arg)

/-- The names that `e` binds and a text can write. -/
partial def namesIn : Expr → NameSet
  | .lam n type body _ | .forallE n type body _ => named n ((namesIn type).append (namesIn body))
  | .letE n type value body _ => named n ((namesIn type).append ((namesIn value).append (namesIn body)))
  | .app f a => (namesIn f).append (namesIn a)
  | .mdata _ e | .proj _ _ e => namesIn e
  | _ => {}
where
  named (n : Name) (names : NameSet) : NameSet :=
    if n.hasMacroScopes || n.isAnonymous then names else names.insert n

/-- The theorem `info`, and then with each name of its proof for the letter of every ∃, and what to say of
each. To the kernel they are one theorem with one proof. -/
def letterings (info : TheoremVal) : CommandElabM (List (String × TheoremVal)) := do
  let changed ← (namesIn info.value).toList.mapM fun letter => liftCoreM do
    return (s!" (the proof writes ∃ {letter})",
      { info with type := ← withLetter letter info.type, value := ← withLetter letter info.value })
  return ("", info) :: changed

/-- Log that the control `what` passed, or what was found instead. -/
def verdict (what : StrLit) (problem? : Option String) : CommandElabM Unit :=
  match problem? with
  | none => logInfoAt what m!"WITNESS/{what.getString}"
  | some problem => logErrorAt what m!"{what.getString}: {problem}"

/-- What is wrong if the reader, the validator and the certificate are to take the text, whatever letters its proof
writes. -/
def accepted (text : Syntax) : CommandElabM (Option String) := do
  match ← proved text with
  | .error errors => return s!"the reader says {errors}"
  | .ok info => (← letterings info).findSomeM? fun (how, info) => do
      match ← objectionsTo text info with
      | ([], []) => return none
      | (validator, certificate) =>
        return some s!"the validator says {validator}; the certificate, {certificate}{how}"

/-- The reader, the validator and the certificate take the text, whatever letters its proof writes. -/
elab "#accepts " what:str text:command : command => do
  verdict what (← accepted text)

/-- The reader, the validator and the certificate take the text, with the letters that the reader's proof
writes. -/
elab "#accepts_made " what:str text:command : command => do
  match ← proved text with
  | .error errors => verdict what s!"the reader says {errors}"
  | .ok info => match ← objectionsTo text info with
    | ([], []) => verdict what none
    | (validator, certificate) =>
      verdict what s!"the validator says {validator}; the certificate, {certificate}"

/-- The reader and the validator take the text. The certificate does not know the names that `In each case` gives. -/
elab "#walks " what:str text:command : command => do
  match ← proved text with
  | .error errors => verdict what s!"the reader says {errors}"
  | .ok info =>
    let (validator, _) ← objectionsTo text info
    verdict what (if validator.isEmpty then none else some s!"the validator says {validator}")

/-- The reader refuses the text, and says `words`. -/
elab "#refuses " what:str " saying " words:str text:command : command => do
  let (errors, _) ← reading text (pure ())
  verdict what <| if errors.any (·.contains words.getString) then none
    else s!"the reader does not say {words.getString}: {errors}"

/-- The validator says what is `said` of `text` with the proof that `info` has, whatever letters the proof writes. If
that is a refusal, the certificate refuses the proof too, unless it is not asked. If it is no verdict, the certificate
gives none for the same step. -/
def refusesProof (what : StrLit) (said : TSyntax ``said) (text : Syntax) (info : TheoremVal) (certificate := true) :
    CommandElabM Unit := do
  verdict what (← (← letterings info).findSomeM? fun (how, info) => do
    let (validator, certificate') ← objectionsTo text info
    if !validator.any (·.saysSo said) then return some s!"the validator does not say so{how}: {validator}"
    return if certificate && !certificate'.any (if isRefusal said then (·.refuses) else (·.saysSo said)) then
      some s!"the certificate does not say so{how}: {certificate'}" else none)

/-- The theorem of `made`, but the step that closes the goal is `closing`, a Lean term that speaks of what
stands there. -/
def forged (made closing : Syntax) : CommandElabM TheoremVal := do
  match ← proved made with
  | .error errors => throwError "the theorem to forge has no proof: {errors}"
  | .ok info =>
    let value ← liftTermElabM <| Meta.transform info.value (pre := fun e => do
      unless e.isAppOfArity ``Rule.closesWith 4 do return .continue
      let step ← Term.elabTermEnsuringType closing (← Meta.inferType e)
      Term.synthesizeSyntheticMVarsNoPostponing
      return .done (← instantiateMVars step))
    if value == info.value then throwError "the theorem's proof has no step to forge"
    return { info with value }

/-- The text with the proof forged by `closing` is refused. The proof to forge is the text's own, or that of
the first of the two. -/
elab "#refuses_forged " what:str said:said closing:term:max text:command : command => do
  refusesProof what said text (← forged text closing)

elab "#refuses_forged " what:str said:said closing:term:max made:command "#read_as " text:command : command => do
  refusesProof what said text (← forged made closing)

/-- The reader takes the text, and the checks do not. -/
elab "#refuses_proved " what:str said:said text:command : command => do
  match ← proved text with
  | .error errors => verdict what s!"the reader says {errors}"
  | .ok info => refusesProof what said text info

/-- `text` without each `Take` of a variable. -/
partial def withoutTakes (text : Syntax) : Syntax :=
  let takesVariable (sentence : Syntax) : Bool :=
    sentence.isOfKind ``Arta.takeSentence && (sentence[1].find? (·.isIdent)).isSome && (sentence[1].find? (·.isAtom)).isNone
  match text with
  | .node info kind args =>
    let args := args.map withoutTakes
    if kind == ``Lean.Parser.Tactic.tacticSeq1Indented then
      let kept := args[0]!.getSepArgs.filter (!takesVariable ·)
      .node info kind #[mkNullNode (mkSepArray kept mkNullNode)]
    else .node info kind args
  | leaf => leaf

/-- The reader, the validator and the certificate take the text. Without the `Take` of each variable the reader refuses it
where a file states it, and says `words`; so do the validator, and the certificate, where the reader makes a proof of
it. -/
elab "#needs_take " what:str " saying " words:str text:command : command => do
  if let some problem ← accepted text then return ← verdict what problem
  let taken ← errorsInFile text
  unless taken.isEmpty do return ← verdict what s!"in a file the reader says {taken}"
  let without := withoutTakes text
  let errors ← errorsInFile without
  unless errors.any (·.contains words.getString) do
    return ← verdict what s!"without the `Take` the reader does not say {words.getString}: {errors}"
  let .ok info ← proved without | verdict what none
  refusesProof what (← `(said| saying $words)) without info

/-- The second text is refused with the proof of the first, which the reader takes. With `by_walk`, the validator alone
is asked. -/
elab "#refuses_reread " what:str said:said alone?:("by_walk")? made:command
    "#read_as " text:command : command => do
  match ← proved made with
  | .error errors => verdict what s!"the reader says {errors}"
  | .ok info => refusesProof what said text info (certificate := alone?.isNone)

/-- `proof` where each variable called `old`, whatever Lean adds to keep names apart, is called `new`. -/
def calling (old new : Name) (proof : Expr) : MetaM Expr :=
  Core.transform proof (post := fun
    | .lam name type body info =>
      return .done (.lam (if name.eraseMacroScopes == old then new else name) type body info)
    | e => return .done e)

/-- `proof` where the claim that closes the goal after a `Take` closes the goal before it: so a proof is made where a letter
gives the witness. -/
def byItsClaims (proof : Expr) : MetaM Expr :=
  Meta.transform proof (post := fun e => do
    unless e.isAppOfArity ``Rule.take 4 && e.appArg!.isAppOfArity ``Rule.closes 4 do return .done e
    let #[type, property, witness, _] := e.getAppArgs | return .done e
    let #[claim, _, _, proof] := e.appArg!.getAppArgs | return .done e
    let glue ← Meta.withLocalDeclD `h claim fun h => do
      Meta.mkLambdaFVars #[h] (← Meta.mkAppOptM ``Exists.intro #[type, property, witness, h])
    return .done (← Meta.mkAppM ``Rule.closesWith #[claim, glue, proof]))

open Meta in
/-- `proof` where two `Take`s and the claim after them are the claim alone, for a goal that has both letters. -/
def byItsClaimsOfTwo (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOfArity ``Rule.take 4 && e.appArg!.isAppOfArity ``Rule.take 4 do return .continue
    let #[type, property, witness, next] := e.getAppArgs | return .continue
    let #[type', property', witness', closes] := next.getAppArgs | return .continue
    let #[claim, _, _, proof] := closes.getAppArgs | return .continue
    let glue ← withLocalDeclD `h claim fun h => do
      let inner ← mkAppOptM ``Exists.intro #[type', property', witness', h]
      mkLambdaFVars #[h] (← mkAppOptM ``Exists.intro #[type, property, witness, inner])
    return .done (← mkAppM ``Rule.closesWith #[claim, glue, proof]))

/-- `proof` where the first two cases of each analysis have each other's number. -/
def exchanging (proof : Expr) : MetaM Expr :=
  Core.transform proof (post := fun e => do
    let some number := if e.isAppOfArity ``Rule.case 3 then e.getAppArgs[0]!.nat? else none | return .done e
    return .done (mkAppN e.getAppFn (e.getAppArgs.set! 0 (mkNatLit (1 - number)))))

open Meta in
/-- `proof` where each derivation taken apart is said to be `name`. -/
def analyzing (name : Name) (proof : Expr) : MetaM Expr :=
  Meta.transform proof (pre := fun e => do
    unless e.isAppOfArity ``Rule.inversion 4 do return .continue
    let some d := (← getLCtx).findFromUserName? name | throwError "nothing is called {name}"
    let args := (e.getAppArgs.set! 0 (← instantiateMVars d.type)).set! 1 d.toExpr
    return .continue (some (← mkAppOptM e.getAppFn.constName! (args.map some))))

unsafe def editUnsafe (edit : Syntax) : TermElabM (Expr → MetaM Expr) := do
  Term.evalTerm _ (← Term.elabType (← `(Expr → MetaM Expr))) edit

/-- The function that the text `edit` states. -/
@[implemented_by editUnsafe] opaque editOf (edit : Syntax) : TermElabM (Expr → MetaM Expr)

/-- The theorem `info` with what `edit`, a function from proofs to proofs, makes of its proof. -/
def edited (edit : Syntax) (info : TheoremVal) : CommandElabM TheoremVal := do
  let value ← liftTermElabM do (← editOf edit) info.value
  if value.equal info.value then throwError "there is nothing to edit"
  return { info with value }

/-- The second text is refused with what `edit`, a function from proofs to proofs, makes of the first one's. With
`by_walk`, the validator alone refuses it: the certificate, which is made of what the validator takes, does not
ask. -/
elab "#refuses_edited " what:str said:said alone?:("by_walk")? edit:term:max made:command
    "#read_as " text:command : command => do
  match ← proved made with
  | .error errors => verdict what s!"the reader says {errors}"
  | .ok info => refusesProof what said text (← edited edit info) (certificate := alone?.isNone)

/-- The text is taken with its own proof, and refused with what `edit` makes of that. With `by_walk`, the validator
alone is asked. With `in_a_case`, only a case names what closes the goal, so the text is refused with its own proof as
well, for that alone. -/
elab "#refuses_edited " what:str said:said alone?:("by_walk")? case?:("in_a_case")? edit:term:max
    text:command : command => do
  match ← proved text with
  | .error errors => verdict what s!"the reader says {errors}"
  | .ok info =>
    let certificate := alone?.isNone
    let (validator, certificate') ← objectionsTo text info
    let expected := if case?.isSome then
        !validator.isEmpty && validator.all (·.refuses "no sentence introduces") &&
          (!certificate || certificate'.any (·.refuses))
      else validator.isEmpty && (!certificate || certificate'.isEmpty)
    unless expected do return ← verdict what s!"with its own proof the text is met by {validator}, {certificate'}"
    refusesProof what said text (← edited edit info) certificate

end Arta.WitnessControls
