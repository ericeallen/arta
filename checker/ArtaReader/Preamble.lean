import ArtaReader.Claims

/-!
# Statements: a preamble and a conclusion

A statement is a **preamble** of `Let` and `Suppose` sentences followed by a **conclusion**,
`Then q` or `q` alone:

    Theorem refined_error_lt_one
      Let d, n ∈ ℕ and ε ∈ ℝ
      Suppose n ≤ d, 0 ≤ ε, and ε * 3 ^ (d + 1) ≤ 2
      Then ε * ((3 / 2) * (3 ^ n - 1) - n) < 1
    Proof
      …

Each sentence ends by layout (`Layout.sentenceEndChecked`), with no terminal period; its formulas
are read only up to the end of its last authored token (`sentenceBoundChecked`) before Lean parses
any of them, and a leftover trailing period is refused at its exact byte so `2.` or `x.1.` is never
lexed into a formula. Within a sentence, a binding's set or type and a supposition end before `and`,
and a binding's before `such that` (`StopSlot.statement`), outside brackets: at the first of these
before which a whole term ends, so that a formula's own `such that`, as in `Suppose there exists x
such that p`, is its own.

The conclusion is a formula, which may say in words what `∀`, `∃` and `→` say
(`ArtaReader/WordFormulas.lean`), at any depth: `for all x ∈ S such that p, q`, `there exist x ∈ D
such that q`, `if p, then q`. A result that relies on a junk value deliberately, as another book relies on
`x / 0 = 0`, names the registered convention before its formula, `Then, under total real division,
q` (`conventionConclusion`, `ArtaReader/JunkValues.lean`).

The preamble's variables and hypotheses become the theorem's parameters
(`Preamble.decide`): a variable is implicit exactly when the type of some later parameter
mentions it, Mathlib's convention, and a
supposition whose proposition is a class is an instance parameter. Explicit parameters follow
the order of the sentences. `x ∈ T` with `T` a type gives `x : T`, and `x ⊆ T` gives
`x : Set T` (resolution 8); with `S` a set, `x ∈ S` gives `x` and its hypothesis `hx : x ∈ S`,
as `Let x ∈ S` does in a proof.
-/

namespace Arta.Preamble

open Lean Parser

/-- One supposition, with its name if the text gives it one: `p, and call this h`. -/
syntax supposition := statementTerm (atomic(namingClause))?

/-- A preamble's suppositions, as `n ≤ d, 0 ≤ ε, and ε * 3 ^ (d + 1) ≤ 2`. -/
syntax suppositions := sepBy1(supposition, ", ", listSep)

/-- The sentences of a statement's preamble. `Throughout` reads the same bindings and
suppositions. -/
declare_syntax_cat arta_preamble_sentence (behavior := both)
@[term_parser high] def artaPreambleSentenceQuot : Parser :=
  Layout.categoryQuot `arta_preamble_sentence

/-- `Let <bindings>`: the statement's variables, as `Let d, n ∈ ℕ and ε ∈ ℝ`, `Let V be a vector
space over F`, `Let x ∈ S such that p`, read by the one grammar of every `Let`
(`Arta.Binders.letBinders`). Each is a parameter of the theorem, implicit exactly when a later
parameter's type mentions it. -/
syntax (name := letSentence) statementBoundary(&"Let" Arta.Binders.letBinders) :
  arta_preamble_sentence

/-- `Suppose p₁, p₂, and p₃`: the statement's hypotheses, each a parameter of the theorem, an
instance parameter if its proposition is a class. `, and call this h` names one. -/
syntax (name := supposeSentence) statementBoundary(&"Suppose" (&"that")? suppositions) :
  arta_preamble_sentence

/-! ## Noted facts

A statement's preamble may note a fact derived from what it has said before, with the sentences a
proof states a fact with, and its justification as a proof writes it ( ,
the specification#dependent-statement-facts; the specification, option (b)):

    Suppose Shape.vec n = Shape.vec n', and call this h
    By Shape.vec.inj and h, n' = n, and call this hn
      := (Shape.vec.inj h).symm
    Let t : Tw B k Θ (.vec n) and i : Fin n'
    Then Tw.eval ψ (Tw.castShape t) ρ i = Tw.eval ψ t ρ (Fin.cast i)

The fact is in scope for the formulas after it, so that a proof argument is filled from it as
from a supposition (`ProofArguments`). It is no hypothesis: it is elaborated as a local definition
and reduced out of the statement, its proof in its place, so that the theorem's type is exactly
what the formulas say with their proof arguments filled (`elabNoted`). -/

/-- What a noted fact cites, `By X and h,`: the results and hypotheses its justification uses. -/
syntax notedBy := &"By" citedList ","

/-- The lead of a noted fact that cites nothing, `Note that`. -/
syntax notedNote := &"Note" (&"that")?

/-- `p`, read only before the sentence's valid justification `:=` (either on a deeper line or
inline), preserving any formula-internal `:=` such as `let` or `have`. -/
def beforeJustificationFn (p : ParserFn) : ParserFn := fun c s =>
  if c.quotDepth > 0 then p c s else
  let start := c.savedPos?.getD s.pos
  let formulaStart := s.pos
  let margin := Layout.lineIndentPos c start
  let scanStart :=
    if (c.fileMap.toPosition start).line == (c.fileMap.toPosition formulaStart).line then formulaStart
    else start
  let stopRes : Except String String.Pos.Raw := do
    let sentStop ← Layout.boundedEndChecked c s scanStart (some margin)
    let prefixOk (cPre : ParserContext) (s' : ParserState) (prefixStop : String.Pos.Raw) : Bool :=
      Layout.isCompleteFormulaPrefix (termParser 0).fn cPre s' formulaStart prefixStop
        (allowClauses := true)
    let just? ← Layout.findJustificationChecked c s formulaStart sentStop prefixOk
    return (just?.map (·.1)).getD sentStop
  match stopRes with
  | .error msg => s.mkUnexpectedErrorAt msg start
  | .ok stop =>
    if h : stop ≤ c.inputString.rawEndPos then withResetCacheFn p (c.setEndPos stop h) s else p c s

/-- `p`, bounded before its sentence's justification (`beforeJustificationFn`). -/
def beforeJustification (p : Parser) : Parser :=
  { p with fn := beforeJustificationFn p.fn }

/-- `beforeJustification p` prints as `p` does. -/
@[combinator_formatter beforeJustification] def beforeJustification.formatter
    (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p

/-- `beforeJustification p` parenthesizes as `p` does. -/
@[combinator_parenthesizer beforeJustification] def beforeJustification.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- The formula of a noted fact: a term ending at its layout boundary before the sentence's
justification. -/
@[run_parser_attribute_hooks] def notedFormula : Parser :=
  beforeJustification sentenceTerm

/-- `By X and h, p, and call this hn` or `Note that p`, each with its justification on the lines
after or inline, `:= j`, as a proof writes it: a fact derived from what the preamble has said
before it, `By` citing the results and hypotheses its justification uses. The fact is in scope for
the formulas after it, so that a proof argument is filled from it, as from a supposition. It is no
hypothesis: the statement is what its formulas say with the fact's proof in its place. -/
syntax (name := notedSentence) notedBoundary((notedBy <|> notedNote) notedFormula
    (atomic(namingClause))? (justification)?) : arta_preamble_sentence

/-- A statement's conclusion: `Then q`, or `q` alone, or with the conventions it relies on,
`Then, under total real division, q` -/
declare_syntax_cat arta_conclusion (behavior := both)
@[term_parser high] def artaConclusionQuot : Parser := Layout.categoryQuot `arta_conclusion

/-- `Then q`, or `q`: the conclusion, a formula, in words or symbols at any depth
(`ArtaReader/WordFormulas.lean`). -/
syntax (name := conclusion) statementBoundary((&"Then" sentenceTerm) <|> sentenceTerm) :
  arta_conclusion

/-- Advance past the names of the conventions a conclusion cites, words up to the comma that ends
them, never parsed: `total real division and total real inversion`. -/
def conventionNamesFn : ParserFn := fun c s =>
  let start := s.pos
  let s := takeWhileFn (fun ch => ch.isAlpha || ch == ' ' || ch == '\n' || ch == '-' || ch == '\'')
    c s
  if s.hasError then s
  else if s.pos == start then
    s.mkErrorAt "the name of a registered convention, as `total real division`" start
  else if c.atEnd s.pos || String.Pos.Raw.get c.inputString s.pos != ',' then
    s.mkErrorAt "`,` after the names of the conventions" s.pos
  else s

/-- The names of the conventions a conclusion cites (`conventionNamesFn`), an atom of the text. -/
def conventionNames : Parser :=
  { fn := rawFn conventionNamesFn (trailingWs := true) }

/-- The names print as their atom does. -/
@[combinator_formatter conventionNames] def conventionNames.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous

/-- The names parenthesize as an atom does. -/
@[combinator_parenthesizer conventionNames] def conventionNames.parenthesizer :
    PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

/-- `Then, under total real division, q`, or `Under total real division, q` without a preamble:
the conclusion `q`, which holds under the junk-value conventions it names, each registered by the
Almanac (`register_junk_convention`), several joined by `and`. The junk-value check reads
the result as for any other, and each junk value it finds must be one a cited convention covers:
its operation, on its type, in its degenerate case. `arta-lean check` lists the conventions with its
verdict; they are no opt-out. -/
syntax (name := conventionConclusion) statementBoundary(((&"Then" ", " &"under") <|> &"Under")
  conventionNames ", " sentenceTerm) : arta_conclusion

/-- The conventions `names`, the atom `conventionNames` reads, cites, each with its words joined by
one space: `total real division and total real inversion` cites two. -/
def conventionNamesOf (names : String) : Array String := Id.run do
  let words := (names.split Char.isWhitespace).toList.map (·.toString) |>.filter (!·.isEmpty)
  let mut found : Array String := #[]
  let mut current : Array String := #[]
  for word in words do
    if word == "and" then
      found := found.push (" ".intercalate current.toList)
      current := #[]
    else current := current.push word
  return found.push (" ".intercalate current.toList)

/-- The conventions a statement's conclusion cites (`conventionConclusion`), with the syntax that
names them; none if it cites none. -/
def citedConventions? (conclusion : Syntax) : Option (Syntax × Array String) :=
  if conclusion.isOfKind ``conventionConclusion then
    let names := conclusion[1]
    some (names, conventionNamesOf names.getAtomVal)
  else none

/-! ## Reading a statement -/

/-- A fact a statement's preamble notes (`notedSentence`): its formula, the name `, and call this
h` gives it, the term of its justification if the text writes one, what `By` cites, and its
sentence. -/
structure NotedFact where
  formula : Term
  name? : Option Ident
  justification? : Option Term
  cited : Array Syntax
  sentence : Syntax
  deriving Inhabited

/-- A preamble's item, in the order of the text. -/
inductive Item where
  /-- A variable, with its type if the text gives one. -/
  | typed (x : Ident) (type? : Option Term)
  /-- A variable with a binder predicate, `x ∈ S` or `x ≤ d`. -/
  | predicate (x : Ident) (pred : Syntax)
  /-- A supposition, with the name `, and call this h` gives it. -/
  | supposed (p : Term) (name? : Option Ident)
  /-- A fact derived from the items before it (`notedSentence`), which gives no parameter. -/
  | noted (fact : NotedFact)
  deriving Inhabited

/-- The items of one binding. -/
def bindingItems (binding : Syntax) : Array Item :=
  let (names, stated?) := bindingParts binding
  names.map fun x => match stated? with
    | none => .typed x none
    | some stated =>
      if stated.getKind == ``typeBinding then .typed x (some ⟨stated[1]⟩)
      else .predicate x stated[0]

/-- The type a phrase `x is P` gives its subject when it supposes nothing of it, as
`x is a set` (`Arta.Almanac.Sets.IsSet`) does: `P` is a class, and an instance of it is found for
every subject and holes, with no instance supposed of any of them. Then `Let x be P.` binds `x`
alone, and the statement
has no premise its source lacks (`@[transcribes]` compares statements). Otherwise none, and the
phrase's supposition is a parameter, as Almanac's `F is ℝ or ℂ` instance `[RCLike F]` is. -/
def unconstrainedSubjectType? (constant : Name) : MetaM (Option Term) := do
  unless isClass (← getEnv) constant do return none
  let info ← getConstInfo constant
  let levels := info.levelParams.map Level.param
  Meta.forallTelescopeReducing (info.type.instantiateLevelParams info.levelParams levels)
      fun xs _ => do
    let infos ← xs.mapM (·.fvarId!.getBinderInfo)
    if infos.any (·.isInstImplicit) then return none
    let some subject := (xs.zip infos).find? (·.2.isExplicit) |>.map (·.1) | return none
    let subjectType ← Meta.whnf (← Meta.inferType subject)
    let holds ← try pure (← Meta.synthInstance? (mkAppN (.const constant levels) xs)).isSome
      catch _ => pure false
    unless holds do return none
    match subjectType with
    | .sort level =>
      if level matches .succ _ then some <$> `(Type _) else some <$> `(Sort _)
    | _ =>
      -- A value may itself carry a type, as a book's finite choice of scalar fields does.
      -- A dependent subject type cannot escape this telescope as free syntax.
      if subjectType.hasFVar || subjectType.hasMVar then return none
      some <$> PrettyPrinter.delab subjectType

/-- Whether `C x …`, the constant `constant` applied to a subject and its holes, is something
supposed of `x`: a class, as a structure or `K is ℝ or ℂ` is, or a proposition, as a property is.
Otherwise the constant is a type former, as a map structure is, whose values `x` is. -/
def supposedOfSubject (constant : Name) : MetaM Bool := do
  if isClass (← getEnv) constant then return true
  let info ← getConstInfo constant
  Meta.forallTelescopeReducing info.type fun _ result => return result.isProp

/-- How a noun phrase describes the names it binds (`Binders.Domain.noun`), for every slot that
reads one: what each name is. -/
inductive NounReading where
  /-- A class every subject satisfies: the name has the subject's type, with its own universe
  if that is a sort (`unconstrainedSubjectType?`), and nothing is supposed of it. -/
  | unconstrained (type : Term)
  /-- A class or a proposition, as a structure, `x is ℝ or ℂ`, or a property is: what is supposed
  of the name `x`, `C x …`. -/
  | supposed (property : Ident → Term)
  /-- A type former, as a map structure is: the type of the names, `C …`. -/
  | former (type : Term)
  deriving Inhabited

-- A universal class adds no premise, but its written arguments still have to type-check.
-- Defer that check until earlier bindings of the statement are in scope.
run_cmd modifyEnv (addSyntaxNodeKind · `Arta.Preamble.checkedNounType)

/-- Check a universal noun's arguments without adding its already satisfied class as a premise. -/
@[term_elab checkedNounType]
def elabCheckedNounType : Elab.Term.TermElab := fun stx _ => Elab.Term.withoutErrToSorry do
  let checked ← Elab.Term.elabTerm stx[0] none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let .lam _ type _ _ := (← instantiateMVars checked)
    | throwErrorAt stx "a checked noun type must bind its subject"
  return type

/-- How the noun phrase of the constant `constant` with the holes `holes` describes its names
(`NounReading`), `ref` where the text writes it. -/
def nounReading (constant : Name) (holes : Array Term) (ref : Syntax) : MetaM NounReading := do
  let head := mkCIdentFrom ref constant (canonical := false)
  let some arguments := Binders.nounArguments holes ref
    | throwErrorAt ref "a noun phrase must bind every written hole to its argument"
  if let some type ← unconstrainedSubjectType? constant then
    if holes.isEmpty then return .unconstrained type
    let subject := mkIdent (← mkFreshUserName `subject)
    let applied : Term := ⟨Syntax.mkApp head (#[(subject : Term)] ++ arguments)⟩
    let checked ← `(fun ($subject : $type) => $applied)
    return .unconstrained ⟨.node .none `Arta.Preamble.checkedNounType #[checked]⟩
  if ← supposedOfSubject constant then
    return .supposed fun x => Syntax.mkApp head (#[(x : Term)] ++ arguments)
  return .former (Syntax.mkApp head arguments)

/-- The items of one group of a `Let`'s binding (`Arta.Binders.letBinders`): a name group's
names with their type or predicate (`bindingItems`); a noun phrase's names, each with what it is
(`nounReading`): a type for a class every type satisfies, as `x is a set`, the name and the
supposition `C x …` for any other class or a proposition, an instance for a class, or for a type
former, as a map structure, `x : C …`. A singular noun phrase binds one name, a plural one
several. One reader for every slot: a statement, `Throughout`, and a proof's `Let`. -/
def groupItems (g : Binders.Group) : MetaM (Array Item) := do
  if let some msg := Binders.nounNumberError? g then throwErrorAt g.ref msg
  match g.domain with
  | .noun constant _ holes =>
    match ← nounReading constant holes g.ref with
    | .unconstrained type => return g.names.map fun x => .typed x (some type)
    | .supposed property => return g.names.flatMap fun x => #[.typed x none, .supposed (property x) none]
    | .former type => return g.names.map fun x => .typed x (some type)
  | _ => return bindingItems g.ref

/-- The items of a `Let`'s binding (`Arta.Binders.letBinders`), in order: each group's
(`groupItems`), then what all the names satisfy together, `such that p`, a supposition. -/
def letItems (binders : Syntax) : MetaM (Array Item) := do
  let items ← (Binders.groupsOf binders).flatMapM groupItems
  return match Binders.suchThat? binders with
    | some p => items.push (.supposed p none)
    | none => items

/-- How the items of a preamble sentence that another module declares are read: its variables
and suppositions, in order. -/
abbrev SentenceItems := Syntax → MetaM (Array Item)

/-- `@[preamble_items kind]`: how the items of a preamble sentence of the syntax kind `kind` are
read (`SentenceItems`). The elaborator (`sentenceItems`) and the validator's reading of a statement
(`ArtaReader.StatementCheck`) both consult it for a sentence that is not `Let` or `Suppose`. -/
initialize preambleItemsAttribute : KeyedDeclsAttribute SentenceItems ←
  unsafe KeyedDeclsAttribute.init {
    name := `preamble_items
    descr := "how the items of a ArtaReader preamble sentence of this kind are read"
    valueTypeName := ``SentenceItems
    evalKey := fun _ stx => Elab.syntaxNodeKindOfAttrParam `Arta stx
  }

/-- The items of a preamble sentence a registered reader reads (`@[preamble_items]`), if one is
registered for its kind. -/
def registeredItems? (sentence : Syntax) : MetaM (Option (Array Item)) := do
  match preambleItemsAttribute.getValues (← getEnv) sentence.getKind with
  | reader :: _ => return some (← reader sentence)
  | [] => return none

/-- The fact a `notedSentence` notes. What `By` cites is refused unless it names a result or a
hypothesis, since a statement has no definition introduced, no induction hypothesis and no latest
fact for a word to say. The name is read as a supposition's is. -/
def notedFactOf (sentence : Syntax) : MetaM NotedFact := do
  let reason := sentence[0]
  let cited := if reason.isOfKind ``notedBy then citedListItems reason[1] else #[]
  for item in cited do
    if (citedWord? item).isSome || (`Arta).isPrefixOf item.getKind then
      throwErrorAt item "a noted fact cites results and hypotheses by name: `By X and h, p`"
  let name? ← sentence[2].getOptional?.mapM fun clause => do
    checkNamingWord clause
    return mkIdentFrom clause[4] (← namedHypothesis clause[4])
  return { formula := ⟨sentence[1]⟩, name?, cited, sentence
           justification? := sentence[3].getOptional?.map fun j => ⟨j[1]⟩ }

/-- The items of a preamble sentence, in order. A supposition's name is read as in a proof
(`namedHypothesis`), so that a phrase names it as it would there. -/
def sentenceItems (sentence : Syntax) : MetaM (Array Item) := do
  if sentence.getKind == ``letSentence then
    let items ← letItems sentence[1]
    -- `this`, `ih` and `ihx` are ArtaReader's names inside justifications (`ArtaReader.Hygiene`).
    for item in items do
      match item with
      | .typed x _ | .predicate x _ => Hygiene.checkChosenName x x.getId
      | .supposed .. | .noted _ => pure ()
    return items
  if sentence.getKind == ``supposeSentence then
    return ← sentence[2][0].getSepArgs.mapM fun item => do
      match item[1].getOptional? with
      | none => return .supposed ⟨item[0]⟩ none
      | some clause =>
        checkNamingWord clause
        let name ← namedHypothesis clause[4]
        return .supposed ⟨item[0]⟩ (some (mkIdentFrom clause[4] name))
  if sentence.getKind == ``notedSentence then return #[.noted (← notedFactOf sentence)]
  if let some items ← registeredItems? sentence then return items
  throwErrorAt sentence "this sentence is not one of a statement's preamble"

/-! ## Elaborating a noted fact -/

/-- A noted fact in scope for the term after it (`elabNoted`): internal syntax, never read from
text, under which a statement's parameters and conclusion after a noted fact are written
(`underNoted`). It holds the fact's sentence, and `first` where the statement's elaboration meets
the fact first, which reports what its justification's discharge says. -/
syntax (name := notedScope) "arta_noted% " arta_preamble_sentence (&"first")? term : term

open Elab Term Meta in
/-- The proposition a noted fact states, elaborated here, fully determined. -/
def elabNotedFormula (fact : NotedFact) : TermElabM Expr := withRef fact.formula do
  let p ← withSynthesize (postpone := .no) (elabType fact.formula)
  let p ← instantiateMVars p
  unless ← Meta.isProp p do throwError "a noted fact is a proposition:{indentExpr p}"
  if p.hasExprMVar then throwError "the noted fact is not fully determined:{indentExpr p}"
  return p

open Elab Term Meta in
/-- The proof of the noted fact `fact`, the proposition `p`: its justification, discharged as a
proof's fact is (`Arta.discharge`), so that it proves `p`, uses each result and hypothesis `By`
cites, uses only what the book permits, and is drafted where the text writes none. What the
discharge reports is kept where `report` is set, at the fact's first occurrence in the statement,
and dropped elsewhere, where it would only repeat it. -/
def notedProof (fact : NotedFact) (p : Expr) (report : Bool) : TermElabM Expr := do
  let indent := lineIndentationAt (← getFileMap) (fact.sentence.getPos?.getD 0) + 2
  let messages := (← getThe Core.State).messages
  let goal ← mkFreshExprSyntheticOpaqueMVar p
  try
    discard <| Tactic.run goal.mvarId! do
      let proof ← discharge fact.sentence p fact.cited (fact.justification?.map (·.raw)) indent
      goal.mvarId!.assign proof
    instantiateMVars goal
  finally
    unless report do modifyThe Core.State fun s => { s with messages }
where
  /-- The indentation of the line `pos` is on. -/
  lineIndentationAt (fileMap : FileMap) (pos : String.Pos.Raw) : Nat :=
    let text := String.Pos.Raw.extract fileMap.source (fileMap.lineStart (fileMap.toPosition pos).line) pos
    text.length - text.trimAsciiStart.toString.length

open Elab Term Meta in
/-- `k`, with the noted fact `fact` in scope: a local definition of its proposition, its value the
fact's proof (`notedProof`, reported where `report` is set), under its name or an inaccessible
one. `k` is given the local and the proof. -/
def withNoted {α : Type} (fact : NotedFact) (report : Bool) (k : Expr → Expr → TermElabM α) :
    TermElabM α := do
  let p ← elabNotedFormula fact
  let proof ← notedProof fact p report
  let name ← match fact.name? with
    | some name => pure name.getId
    | none => mkFreshUserName `this
  withLetDecl name p proof fun x => k x proof

open Elab Term Meta in
/-- Elaborate `arta_noted% S first? body` (`notedScope`): `body`, with the fact the sentence `S`
notes in scope (`withNoted`), so that a proof argument in it is filled from the fact; then the fact
reduced out of it, its local replaced by its proof, so that what `body` states mentions no noted
fact and is what the text's formula says with that proof in place. -/
@[term_elab notedScope] def elabNoted : TermElab := fun stx expected? => do
  let fact ← notedFactOf stx[1]
  withNoted fact (report := stx[2].getNumArgs > 0) fun x _ => do
    let e ← instantiateMVars (← withSynthesize (postpone := .no) (elabTerm stx[3] expected?))
    match ← mkLetFVars #[x] e with
    | .letE _ _ value body _ => instantiateMVars (body.instantiate1 value)
    | e => return e

/-! ## Parameters -/

/-- The kind of a parameter: explicit `(x : τ)`, implicit `{x : τ}`, or an instance `[h : C]`. -/
inductive Kind where
  | explicit
  | implicit
  | inst
  deriving DecidableEq, Repr, Inhabited

/-- One parameter of a statement: its name, its type, whether it is a variable (else a
hypothesis), and its kind once decided. -/
structure Parameter where
  name : Ident
  type : Term
  isVariable : Bool
  kind : Kind := .explicit
  deriving Inhabited

/-- Whether `stx` denotes a type, directly or through `CoeSort`. Collections keep their membership
meaning rather than binding elements of their coerced subtype. Leaves no trace. -/
def isType (stx : Syntax) : Elab.TermElabM Bool := do
  let saved ← saveState
  try
    let e ← Elab.Term.withoutErrToSorry <| Elab.Term.elabTerm stx none
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    return (← Binders.typeCarrier? (← instantiateMVars e)).isSome
  catch _ => return false
  finally saved.restore (restoreInfo := true)

/-- The hypothesis a binding's predicate gives `x`: `hx`, as `Let x ∈ S` names it in a proof. -/
def hypothesisName (x : Ident) : Ident := mkIdent (x.getId.appendBefore "h")

/-- The parameters a predicate binding gives, `x ∈ T` with `T` a type being `x : T`, and
`x ⊆ T` being `x : Set T`, as `asType` decides; otherwise `x` and its hypothesis `hx`. -/
def predicateParameters (x : Ident) (pred : Syntax) (asType : Bool) : MacroM (Array Parameter) := do
  if asType then
    if let some (relation, set) := boundedBy? pred then
      let type ← if relation == "∈" then pure set else `($(mkIdent `Set) $set)
      return #[{ name := x, type, isVariable := true }]
  let hole ← `(_)
  let hypothesis ← `(satisfies_binder_pred% $x $(⟨pred⟩))
  return #[{ name := x, type := hole, isVariable := true },
    { name := hypothesisName x, type := hypothesis, isVariable := false }]

/-- `body` in the scope of the noted facts `noted`, the earliest outermost (`notedScope`), each
marked `first` as its flag says. -/
def underNoted (noted : Array (NotedFact × Bool)) (body : Term) : Term :=
  noted.foldr (init := body) fun (fact, first) body =>
    ⟨mkNode ``notedScope #[mkAtom "arta_noted%", fact.sentence,
      mkNullNode (if first then #[mkAtom "first"] else #[]), body]⟩

/-- The parameters of a preamble's items, each predicate read by `asType?` (by default not a
type), unnamed hypotheses getting fresh inaccessible names; and the noted facts, each with whether
no parameter's type is written in its scope. A noted fact gives no parameter: each parameter after
it has its type written in the fact's scope (`underNoted`), unless the text leaves the type to be
inferred, the first such type marked as the fact's first occurrence. -/
def parametersAndNoted (items : Array Item) (asType : Nat → Bool := fun _ => false) :
    MacroM (Array Parameter × Array (NotedFact × Bool)) := do
  let mut out := #[]
  let mut noted : Array (NotedFact × Bool) := #[]
  for item in items, i in [0:items.size] do
    let params ← match item with
      | .typed x type? =>
        let type ← match type? with
          | some type => pure type
          | none => `(_)
        pure #[{ name := x, type, isVariable := true }]
      | .predicate x pred => predicateParameters x pred (asType i)
      | .supposed p name? =>
        let name ← match name? with
          | some name => pure name
          | none => `(h)
        pure #[{ name, type := p, isVariable := false }]
      | .noted fact =>
        noted := noted.push (fact, true)
        pure #[]
    for p in params do
      if p.type.raw.isOfKind ``Lean.Parser.Term.hole || noted.isEmpty then out := out.push p
      else
        out := out.push { p with type := underNoted noted p.type }
        noted := noted.map fun (fact, _) => (fact, false)
  return (out, noted)

/-- The parameters of a preamble's items (`parametersAndNoted`). -/
def parametersOf (items : Array Item) (asType : Nat → Bool := fun _ => false) :
    MacroM (Array Parameter) :=
  return (← parametersAndNoted items asType).1

/-- The conclusion `conclusion` of a statement whose preamble's items are `items`, written in the
scope of each noted fact (`underNoted`), marked as the fact's first occurrence where no parameter's
type is written in its scope. -/
def notedConclusion (items : Array Item) (conclusion : Term) : MacroM Term :=
  return underNoted (← parametersAndNoted items).2 conclusion

/-- Refuse a noted fact in a preamble whose heading is not a theorem's statement, `what` saying
what the heading declares. -/
def refuseNoted (items : Array Item) (what : String) : MetaM Unit := do
  for item in items do
    if let .noted fact := item then
      throwErrorAt fact.sentence m!"a noted fact belongs to a theorem's statement, not to {what}"

/-- The binder syntax of a parameter of the decided kind. An unnamed instance is anonymous. -/
def Parameter.binder (p : Parameter) : MacroM (TSyntax ``Lean.Parser.Term.bracketedBinder) :=
  match p.kind with
  | .explicit => `(Lean.Parser.Term.bracketedBinderF| ($p.name : $p.type))
  | .implicit => `(Lean.Parser.Term.bracketedBinderF| {$p.name : $p.type})
  | .inst =>
    if p.name.getId.hasMacroScopes then `(Lean.Parser.Term.bracketedBinderF| [$p.type])
    else `(Lean.Parser.Term.bracketedBinderF| [$p.name : $p.type])

/-- The kinds of `params`, elaborated in order here: a variable is implicit exactly when the type
of some later parameter mentions it, and a hypothesis whose type is a class is an instance. -/
def kindsOf (params : Array Parameter) : Elab.TermElabM (Array Kind) := do
  let binders ← params.mapM fun p => Elab.liftMacroM p.binder
  Elab.Term.elabBinders binders fun xs => do
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let types ← xs.mapM fun x => do instantiateMVars (← Meta.inferType x)
    let mut kinds := #[]
    for p in params, x in xs, i in [0:xs.size] do
      if p.isVariable then
        let mentioned := (types.extract (i + 1) types.size).any (·.containsFVar x.fvarId!)
        kinds := kinds.push (if mentioned then .implicit else .explicit)
      else
        kinds := kinds.push (if (← Meta.isClass? types[i]!).isSome then .inst else .explicit)
    return kinds

/-- How each item reads, elaborated in order: for a predicate binding `x ∈ T` or `x ⊆ T`,
whether `T` is a type. Each earlier item is in scope for a later one. -/
partial def typeReadings (items : Array Item) : Elab.TermElabM (Array Bool) :=
  go 0 #[]
where
  /-- The readings from item `i` on, those before it `found`. -/
  go (i : Nat) (found : Array Bool) : Elab.TermElabM (Array Bool) := do
    if h : i < items.size then
      let item := items[i]
      let asType ← match item with
        | .predicate _ pred => match boundedBy? pred with
          | some (_, set) => isType set
          | none => pure false
        | _ => pure false
      let found := found.push asType
      -- An item that does not elaborate leaves the later ones their default reading, so that the
      -- earlier ones keep theirs and the error is reported where the item is.
      if let .noted fact := item then
        return ← try withNoted fact (report := false) fun _ _ => go (i + 1) found
          catch _ => pure found
      try
        let params ← Elab.liftMacroM <| parametersOf #[item] fun _ => asType
        let binders ← params.mapM fun p => Elab.liftMacroM p.binder
        Elab.Term.elabBinders binders fun _ => go (i + 1) found
      catch _ => return found
    else return found

/-- The decided parameters of a preamble's items: how each predicate binding reads
(`typeReadings`), then each parameter's kind (`kindsOf`), all elaborated here and then forgotten.
Where elaboration fails, the readings decided before the failure stand, the later predicates are
read as membership, and every parameter is explicit, so that the theorem's own elaboration reports
the error where it is. -/
def decide (items : Array Item) : Elab.TermElabM (Array Parameter) := do
  let saved ← saveState
  let (params, kinds?) ← try
      Elab.Term.withoutErrToSorry do
        let readings ← typeReadings items
        let params ← Elab.liftMacroM <| parametersOf items fun i => readings[i]?.getD false
        let kinds? ← try some <$> kindsOf params catch _ => pure none
        pure (params, kinds?)
    catch _ => pure (← Elab.liftMacroM <| parametersOf items, none)
  saved.restore (restoreInfo := true)
  match kinds? with
  | some kinds => return params.zipWith (fun p kind => { p with kind }) kinds
  | none => return params

/-! ## The conclusion -/

/-- `∀` over `x` with the predicate `pred` of a range, `x ∈ T` with `T` a type read as `x : T`,
and `x ⊆ T` as `x : Set T`, decided when it elaborates (`elabQuantified`). -/
syntax (name := forallIn) "arta_forall% " ident binderPred ", " term : term

/-- `∃` over `x` with the predicate `pred` of a range, read as `arta_forall%` reads it. -/
syntax (name := existsIn) "arta_exists% " ident binderPred ", " term : term

open Elab Term in
/-- Elaborate `arta_forall%` and `arta_exists%`: over a type, `∀ x : T, q`; over a set or
with any other predicate, Lean's binder predicate, `∀ x ∈ S, q`. -/
@[term_elab forallIn, term_elab existsIn] def elabQuantified : TermElab := fun stx expected? => do
  let forall_ := stx.isOfKind ``forallIn
  let x : Ident := ⟨stx[1]⟩
  let pred : TSyntax `binderPred := ⟨stx[2]⟩
  let body : Term := ⟨stx[4]⟩
  let typed? ← match boundedBy? pred with
    | some (relation, set) =>
      if ← isType set then
        if relation == "∈" then pure (some set) else some <$> `($(mkIdent `Set) $set)
      else pure none
    | none => pure none
  let term ← match typed?, forall_ with
    | some type, true => `(∀ $x:ident : $type, $body)
    | some type, false => `(∃ $x:ident : $type, $body)
    | none, true => `(∀ $x:ident $pred:binderPred, $body)
    | none, false => `(∃ $x:ident $pred:binderPred, $body)
  withMacroExpansion stx term <| elabTerm term expected?

/-- `body` under the quantifier of each name of `bindings`, outermost first. -/
def quantify (forall_ : Bool) (bindings : Array Syntax) (body : Term) : MacroM Term := do
  let mut body := body
  for binding in bindings.reverse do
    let (names, stated?) := bindingParts binding
    for x in names.reverse do
      body ← match stated? with
        | none => if forall_ then `(∀ $x:ident, $body) else `(∃ $x:ident, $body)
        | some stated =>
          if stated.getKind == ``typeBinding then
            let type : Term := ⟨stated[1]⟩
            if forall_ then `(∀ $x:ident : $type, $body) else `(∃ $x:ident : $type, $body)
          else
            let pred : TSyntax `binderPred := ⟨stated[0]⟩
            if forall_ then `(arta_forall% $x $pred:binderPred, $body)
            else `(arta_exists% $x $pred:binderPred, $body)
  return body

/-- `body` under the quantifier of each name of the binding's `groups` (`ArtaReader.Binders`),
outermost first: as `quantify` for a statement's bindings, and a noun phrase's name `v` of `a basis
v of V` under `∀ v, N v → body` or `∃ v, N v ∧ body`, what the noun phrase says of it. -/
def quantifyGroups (forall_ : Bool) (groups : Array Binders.Group) (body : Term) : MacroM Term := do
  let mut body := body
  for g in groups.reverse do
    if let some msg := Binders.nounNumberError? g then Macro.throwErrorAt g.ref msg
    for x in g.names.reverse do
      body ← match g.domain with
        | .none => if forall_ then `(∀ $x:ident, $body) else `(∃ $x:ident, $body)
        | .type τ => if forall_ then `(∀ $x:ident : $τ, $body) else `(∃ $x:ident : $τ, $body)
        | .pred pred _ _ =>
          let pred : TSyntax `binderPred := ⟨pred⟩
          if forall_ then `(arta_forall% $x $pred:binderPred, $body)
          else `(arta_exists% $x $pred:binderPred, $body)
        | .noun .. =>
          let some said ← g.property x | Macro.throwErrorAt g.ref "a noun phrase says nothing"
          if forall_ then `(∀ $x:ident, $said → $body) else `(∃ $x:ident, $said ∧ $body)
  return body

/-- The formula of a statement `body`'s conclusion written without `Then` after a preamble, if it is
so written: after `Let` and `Suppose` sentences, the
conclusion says `Then q.`, as a textbook does. -/
def missingThen? (body : Syntax) : Option Syntax :=
  if body[1].isOfKind ``conventionConclusion then none else
  let opening := body[1][0]
  let hasThen := opening.getNumArgs == 2 && opening[0].isAtom && opening[0].getAtomVal == "Then"
  if body[0].getArgs.isEmpty || hasThen then none else some opening

/-- What is said of a conclusion written without `Then` after a preamble (`missingThen?`), the
formula quoted as the source writes it, with what to write, which the development tool writes in its
place. -/
def missingThenMessage (source : String) (formula : Syntax) : MessageData :=
  let written := match formula.getPos?, formula.getTailPos? with
    | some start, some stop => String.Pos.Raw.extract source start stop
    | _, _ => "q"
  -- A formula in words begins in lowercase after `Then`, `Then for all x ∈ S, p`.
  let opening := ["For ", "There ", "If ", "The "]
  let after := if opening.any (fun o => written.startsWith o) then
      written.decapitalize else written
  m!"`{written}` is no longer a form of ArtaReader after a preamble, a conclusion without `Then`: \
    write `Then {after}`"

/-- What is wrong with how the conclusion of the statement `body` opens, if anything, and where: a
statement never begins with `Then`, and after a preamble its conclusion always does (D5,
`missingThen?`), the convention clause too, `Then, under …, q.` -/
def openingProblem? (source : String) (body : Syntax) : Option (Syntax × MessageData) :=
  let preamble := !body[0].getArgs.isEmpty
  let conclusion := body[1]
  if conclusion.isOfKind ``conventionConclusion then
    -- The lead is `Then, under` or `Under`, each its alternative's node.
    let lead := conclusion[0]
    let first := if lead.isAtom then lead else lead[0]
    let opensWithThen := first.isAtom && first.getAtomVal == "Then"
    if !preamble && opensWithThen then
      some (first, m!"a statement never begins with `Then`: write `Under …, q`, or add a \
        preamble of `Let` and `Suppose` sentences")
    else if preamble && !opensWithThen then
      some (first, m!"after a preamble, the conclusion says `Then`: write `Then, under …, q`")
    else none
  else
  let opening := conclusion[0]
  if !preamble && opening.getNumArgs == 2 && opening[0].isAtom && opening[0].getAtomVal == "Then"
  then
    some (opening[0], m!"a statement never begins with `Then`: write the proposition alone, or \
      add a preamble of `Let` and `Suppose` sentences")
  else (missingThen? body).map fun formula => (formula, missingThenMessage source formula)

/-- The formula of a conclusion, without `Then` or the conventions it cites. -/
def conclusionBody (conclusion : Syntax) : Syntax :=
  if conclusion.isOfKind ``conventionConclusion then conclusion[3] else
  let body := conclusion[0]
  if body.getNumArgs == 2 && body[0].isAtom && body[0].getAtomVal == "Then" then body[1] else body

/-- The proposition a conclusion states: its formula, whose words the word formulas' own
elaborators read (`ArtaReader/WordFormulas.lean`). -/
def conclusionTerm (conclusion : Syntax) : MacroM Term :=
  return ⟨conclusionBody conclusion⟩

end Arta.Preamble
