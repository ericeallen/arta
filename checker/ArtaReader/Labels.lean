import ArtaReader.Numbering
import ArtaReader.Conditions
import ArtaReader.Sentence
import ArtaReader.IdentSlot

/-!
# Labels and label references (G4)

A label is the source's own name for an item of a labelled list: `(a)`, `(ii)`, `(closed under
addition)`. A statement declares its labels
(`ArtaReader/LabelledLists.lean`, recorded by `ArtaReader.Numbering`), and a proof refers to the items by
them:

- **as formulas**, wherever a proposition may stand (G3): `(a) holds`, `(a)–(c) hold`, `(a), (b),
  and (c) hold`, `(a) implies (b)`, `(a), (b), and (c) are equivalent`; the item's proposition, the
  conjunction of several, the implication or equivalence between them;
- **as citations**, `By (c)`, `By (a)–(c)`, `By (commutativity)` (a structure's axiom, as its field
  is named), `By 1.34(b)` (an item of another statement), and a label of words Lean can read, `By
  closed under addition`, by its words.

**What a label names.** A label's kind comes from its declaration, never from the shape of a goal
: a label the enclosing statement declares names that
statement's item; an undeclared label of one lowercase letter keeps the positional reading every
existing text has, `(a)` the first item of the conjunction or the list of conditions in scope
(`labelIndex`). Labels are read by position: the statement whose proof contains the label is the
one that declares it (`Numbering.labelledAround?`), so the elaborator, the validator, the
certificate's translator and its tokenizer resolve a label alike, from the syntax and the
environment alone.

**The items.** A label names an item in context: of the conditions of a goal that they are
equivalent (`ArtaReader.Conditions`), as before, or of the statement's labelled list, as its proof
states it. The theorem's own statement is a local of its proof while the proof is elaborated (Lean
adds it, for recursion, as an auxiliary declaration), applied to the theorem's parameters
(`statementItemsHere?`); the validator and the certificate read it from the theorem's type
(`scope`).

**Reading.** `(a) holds` is Lean's application of the parenthesized `a` to `holds`, and `(a)–(c)`
does not lex: the en dash is no token. So one term parser, filed
under `(`, reads a label formula after a check of the raw text that fails at once for any other
parenthesis (`labelFormula`), and reads the dash as written, declaring no token.
-/

namespace Arta

open Lean Parser PrettyPrinter

/-! ## Label words -/

/-- Whether `c` continues a word of a label: letters, digits, `_`, `'`, letter-like and subscript
characters, and `-`, as in `(add-two)`. -/
def isLabelChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || isLetterLike c || isSubScriptAlnum c || c == '-'

/-- Read a word of a label as written. A label's words are free words, so a word Lean or a library
reserves, as `over` in `(distributivity over scalars)`, is read as one. -/
def labelWordFn : ParserFn :=
  rawFn (takeWhile1Fn isLabelChar "a word of a label") (trailingWs := true)

/-- A word of a label (`labelWordFn`). -/
def labelWord : Parser :=
  { fn := labelWordFn, info := { firstTokens := .tokens ["ident"] } }

/-- A word prints as its atom does. -/
@[combinator_formatter labelWord] def labelWord.formatter : Formatter :=
  Formatter.visitAtom Name.anonymous
/-- A word parenthesizes as an atom does. -/
@[combinator_parenthesizer labelWord] def labelWord.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken

attribute [run_parser_attribute_hooks] labelWord

/-- Read a label's words: one, as an identifier, so that a label of one word has the shape it
always had, `(a)`; several, as a node of their atoms, `Arta.labelWords`. -/
partial def labelBodyFn : ParserFn := fun c s =>
  let iniSz := s.stackSize
  let rec loop (s : ParserState) (n : Nat) : ParserState × Nat :=
    if c.atEnd s.pos || !isLabelChar (String.Pos.Raw.get c.inputString s.pos) then (s, n) else
    let s' := labelWordFn c s
    if s'.hasError then (s', n) else loop s' (n + 1)
  let (s, n) := loop s 0
  if s.hasError then s
  else if n == 0 then s.mkError "a label"
  else if n == 1 then
    match s.stxStack.back with
    | .atom info word =>
      s.popSyntax.pushSyntax (.ident info word.toRawSubstring (Name.mkSimple word) [])
    | _ => s
  else s.mkNode `Arta.labelWords iniSz

/-- A label's words (`labelBodyFn`). -/
def labelBody : Parser :=
  { fn := labelBodyFn, info := { firstTokens := .tokens ["ident"] } }

open Syntax.MonadTraverser in
/-- A label's words print as an identifier, or as their atoms. -/
@[combinator_formatter labelBody] def labelBody.formatter : Formatter := do
  let stx ← getCur
  if stx.isIdent then Formatter.identNoAntiquot.formatter
  else
    let n := stx.getNumArgs
    Formatter.visitArgs do for _ in [0:n] do Formatter.visitAtom Name.anonymous

open Syntax.MonadTraverser in
/-- A label's words parenthesize as an identifier, or as atoms. -/
@[combinator_parenthesizer labelBody] def labelBody.parenthesizer : Parenthesizer := do
  let stx ← getCur
  if stx.isIdent then Parenthesizer.identNoAntiquot.parenthesizer
  else
    let n := stx.getNumArgs
    Parenthesizer.visitArgs do for _ in [0:n] do Parenthesizer.visitToken

/-- A label, `(a)`, `(closed under addition)`: its words in parentheses. -/
syntax label := "(" labelBody ")"

/-- The en dash of a range, `(a)–(c)`, read as written: Lean has no such token. -/
def enDashFn : ParserFn :=
  rawFn (satisfyFn (· == '–') "an en dash, `–`") (trailingWs := true)

/-- The en dash of a range (`enDashFn`). -/
def enDash : Parser := { fn := enDashFn }

/-- The dash prints as its atom does. -/
@[combinator_formatter enDash] def enDash.formatter : Formatter :=
  Formatter.visitAtom Name.anonymous
/-- The dash parenthesizes as an atom does. -/
@[combinator_parenthesizer enDash] def enDash.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken

attribute [run_parser_attribute_hooks] enDash

/-- A reference to one item, `(c)`, or to a range of them, `(a)–(c)`. -/
syntax labelRef := label (enDash label)?

/-- References to items, as prose lists them: `(a)`, `(a) and (b)`, `(a), (b), and (c)`, any of
them a range. -/
syntax labelRefs := labelRef (atomic(", " labelRef))* (",")? (&"and" labelRef)?

/-- The label formulas, read in a formula by `labelFormula`. -/
declare_syntax_cat arta_label_formula (behavior := both)

/-- `(a) holds`, `(a)–(c) hold`, `(a), (b), and (c) hold`: the items' propositions, their
conjunction for several. -/
syntax (name := labelHolds) labelRefs (&"holds" <|> &"hold") : arta_label_formula

/-- `(a) implies (b)`: the implication between two items; within the implication a proof opened
from (a), the claim of (b) (`ArtaReader.Claims`). -/
syntax (name := labelImplies) label &"implies" label : arta_label_formula

/-- `(a) and (b) are equivalent`, `(b), (c), and (d) are equivalent`: that the items are. -/
syntax (name := labelEquivalent) labelRefs &"are" &"equivalent" : arta_label_formula

/-- The kinds of the label formulas. -/
def labelFormulaKinds : List SyntaxNodeKind :=
  [`Arta.labelHolds, `Arta.labelImplies, `Arta.labelEquivalent]

/-- Whether `stx` is a label formula (`labelFormula`). -/
def isLabelFormula (stx : Syntax) : Bool :=
  labelFormulaKinds.contains stx.getKind

/-! ## Reading a label formula as a term -/

/-- Whether the raw text at `pos` is a label, `(words)`, followed by what can follow a label in a
label formula: `holds`, `hold`, `implies`, `and`, `are`, a comma or an en dash. A check of
characters only, so that any other parenthesis costs a few comparisons. -/
def labelFormulaAhead (c : ParserContext) (pos : String.Pos.Raw) : Bool := Id.run do
  let input := c.inputString
  let get (p : String.Pos.Raw) : Char := String.Pos.Raw.get input p
  let next (p : String.Pos.Raw) : String.Pos.Raw := String.Pos.Raw.next input p
  if c.atEnd pos || get pos != '(' then return false
  let mut p := next pos
  let mut words := 0
  let mut fuel := 400
  -- The words, separated by spaces, then `)`.
  while fuel > 0 do
    fuel := fuel - 1
    while !c.atEnd p && get p == ' ' do p := next p
    if c.atEnd p then return false
    if get p == ')' then break
    unless isLabelChar (get p) do return false
    while !c.atEnd p && isLabelChar (get p) do p := next p
    words := words + 1
  if words == 0 || c.atEnd p then return false
  p := next p
  while !c.atEnd p && (get p).isWhitespace do p := next p
  if c.atEnd p then return false
  if get p == ',' || get p == '–' then return true
  let start := p
  while !c.atEnd p && isLabelChar (get p) do p := next p
  let word := String.Pos.Raw.extract input start p
  return ["holds", "hold", "implies", "and", "are"].contains word

/-- Read a label formula at `s.pos` (see the module's description): none, having read nothing,
unless its raw text says one begins there (`labelFormulaAhead`); then a form of
`arta_label_formula`, an implication, an equivalence, or what holds. -/
def labelFormulaFn : ParserFn := fun c s =>
  if !labelFormulaAhead c s.pos then s.mkError "a label formula" else
  let iniSz := s.stackSize
  let iniPos := s.pos
  let r := (categoryParser `arta_label_formula 0).fn c s
  if r.hasError then (r.restore iniSz iniPos).mkError "a label formula"
  else setLhsPrecFn maxPrec c r

/-- A label formula, as a term (`labelFormulaFn`), filed under `(`. -/
def labelFormula : Parser where
  fn := labelFormulaFn
  info := { firstTokens := .tokens ["("] }

/-- A label formula prints as its form does. -/
@[combinator_formatter labelFormula] def labelFormula.formatter : Formatter :=
  Formatter.categoryParser.formatter `arta_label_formula

/-- A label formula parenthesizes as its form does. -/
@[combinator_parenthesizer labelFormula] def labelFormula.parenthesizer : Parenthesizer :=
  Parenthesizer.categoryParser.parenthesizer `arta_label_formula 0

attribute [term_parser] labelFormula

/-! ## Labels cited -/

/-- A label cited, an item of the statement being proved or a structure's axiom: `(c)`,
`(commutativity)`, a range `(a)–(c)`. Tried before a cited term, so that `(c)` is the label, not
the parenthesized name `c`; a term that reads further, `(h x).symm`, is the term. -/
syntax (name := labelCited) (priority := high) Arta.labelRef : arta_cited

/-- Read a named result only when it declares labelled items, leaving other names to the
ordinary citation parser. -/
def labelledResultName : Parser where
  fn := fun c s =>
    let parsed := identFn c s
    if parsed.hasError then parsed else
    let name := parsed.stxStack.back.getId
    let candidates := ResolveName.resolveGlobalName c.env c.options c.currNamespace c.openDecls name
    if candidates.any (fun (decl, fields) =>
        fields.isEmpty && (Numbering.labelledStatement? c.env decl).isSome) then parsed
    else s.mkError "the name of a result declaring labelled items"
  info := { firstTokens := .tokens ["ident"] }

@[combinator_formatter labelledResultName] def labelledResultName.formatter : Formatter :=
  Formatter.identNoAntiquot.formatter

@[combinator_parenthesizer labelledResultName] def labelledResultName.parenthesizer : Parenthesizer :=
  Parenthesizer.identNoAntiquot.parenthesizer

attribute [run_parser_attribute_hooks] labelledResultName

/-- An item of an earlier labelled statement. Ordinary applications such as `h (x)` retain
their term reading when `h` declares no labelled items. -/
syntax (name := crossCited) (priority := high) (scientific <|> labelledResultName)
  noWs Arta.label : arta_cited

namespace Labels

open Meta Elab Term

/-! ## Reading labels from syntax -/

/-- The words of a label, `(a)`, `(closed under addition)`. -/
def words (label : Syntax) : List String := Numbering.labelWordsOf label

/-- How a label is written, for messages. -/
def spelling (label : Syntax) : String := Numbering.labelSpelling (words label)

/-- The nodes of kind `kind` in `stx`, in order, not looking inside one. -/
partial def nodesOf (kind : SyntaxNodeKind) (stx : Syntax) : Array Syntax :=
  if stx.getKind == kind then #[stx] else stx.getArgs.flatMap (nodesOf kind)

/-- The labels of a reference, `(c)` one, `(a)–(c)` its two ends. -/
def refEnds (ref : Syntax) : Syntax × Option Syntax :=
  let labels := nodesOf `Arta.label ref
  (labels[0]!, labels[1]?)

/-- The references of a list of them (`labelRefs`), in order. -/
def refsOf (refs : Syntax) : Array Syntax := nodesOf `Arta.labelRef refs

/-- A label formula's shape. -/
inductive Shape where
  /-- What holds, by its references. -/
  | holds (refs : Array Syntax)
  /-- An implication between two labels. -/
  | implies (a b : Syntax)
  /-- That the items the references name are equivalent. -/
  | equivalent (refs : Array Syntax)

/-- The shape of a label formula. -/
def shape? (stx : Syntax) : Option Shape :=
  match stx.getKind with
  | `Arta.labelHolds => some (.holds (refsOf stx[0]))
  | `Arta.labelImplies => some (.implies stx[0] stx[2])
  | `Arta.labelEquivalent => some (.equivalent (refsOf stx[0]))
  | _ => none

/-- The shape a claim about conditions had before label formulas were terms, and which the
certificate reads with implicit conditions: `(a) holds`, `(a) implies (b)`, `(a), (b), and (c) are
equivalent`, each label a single item. Any other label formula, `(a)–(c) hold`, is a formula. -/
def conditionClaim? (stx : Syntax) : Option Shape :=
  match shape? stx with
  | some (.holds refs) =>
    if refs.size == 1 && (refEnds refs[0]!).2.isNone then some (.holds refs) else none
  | some (.equivalent refs) =>
    if refs.all (refEnds · |>.2.isNone) then some (.equivalent refs) else none
  | other => other

/-! ## What a label names -/

/-- The letter of item `index`, as the core and the positional reading name it, `(a)` the first. -/
def letter (index : Nat) : Char := Numbering.itemLetter index

/-- The index of the item a label names (`Numbering.labelIndexIn`): `label` is the label or its
words (`(a)`'s identifier). -/
def indexIn (env : Environment) (label : Syntax) (count? : Option Nat := none) :
    Except String Nat :=
  Numbering.labelIndexIn env label count?

/-- The index of the item `label` names among `count` (`indexIn`), or the error, at the label. -/
def labelIndex (label : Syntax) (count : Nat) : CoreM Nat := do
  match indexIn (← getEnv) label count with
  | .ok i => return i
  | .error why => throwErrorAt label why

/-- The letter the core gives the item a label names: its declared index's, or its own
(`indexIn`); `body` as for `indexIn`. -/
def letterIn (env : Environment) (body : Syntax) : Except String Char :=
  letter <$> indexIn env body

/-- The letter the core gives the item `label` names (`letterIn`), or the error, at the label. -/
def labelLetter (label : Syntax) : CoreM Char := do
  match letterIn (← getEnv) label with
  | .ok c => return c
  | .error why => throwErrorAt label why

/-- Whether the enclosing statement declares a label, given its words (`(a)`'s identifier) or the
label. -/
def declared (env : Environment) (label : Syntax) : Bool := Numbering.labelDeclared env label

/-- The indices a reference names among `count`: one, or a range's, from its first to its last. -/
def refIndices (ref : Syntax) (count : Nat) : CoreM (Array Nat) := do
  let (first, last?) := refEnds ref
  let a ← labelIndex first count
  match last? with
  | none => return #[a]
  | some last =>
    let b ← labelIndex last count
    unless a < b do
      throwErrorAt ref m!"a range of items runs from an earlier label to a later one, but \
        {spelling first} is not before {spelling last}"
    return (List.range (b - a + 1)).toArray.map (a + ·)

/-! ## The items in scope -/

/-- The items of a statement's labelled list, its conclusion `conclusion` at `site`, of `count`
items: a conjunction's, right-nested, its last item whole; a list's elements. -/
def listItems (site : Numbering.ListSite) (count : Nat) (conclusion : Expr) :
    MetaM (Option (Array Expr)) := do
  let conclusion := (← instantiateMVars conclusion).consumeMData
  let rec conjuncts (e : Expr) : Nat → Option (Array Expr)
    | 0 => some #[]
    | 1 => some #[e]
    | n + 1 => match e.consumeMData.and? with
      | some (a, b) => (conjuncts b n).map (#[a] ++ ·)
      | none => none
  match site with
  | .conjunction => return conjuncts conclusion count
  | .iffRight => return conclusion.iff?.bind fun (_, rhs) => conjuncts rhs count
  | .equivalent =>
    unless conclusion.isAppOfArity ``Arta.Equivalent 1 do return none
    return ← Conditions.listElements? conclusion.appArg!

/-- The items of the labelled list of the statement whose proof is being elaborated, as the proof
states them: the theorem's statement, the auxiliary local Lean makes of it, applied to the
locals that follow it, its parameters (P6). None outside such a proof. -/
def statementItemsHere? (ref : Syntax) : MetaM (Option (Array Expr)) := do
  let some s := Numbering.labelledAround? (← getEnv) ref | return none
  let lctx ← getLCtx
  let decls := lctx.decls.toArray.filterMap id
  let some i := decls.findIdx? fun d => d.isAuxDecl && lctx.auxDeclToFullName.get? d.fvarId == some s.decl
    | return none
  -- A labelled conclusion is no `∀`: every binder of the statement is one of its parameters.
  let type := decls[i]!.type
  let count := type.getForallBinderNames.length
  let params := (decls.extract (i + 1) decls.size).filter (!·.isAuxDecl) |>.extract 0 count
  unless params.size == count do return none
  let conclusion ← instantiateForall type (params.map (·.toExpr))
  listItems s.site s.labels.size conclusion

/-- What labels name where a formula is elaborated, set by whatever elaborates it: the
elaborator's sentence (`Arta.withSentenceGoal`) gives the goals of the proof, from which the
conditions in scope are found as `Conditions` finds them; the validator and the certificate give
the conditions and the statement's items they track. -/
structure Scope where
  /-- The goals of the block being elaborated, the main one first. -/
  goals : List MVarId := []
  /-- The goals open outside it, where an implication between conditions may wait. -/
  outside : List MVarId := []
  /-- The conditions in scope, where the caller knows them. -/
  conditions? : Option (Array Expr) := none
  /-- The items of the statement's labelled list, where the caller knows them. -/
  statement? : Option (Array Expr) := none
  deriving Inhabited

/-- What labels name here (`Scope`), local to the proof. -/
initialize scopeRef : ProofLocal Scope ← ProofLocal.register {}

/-- `k` with `scope` what labels name. -/
def withScope {α : Type} {m : Type → Type} [Monad m] [MonadEnv m] [MonadFinally m]
    (scope : Scope) (k : m α) : m α := do
  let saved ← scopeRef.get
  scopeRef.set scope
  try k finally scopeRef.set saved

/-- The conditions of a goal among `goals` or `outside` that they are equivalent: of the goal an
open implication returns to, else of a goal of the block, as `Claims.conditionsOfProof` finds
them. -/
def conditionsAmong (goals outside : List MVarId) : MetaM (Option (Array Expr)) := do
  let unsolved ← goals.filterM fun g => return !(← g.isAssigned)
  for goal in unsolved.drop 1 ++ outside do
    if (Conditions.resumesFrom? (← goal.getTag)).isSome then
      if let some (_, conditions) ← Conditions.conditionsOf? (← goal.getType) then
        return some conditions
      break
  for goal in goals do
    if let some (_, conditions) ← Conditions.conditionsOf? (← goal.getType) then
      return some conditions
  return none

/-- The items labels name at `ref`: the conditions in scope, else the statement's labelled list. -/
def itemsAt (ref : Syntax) : MetaM (Array Expr) := do
  let scope ← scopeRef.get
  if let some conditions := scope.conditions? then return conditions
  if let some conditions ← conditionsAmong scope.goals scope.outside then return conditions
  if let some items := scope.statement? then return items
  if let some items ← statementItemsHere? ref then return items
  throwErrorAt ref "the text refers to labeled conditions, but the result is not that \
    conditions are equivalent, and the statement labels no items"

/-- The conjunction of `props`, right-nested, `True` for none. -/
def conjunction (props : Array Expr) : Expr :=
  if props.isEmpty then mkConst ``True
  else props.pop.foldr (fun p rest => mkAnd p rest) props.back!

/-- The propositions the references `refs` name among `items`, in order. -/
def propsOf (items : Array Expr) (refs : Array Syntax) : CoreM (Array Expr) := do
  let mut out := #[]
  for ref in refs do
    for i in ← refIndices ref items.size do out := out.push items[i]!
  return out

/-- The proposition a label formula states (`Shape`), its items those of the scope. -/
def formulaProp (stx : Syntax) (items : Array Expr) : MetaM Expr := do
  match shape? stx with
  | some (.holds refs) => return conjunction (← propsOf items refs)
  | some (.implies a b) =>
    mkArrow items[← labelIndex a items.size]! items[← labelIndex b items.size]!
  | some (.equivalent refs) =>
    let props ← propsOf items refs
    if props.size == 2 then return mkIff props[0]! props[1]!
    return mkApp (mkConst ``Arta.Equivalent) (← mkListLit (mkSort Level.zero) props.toList)
  | none => throwErrorAt stx "this is no label formula"

/-- The statement a claim about labeled conditions makes, `conditions` the items in scope: what a
label formula states (`formulaProp`), except that within the implication open from (a), where (a)
is supposed, `(a) implies (b)` states (b) itself; and, for an implication, its two items. -/
def labelStatement (stx : Syntax) (conditions : Array Expr) (openFrom : Option Nat) :
    MetaM (Expr × Option (Nat × Nat)) := do
  match shape? stx with
  | some (.implies a b) =>
    let i ← labelIndex a conditions.size
    let j ← labelIndex b conditions.size
    if openFrom == some i then return (conditions[j]!, some (i, j))
    return (← mkArrow conditions[i]! conditions[j]!, some (i, j))
  | _ => return (← formulaProp stx conditions, none)

/-- The implications that a chain of `labels`, `(a) ⇒ (b) ⇒ …`, states and no fact among the
`implications` in scope gives, each with the label of its conclusion: what `We have shown that`
says has been shown and has not. -/
def unshown (labels : Array Syntax) (conditions : Array Expr) :
    MetaM (Array (Syntax × Nat × Nat)) := do
  let indices ← labels.mapM (labelIndex · conditions.size)
  let edges ← Conditions.implications conditions
  let mut missing := #[]
  for i in [:indices.size - 1] do
    let (a, b) := (indices[i]!, indices[i + 1]!)
    unless edges.any fun (x, y, _) => x == a && y == b do
      missing := missing.push (labels[i + 1]!, a, b)
  return missing

/-- What is said of an implication `(a) ⇒ (b)` that a text says is shown and no fact states. -/
def unshownMessage (a b : Nat) : MessageData :=
  m!"the text says ({letter a}) ⇒ ({letter b}) has been shown, but no fact states it"

/-- A label formula: the proposition it states of the items in scope (`formulaProp`). -/
@[term_elab Arta.labelHolds, term_elab Arta.labelImplies, term_elab Arta.labelEquivalent]
def elabLabelFormula : TermElab := fun stx _ => do
  formulaProp stx (← itemsAt stx)

/-! ## The fact a label cites -/

/-- A proof of `p` among the facts of the context, or a conjunct of one: the fact, or its
projection. -/
partial def factFor? (p : Expr) : MetaM (Option Expr) := do
  let rec conjunct (proof type : Expr) (fuel : Nat) : MetaM (Option Expr) := do
    if ← withNewMCtxDepth (isDefEq type p) then return some proof
    if fuel == 0 then return none
    match (← whnfR type).and? with
    | some (a, b) =>
      if let some found ← conjunct (mkApp3 (mkConst ``And.left) a b proof) a (fuel - 1) then
        return some found
      conjunct (mkApp3 (mkConst ``And.right) a b proof) b (fuel - 1)
    | none => return none
  -- The earliest fact first: a supposition of the items, before what the proof derived from it.
  for decl in (← getLCtx).decls.toArray.filterMap id do
    if decl.isImplementationDetail then continue
    unless ← isProp decl.type do continue
    if let some found ← conjunct decl.toExpr (← instantiateMVars decl.type) 8 then
      return some found
  return none

/-- The latest fact stating every item of `items`, their conjunction, as a supposition of the
whole list does: the projection of item `index` from it. -/
def fromWholeList? (items : Array Expr) (index : Nat) : MetaM (Option Expr) := do
  if items.size < 2 then return none
  let whole := conjunction items
  -- The facts stating the whole list, latest first; a supposition named by the text,
  -- `, and call this h`, before its `this`, whatever order the context has them in.
  let mut stating := #[]
  for decl in (← getLCtx).decls.toArray.filterMap id |>.reverse do
    if decl.isImplementationDetail then continue
    if ← withNewMCtxDepth (isDefEq (← instantiateMVars decl.type) whole) then
      stating := stating.push decl
  let named := stating.filter (·.userName.eraseMacroScopes != `this)
  for decl in (named ++ stating).extract 0 1 do
    -- Item `index` of a right-nested conjunction of `items.size` items.
    let mut proof := decl.toExpr
    let mut rest := items
    for _ in [0:index] do
      proof := mkApp3 (mkConst ``And.right) rest[0]! (conjunction (rest.extract 1 rest.size)) proof
      rest := rest.extract 1 rest.size
    if rest.size ≥ 2 then
      proof := mkApp3 (mkConst ``And.left) rest[0]! (conjunction (rest.extract 1 rest.size)) proof
    return some proof
  return none

/-- The fact item `index` is, labelled `label`: the part a proof by parts proved under it,
`part_x`; the item's projection from the latest fact stating the whole list, as a supposition of
it does (`fromWholeList?`); or else the earliest fact in context stating the item, or a conjunct of
one. -/
def itemFact (label : Syntax) (index : Nat) (items : Array Expr) : MetaM Expr := do
  if let some decl := (← getLCtx).findFromUserName? (.mkSimple s!"part_{letter index}") then
    return decl.toExpr
  let some p := items[index]? | throwErrorAt label m!"there is no item {spelling label} here"
  if let some proof ← fromWholeList? items index then return proof
  match ← factFor? p with
  | some proof => return proof
  | none => throwErrorAt label m!"{spelling label} is cited, but no fact here states it:{indentExpr p}"

/-- The fact a single label cited names, as a term (see `Numbering.labelCitation?`): the fact of
the statement's item it labels; an earlier part, `part_a`; the name written in parentheses, `(hx)`;
or a structure's axiom, as its projection, the constant alone, which a proof that uses it uses. -/
def labelFact (label : Syntax) : TermElabM Expr := do
  let env ← getEnv
  let ws := words label
  if declared env label then
    let items ← itemsAt label
    return ← itemFact label (← labelIndex label items.size) items
  if let [w] := ws then
    if w.length == 1 && w.front.isLower then
      if let some decl := (← getLCtx).findFromUserName? (.mkSimple s!"part_{w}") then
        return decl.toExpr
    if ← Numbering.namesSomething (.mkSimple w) then
      return ← elabTerm (mkIdentFrom label (.mkSimple w)) none
  -- An application in parentheses, `(h x)`, whose head names something.
  if let some app ← Numbering.wordsApplication? label ws then return ← elabTerm app none
  if let some proj ← Numbering.axiomCited? label ws then
    return mkConst proj ((← getConstInfo proj).levelParams.map mkLevelParam)
  throwErrorAt label m!"no item of the statement and no axiom of a structure in scope is labelled \
    {spelling label}"

/-- A label cited, `By (c)`, `By (a)–(c)`, as a term: the fact each label it names is
(`labelFact`), their conjunction's proof for a range. -/
@[term_elab labelCited] def elabLabelCited : TermElab := fun stx _ => do
  let members ← match Numbering.rangeMembers (← getEnv) stx with
    | .ok members => pure members
    | .error why => throwErrorAt stx why
  let facts ← members.mapM fun m => labelFact m[0][0]
  let some last := facts.back? | throwErrorAt stx "a label names an item"
  facts.pop.foldrM (init := last) fun fact rest => mkAppM ``And.intro #[fact, rest]

end Labels

end Arta
