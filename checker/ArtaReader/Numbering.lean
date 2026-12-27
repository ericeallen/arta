import ArtaReader.DeclarationNames

/-!
# Numbered results

A textbook cites its results by number: "by 3.21", "(by 2.37)". A book gives each result
the reference its source cites it by, `ref` after LaTeX's `\ref`, where the
result is declared, on a line of its own after the docstring and directly
above the declaration, `@[ref 3.21]` above `theorem fundamental_theorem …`,
or, for a result it takes from the library, `attribute [ref 3.10] map_zero`. The number
belongs to the book: it is recorded in the namespace where it is given, the book's, and
holds wherever that namespace is open. There, a citation may be a number, `By 3.21, q` or
`q using 3.21`, and it means the result so numbered.

A definition carries its own number, `@[ref 5.52]` on the definition, and a citation of it
expands to its equations: a justification uses `By 5.52` when it uses the definition or any of
its equations, Lean's (`getEqnsFor?`) or those ArtaReader generated (`generatedEquations`).
-/

namespace Arta.Numbering

open Lean Meta Elab Parser

/-- A source part is a lowercase letter or a lowercase Roman numeral. -/
def isPart (s : String) : Bool :=
  (s.length == 1 && s.front ≥ 'a' && s.front ≤ 'z') ||
    (!s.isEmpty && s.all (fun (c : Char) => "ivxlcdm".contains c))

/-- The identifier of a numbered part, with its source spelling checked while parsing. -/
def partName : Parser.Parser where
  fn := fun c s =>
    let parsed := Parser.identFn c s
    if parsed.hasError then parsed
    else
      let spelling := match parsed.stxStack.back with
        | .ident _ raw _ _ => raw.toString
        | _ => ""
      if isPart spelling then parsed
      else parsed.mkError "a numbered part is a lowercase letter or Roman numeral, as (b) or (ii)"
  info := { firstTokens := .tokens ["ident"] }

@[combinator_formatter partName] def partName.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.identNoAntiquot.formatter

@[combinator_parenthesizer partName] def partName.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.identNoAntiquot.parenthesizer

attribute [run_parser_attribute_hooks] partName

/-- A part of a numbered source item. -/
def numberPart := leading_parser
  "(" >> checkNoWsBefore "write the part without spaces, as (b) or (ii)" >> partName >>
  checkNoWsBefore "write the part without spaces, as (b) or (ii)" >> ")"

/-- Read the part before reporting a violated `noWs`, so an optional suffix cannot discard the
advice and instead report an unexpected parenthesis where the declaration's name belongs. -/
def attachedPart : Parser := withFn (fun p c s =>
  let parsed := p c s
  let advice := "attach the part to the number, as 8.17(b), with no space"
  if parsed.hasError || !(checkNoWsBeforeFn advice c s).hasError then parsed
  else parsed.mkError advice) numberPart

/-- A book's number, optionally followed immediately by its part. -/
def bookNumber := leading_parser
  scientificLit >> optional attachedPart

/-- The complete spelling of a book number, retaining its part. -/
def numberText? (stx : Syntax) : Option String := do
  if stx.getKind != ``bookNumber then return ← stx.isLit? scientificLitKind
  let number ← stx[0].isLit? scientificLitKind
  return match stx[1].getOptional? with
    | some part => s!"{number}({part[1].getId.eraseMacroScopes})"
    | none => number

/-- A result's number in a book. -/
structure Entry where
  number : String
  name : Name
  deriving Inhabited

/-- The results in scope by their numbers: several where two chapters, or two books, give one number. -/
initialize extension : SimpleScopedEnvExtension Entry (Std.HashMap String (Array Name)) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun numbers entry => numbers.alter entry.number fun names? =>
      let names := names?.getD #[]
      some (if names.contains entry.name then names else names.push entry.name)
    initial := {}
  }

/-- The results in scope that are numbered `number`. -/
def numbered (env : Environment) (number : String) : Array Name :=
  (extension.getState env).getD number #[]

/-- `@[ref 3.21]`: the book whose namespace this is cites the result as 3.21. -/
syntax (name := ref) &"ref" bookNumber : attr

/-- The reference number written in a `@[ref ...]` attribute node. -/
def refAttrNumber? (stx : Syntax) : Option String :=
  if stx.isOfKind ``ref && stx.getNumArgs ≥ 2 then numberText? stx[1] else none

initialize registerBuiltinAttribute {
  name := `ref
  descr := "the reference the book whose namespace this is cites a result by"
  add := fun decl stx _ => do
    let some number := refAttrNumber? stx
      | throwErrorAt stx "a result's reference is written as the book writes it, such as 3.21"
    if (← getCurrNamespace).isAnonymous then
      throwError "give a result its reference in the book's namespace"
    if let some other := (numbered (← getEnv) number).find? (· != decl) then
      throwError "{number} already refers to `{.ofConstName other}`"
    -- The number belongs to the book, whatever the attribute's kind.
    extension.add { number, name := decl } .scoped
}

/-! ## A definition's generated equations

A definition is cited by its number or its name, and a justification uses the citation when it
uses the definition or one of its equations (`Arta.definitionEquationsFor`). Lean's own
equation lemmas are found by `getEqnsFor?`; the equations ArtaReader generates beside a definition
that Lean's equations do not state usefully, as `f_spec` and `f_unique` for a definition
characterised by a property (`ArtaReader.Definitions`), are recorded here, so that the citation of
the definition expands to them too. -/

/-- The equations ArtaReader generated for each definition. -/
initialize generatedEquationsExtension :
    SimplePersistentEnvExtension (Name × Array Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun equations (definition, generated) => equations.insert definition generated
    addImportedFn := fun modules => modules.foldl (init := {}) fun equations entries =>
      entries.foldl (init := equations) fun equations (definition, generated) =>
        equations.insert definition generated }

/-- Record `equations` as equations ArtaReader generated for `definition`. -/
def addGeneratedEquations {m : Type → Type} [Monad m] [MonadEnv m] (definition : Name)
    (equations : Array Name) : m Unit :=
  modifyEnv (generatedEquationsExtension.addEntry · (definition, equations))

/-- The equations ArtaReader generated for `definition`, if any. -/
def generatedEquations (env : Environment) (definition : Name) : Array Name :=
  ((generatedEquationsExtension.getState env).find? definition).getD #[]

/-- The result a book in scope numbers `number`. Where two have the number, it says neither: the
text names the one it means. -/
def resolve? (number : String) : CoreM (Option Name) := do
  match numbered (← getEnv) number with
  | #[] => return none
  | #[name] => return some name
  | names =>
    throwError "{number} is the number of {names.size} results here: \
      {MessageData.joinSep (names.toList.map fun name => m!"`{privateToUserName name}`") ", "}. Cite the one \
      meant by its name, or open only its chapter"

/-! ## Labels a statement declares (G4)

A statement may state a labelled list of conditions (`ArtaReader/LabelledLists.lean`):

    Then U is a subspace of V iff (a) 0 ∈ U, (b) …, and (c) ….
    Then the following are equivalent: (a) T is diagonalizable; (b) …; (c) ….

Its labels are recorded here, beside the book's numbers, as metadata of the declaration: which
label names which item, and where the list stands in the conclusion. A proof of the statement, and
a later proof citing it (`By 1.34(b)`), resolve a label through this record, so that a label's
kind comes from its declaration, never from the shape of a goal. A label is its words, `(a)` the one word `a`, `(closed under addition)` three. -/

/-- Where a statement's labelled list stands in its conclusion. -/
inductive ListSite where
  /-- The conclusion is the list, the conjunction of its items: `Then (a) p, and (b) q.`, also
  `Then the following hold: (a) p; (b) q.` -/
  | conjunction
  /-- `Then the following are equivalent: (a) p; (b) q.`: `Arta.Equivalent [p, q]`. -/
  | equivalent
  /-- `Then P iff (a) p, and (b) q.`: `P ↔ p ∧ q`, the list on the right. -/
  | iffRight
  deriving Inhabited, BEq, Repr

/-- What a statement's labelled list declares: the declaration, each item's label (its words), in
order, where the list stands, and how many parameters the statement's preamble gives the theorem,
before its conclusion. For a statement of the module being elaborated, the source range of its
proof, by byte position, where its labels are read. -/
structure LabelledStatement where
  decl : Name
  labels : Array (List String)
  site : ListSite
  parameters : Nat
  proofStart : Nat := 0
  proofStop : Nat := 0
  deriving Inhabited, Repr

/-- The index of the item labelled `words`, if the statement declares that label. -/
def LabelledStatement.indexOf? (s : LabelledStatement) (words : List String) : Option Nat :=
  s.labels.findIdx? (· == words)

/-- How a label is written, `(closed under addition)`. -/
def labelSpelling (words : List String) : String := s!"({" ".intercalate words})"

/-- The labelled statements: every one, by declaration, and those of the module being elaborated,
whose proofs are read here, in order. -/
structure LabelledStatements where
  byDecl : NameMap LabelledStatement := {}
  here : Array LabelledStatement := #[]
  deriving Inhabited

/-- The statements' labels, recorded as each is declared. -/
initialize labelledExtension :
    SimplePersistentEnvExtension LabelledStatement LabelledStatements ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s entry =>
      { byDecl := s.byDecl.insert entry.decl entry, here := s.here.push entry }
    addImportedFn := fun modules => modules.foldl (init := {}) fun s entries =>
      entries.foldl (init := s) fun s entry => { s with byDecl := s.byDecl.insert entry.decl entry } }

/-- Record what a statement's labelled list declares. -/
def addLabelledStatement {m : Type → Type} [Monad m] [MonadEnv m] (entry : LabelledStatement) :
    m Unit :=
  modifyEnv (labelledExtension.addEntry · entry)

/-- What the statement `decl` declares, if it states a labelled list. -/
def labelledStatement? (env : Environment) (decl : Name) : Option LabelledStatement :=
  (labelledExtension.getState env).byDecl.find? decl

/-- The labelled statement of this module whose proof contains the byte position `pos`, if any:
the labels a label written there may name. -/
def labelledAt? (env : Environment) (pos : Nat) : Option LabelledStatement :=
  (labelledExtension.getState env).here.findRev? fun s => s.proofStart ≤ pos && pos < s.proofStop

/-- The labelled statement whose proof contains `stx`, if any. -/
def labelledAround? (env : Environment) (stx : Syntax) : Option LabelledStatement := do
  let pos ← stx.getPos? (canonicalOnly := false)
  labelledAt? env pos.byteIdx

/-! ### Word labels Lean cannot read as a term

A label whose words Lean's term grammar can read, `closed under addition`, is cited by its words
as the application they parse to, recognized where the citation is elaborated. A label with a word
Lean reserves, `distributivity over scalars`, cannot be read so: it is recorded here once declared,
so that the identifier slot's reader reads it as one label (`ArtaReader.IdentSlot`). -/

/-- The word labels Lean cannot read as a term, by their first word. -/
initialize wordLabelExtension :
    SimplePersistentEnvExtension (List String) (Std.HashMap String (Array (List String))) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun table words => match words with
      | first :: _ :: _ =>
        let known := table.getD first #[]
        if known.contains words then table else table.insert first (known.push words)
      | _ => table
    addImportedFn := fun modules => modules.foldl (init := {}) fun table entries =>
      entries.foldl (init := table) fun table words => match words with
        | first :: _ :: _ =>
          let known := table.getD first #[]
          if known.contains words then table else table.insert first (known.push words)
        | _ => table }

/-- The word labels Lean cannot read as a term that begin with `first`. -/
def wordLabelsBeginning (env : Environment) (first : String) : Array (List String) :=
  (wordLabelExtension.getState env).getD first #[]

/-- Whether any word label Lean cannot read as a term is declared: if none is, the identifier
slot's reader reads no word. -/
def wordLabelsDeclared (env : Environment) : Bool :=
  !(wordLabelExtension.getState env).isEmpty

/-- Record a label of several words, if one of them is a token Lean reserves, so that it is read
as one label wherever it is written later (`wordLabelsBeginning`). -/
def addWordLabel {m : Type → Type} [Monad m] [MonadEnv m] (words : List String) : m Unit := do
  let env ← getEnv
  let tokens := Parser.getTokenTable env
  if words.length ≥ 2 && words.any (tokens.find? · |>.isSome) then
    modifyEnv (wordLabelExtension.addEntry · words)

/-- The fact a citation `(a)` names, an earlier part of the result being proved, which the
proof of each later part has as `part_a`. -/
def partCitation? (citation : Syntax) : MetaM (Option Syntax) := do
  unless citation.getKind == ``Lean.Parser.Term.paren && citation[1].isIdent do return none
  let label := citation[1].getId.toString
  unless label.length == 1 && label.front.isLower do return none
  let name := Name.mkSimple s!"part_{label}"
  return if ((← getLCtx).findFromUserName? name).isSome then some (mkIdent name) else none

/-- The name a citation begins with, if it begins with one: `X` in `X`, `X a b`, `X.mp`,
`@X`, and `(X a)`. -/
partial def citedName? (citation : Syntax) : Option Syntax :=
  if citation.isIdent then some citation
  else match citation.getKind with
    | ``Lean.Parser.Term.app | ``Lean.Parser.Term.proj => citedName? citation[0]
    | ``Lean.Parser.Term.paren | ``Lean.Parser.Term.explicit => citedName? citation[1]
    | _ => none

/-- Whether `name` names something here: a hypothesis, or one with fields, as `h.mp`, or a
result, as Lean resolves the name in the open namespaces. -/
def namesSomething (name : Name) : MetaM Bool := do
  let lctx ← getLCtx
  let rec local? : Name → Bool
    | .anonymous => false
    | n@(.str p _) | n@(.num p _) => (lctx.findFromUserName? n).isSome || local? p
  if local? name then return true
  return !(← resolveGlobalName name).isEmpty

/-! ## Hypotheses named as phrases

A supposition may name its hypothesis as a phrase, the way ArtaReader says "the induction
hypothesis": `Suppose x > 0, and call this the positivity hypothesis`, cited later as `By the
positivity hypothesis, …` or `using the positivity hypothesis`. ArtaReader makes
an identifier of the phrase, `positivityHypothesis`, an implementation detail: the text always
cites the phrase. -/

/-- The words of a hypothesis's name as a phrase, `positivity` in `the positivity hypothesis`: a
citation written `the w₁ … wₙ hypothesis`, which Lean reads as `the` applied to the words. -/
def hypothesisPhrase? (stx : Syntax) : Option (List String) :=
  if stx.getKind != ``Lean.Parser.Term.app then none else
  let head := stx[0]
  let args := stx[1].getArgs
  if !(head.isIdent && head.getId == `the) || args.size < 2 || !args.all (·.isIdent) then none
  else if args.back!.getId != `hypothesis then none
  else some (args.pop.toList.map (·.getId.toString))

/-- What is wrong with the words of a hypothesis's phrase, if anything: they are lowercase words,
and `the induction hypothesis` keeps its meaning, the induction's own. -/
def phraseFailure? (words : List String) : Option String :=
  if words == ["induction"] then
    some "`the induction hypothesis` is the induction's own hypothesis, which `By the induction \
      hypothesis` cites: name the supposition otherwise"
  else if words.isEmpty || !words.all (fun w => !w.isEmpty && w.all Char.isLower) then
    some "a hypothesis is named by a phrase of lowercase words, as `the positivity hypothesis`"
  else none

/-- The identifier ArtaReader makes of a hypothesis's phrase: `positivityHypothesis` for `the
positivity hypothesis`, `strictPositivityHypothesis` for `the strict positivity hypothesis`. -/
def phraseIdentifier (words : List String) : Name :=
  .mkSimple (String.join (words.zipIdx.map fun (w, i) => if i == 0 then w else w.capitalize) ++
    "Hypothesis")

/-- A hypothesis's phrase as the text writes it, for diagnostics. The native and core scopes
both use `phraseIdentifier`. -/
def phraseSpelling (words : List String) : Name :=
  .mkSimple s!"the {" ".intercalate words} hypothesis"

/-! ## Labels cited

What a cited label names, `By (c)`, `By (a)–(c)`, `By (commutativity)`, `By 1.34(b)`, `By closed
under addition`. A
label the statement being proved declares names its item, whose fact `ArtaReader.Labels` finds when
the citation is elaborated; an undeclared letter, an earlier part, `part_a`, as before; any other
label, an axiom of a structure an instance in scope has, the field named after the label; and
`1.34(b)` the statement numbered 1.34, whose labels must include `(b)`. -/

/-- The words of a label's body: its identifier, or its atoms. -/
def bodyWordsOf (body : Syntax) : List String :=
  if body.isIdent then
    match body.getId.eraseMacroScopes with
    | .str _ s => [s]
    | n => [n.toString]
  else body.getArgs.toList.map fun w => if w.isIdent then w.getId.toString else w.getAtomVal

/-- The words of a label `(…)` (`Arta.label`), or of its body. -/
def labelWordsOf (label : Syntax) : List String :=
  if label.getKind == `Arta.label then bodyWordsOf label[1] else bodyWordsOf label

/-- The name a label gives what it labels, its words joined by `_` (resolution 7): a structure's
axiom, an inductive definition's rule. -/
def labelName (words : List String) : Name := .mkSimple ("_".intercalate words)

/-- The letter of item `index`, `(a)` the first. -/
def itemLetter (index : Nat) : Char := Char.ofNat ('a'.toNat + index)

/-- Why a label names no item, if it names none among `count` (none: any count): the index of the
item it names otherwise. A label the enclosing statement declares names that statement's item;
any other names, positionally, by its letter, `(a)` the first, as every text without declared
labels reads it. Pure, so that every reader of labels, the certificate's included, reads them
alike; `label` is the label or its words (`(a)`'s identifier). -/
def labelIndexIn (env : Environment) (label : Syntax) (count? : Option Nat := none) :
    Except String Nat := do
  let ws := labelWordsOf label
  if let some s := labelledAround? env label then
    if let some i := s.indexOf? ws then
      if let some count := count? then
        unless i < count do
          throw s!"the statement labels {labelSpelling ws} its item {i + 1}, but there are \
            {count} here"
      return i
  -- What a statement that declares labels says of a label it does not declare.
  let undeclared : String := match labelledAround? env label with
    | some s => s!"the statement labels its items \
        {", ".intercalate (s.labels.toList.map labelSpelling)}, and none is {labelSpelling ws}"
    | none => s!"no item of the statement is labelled {labelSpelling ws}"
  match ws with
  | [w] =>
    unless w.length == 1 && w.front.isLower do
      if (labelledAround? env label).isSome then throw undeclared
      throw s!"a condition is labeled by a letter, as `(a)`, and the statement declares no \
        {labelSpelling ws}"
    -- An undeclared letter reads positionally, as a part of a goal the list does not state.
    let index := w.front.toNat - 'a'.toNat
    if let some count := count? then
      unless index < count do
        if (labelledAround? env label).isSome then throw undeclared
        throw s!"the result has {count} conditions, so none is labeled ({w})"
    return index
  | _ => throw undeclared

/-- Whether the enclosing statement declares a label (given as for `labelIndexIn`). -/
def labelDeclared (env : Environment) (label : Syntax) : Bool :=
  match labelledAround? env label with
  | some s => (s.indexOf? (labelWordsOf label)).isSome
  | none => false

/-- The labels `(…)` in `stx`, in order, not looking inside one. -/
partial def labelsIn (stx : Syntax) : Array Syntax :=
  if stx.getKind == `Arta.label then #[stx] else stx.getArgs.flatMap labelsIn

/-- A label `(…)` at `ref` with the words `ws`, as `ArtaReader.Labels` reads one. -/
def labelNode (ref : Syntax) (ws : List String) : Syntax :=
  let body := match ws with
    | [w] => mkIdentFrom ref (.mkSimple w)
    | ws => mkNode `Arta.labelWords (ws.toArray.map (mkAtomFrom ref ·))
  mkNode `Arta.label #[mkAtomFrom ref "(", body, mkAtomFrom ref ")"]

/-- A label cited, `(…)` (`Arta.labelCited`), of a label node. -/
def labelCitedNode (label : Syntax) : Syntax :=
  mkNode `Arta.labelCited #[mkNode `Arta.labelRef #[label, mkNullNode]]

/-- The members of a range a label citation names, `(a)–(c)`, as single label citations, each at
the range; a single label, itself. -/
def rangeMembers (env : Environment) (citation : Syntax) : Except String (Array Syntax) := do
  let ref := citation[0]
  let some last := (labelsIn ref)[1]? | return #[citation]
  let first := ref[0]
  let a ← labelIndexIn env first
  let b ← labelIndexIn env last
  unless a < b do
    throw s!"a range of items runs from an earlier label to a later one, but \
      {labelSpelling (labelWordsOf first)} is not before {labelSpelling (labelWordsOf last)}"
  let declared? := labelledAround? env citation
  return (List.range (b - a + 1)).toArray.map fun k =>
    let ws := match declared? with
      | some s => if labelDeclared env first then (s.labels[a + k]?).getD [] else []
      | none => []
    let ws := if ws.isEmpty then [toString (itemLetter (a + k))] else ws
    labelCitedNode (labelNode citation ws)

/-- The citations a cited item stands for: a range of labels, `(a)–(c)`, its items one by one,
each of which a proof must use; any other item, itself. -/
def citationMembers (env : Environment) (item : Syntax) : Array Syntax :=
  if item.getKind == `Arta.labelCited then (rangeMembers env item).toOption.getD #[item]
  else #[item]

/-- The words of a citation written as words, `commutativity`, `closed under addition`: an
identifier, an application of identifiers, or a label of words Lean reserves
(`Arta.IdentSlot.wordLabel`). -/
def citedWords? (citation : Syntax) : Option (List String) :=
  let word (stx : Syntax) : Option String :=
    if stx.isIdent then
      match stx.getId with
      | .str .anonymous w => some w
      | _ => none
    else none
  if citation.getKind == `Arta.IdentSlot.wordLabel then
    some (citation[0].getArgs.toList.map (·.getAtomVal))
  else if citation.getKind == ``Lean.Parser.Term.app then
    (#[citation[0]] ++ citation[1].getArgs).toList.mapM word
  else (word citation).map ([·])

/-- The axiom labelled `words` of a structure an instance in scope has: the projection of the
field named after the label, a proposition, of the structure that declares it. -/
def axiomCited? (ref : Syntax) (words : List String) : MetaM (Option Name) := do
  let env ← getEnv
  let field := labelName words
  let mut found : Array Name := #[]
  for inst in ← getLocalInstances do
    let cls := inst.className
    unless isStructure env cls do continue
    unless (getStructureFieldsFlattened env cls (includeSubobjectFields := false)).contains field do
      continue
    let some owner := findField? env cls field | continue
    let some proj := getProjFnForField? env owner field | continue
    let isAxiom ← forallTelescopeReducing (← getConstInfo proj).type fun _ body => isProp body
    if isAxiom && !found.contains proj then found := found.push proj
  match found with
  | #[] => return none
  | #[proj] => return some proj
  | _ =>
    throwErrorAt ref m!"{labelSpelling words} labels an axiom of several structures here: \
      {found.toList.map MessageData.ofConstName}; cite the one meant by its name"

/-- A separately numbered part, before the labelled item of a numbered statement. -/
def numberedPartName? (citation : Syntax) : CoreM (Option Name) := do
  let some number := citation[0].isLit? scientificLitKind | return none
  let some label := citation.getArgs.find? (·.getKind == `Arta.label) | return none
  let [part] := labelWordsOf label | return none
  return ← resolve? s!"{number}({part})"

/-- The theorem an item citation names, whether it is written with a book's number or the
theorem's name. Shared by citation elaboration and the certificate's independent readers. -/
def crossCitedName? (citation : Syntax) : CoreM (Option Name) := do
  if let some name ← numberedPartName? citation then return some name
  let reference := citation[0]
  if let some number := reference.isLit? scientificLitKind then return ← resolve? number
  unless reference.isIdent do return none
  match (← resolveGlobalName reference.getId).filter (·.2.isEmpty) with
  | [(decl, _)] => return some decl
  | _ => return none

/-- The application a label's words write in parentheses, `(h x)`, `(alternating_not_true n)`, as a
term, if its first word names something: what a parenthesized term cited meant before labels, as
`(hx)` of one word does (`labelCitation?`). Each word an identifier, or a numeral of digits. -/
def wordsApplication? (ref : Syntax) (ws : List String) : MetaM (Option Syntax) := do
  let head :: args := ws | return none
  if args.isEmpty then return none
  unless ← namesSomething (.mkSimple head) do return none
  let arg (w : String) : Syntax :=
    if !w.isEmpty && w.all Char.isDigit then Syntax.mkNumLit w else mkIdentFrom ref (.mkSimple w)
  return some (Syntax.mkApp (mkIdentFrom ref (.mkSimple head)) (args.toArray.map fun w => ⟨arg w⟩))

/-- What a label citation names (see "Labels cited"): the citations it stands for, each resolved,
or none if `citation` is no label. -/
partial def labelCitation? (citation : Syntax) : MetaM (Option (Array Syntax)) := do
  let env ← getEnv
  match citation.getKind with
  | `Arta.labelCited =>
    let ref := citation[0]
    if (labelsIn ref).size > 1 then
      match rangeMembers env citation with
      | .ok members =>
        return some (← members.flatMapM fun m => return (← labelCitation? m).getD #[m])
      | .error why => throwErrorAt citation why
    let label := ref[0]
    let ws := labelWordsOf label
    if labelDeclared env label then return some #[citation]
    if let [w] := ws then
      -- An earlier part, `(a)`; else the name written in parentheses, as before labels, `(hx)`.
      if w.length == 1 && w.front.isLower then
        let part := Name.mkSimple s!"part_{w}"
        if ((← getLCtx).findFromUserName? part).isSome then return some #[mkIdentFrom citation part]
      if ← namesSomething (.mkSimple w) then return some #[mkIdentFrom citation (.mkSimple w)]
    -- An application in parentheses, `(h x)`, whose head names something.
    if let some app ← wordsApplication? citation ws then return some #[app]
    if let some proj ← axiomCited? citation ws then return some #[DeclarationNames.fixedTo proj citation]
    if let [w] := ws then
      if w.length == 1 && w.front.isLower then
        throwErrorAt citation m!"no part ({w}) has been proved, and the statement declares no \
          label ({w})"
    throwErrorAt citation m!"no item of the statement and no axiom of a structure in scope is \
      labelled {labelSpelling ws}"
  | `Arta.crossCited =>
    if let some decl ← numberedPartName? citation then return some #[DeclarationNames.fixedTo decl citation]
    let reference := if citation[0].isIdent then citation[0].getId.toString
      else (citation[0].isLit? scientificLitKind).getD ""
    let some label := citation.getArgs.find? (·.getKind == `Arta.label) | return none
    let ws := labelWordsOf label
    let some decl ← crossCitedName? citation
      | if citation[0].isIdent then throwErrorAt citation "no result named {reference} is in scope"
        else throwErrorAt citation "no book in scope numbers a result {reference}"
    let some s := labelledStatement? env decl
      | throwErrorAt label m!"{reference} declares no labels, so none is {labelSpelling ws}"
    unless (s.indexOf? ws).isSome do
      throwErrorAt label m!"{reference} labels its items \
        {", ".intercalate (s.labels.toList.map labelSpelling)}, and none is {labelSpelling ws}"
    return some #[DeclarationNames.fixedTo decl citation]
  | _ =>
    let some ws := citedWords? citation | return none
    -- A label the statement declares, written as its words.
    let asLabel := labelCitedNode (labelNode citation ws)
    if labelDeclared env asLabel[0][0] then return some #[asLabel]
    -- Otherwise words are names first; an axiom only where they name nothing.
    if citation.getKind != `Arta.IdentSlot.wordLabel then
      if let [w] := ws then
        if ← namesSomething (.mkSimple w) then return none
      else return none
    if let some proj ← axiomCited? citation ws then return some #[DeclarationNames.fixedTo proj citation]
    if citation.getKind == `Arta.IdentSlot.wordLabel then
      throwErrorAt citation m!"no item of the statement and no axiom of a structure in scope is \
        labelled {labelSpelling ws}"
    return none

/-- `cited` with each number replaced by the name of the result it numbers, as an
identifier without a position, so that a draft writes the name, and each earlier part
`(a)` by its fact `part_a`; each label cited by what it names (`labelCitation?`), a range by its
items, one citation each. A citation that begins with a name naming nothing is an error:
a mistyped or invented result would otherwise read as one that does not help. -/
def resolveCitations (cited : Array Syntax) : MetaM (Array Syntax) :=
  cited.flatMapM fun citation => do
    if let some resolved ← labelCitation? citation then return resolved
    return #[← resolveCitation citation]
where
  /-- A citation that is no label. -/
  resolveCitation (citation : Syntax) : MetaM Syntax := do
    if let some part ← partCitation? citation then return part
    -- `the positivity hypothesis`: the hypothesis a supposition called so.
    if let some words := hypothesisPhrase? citation then
      if let some why := phraseFailure? words then throwErrorAt citation why
      let name := phraseIdentifier words
      unless ((← getLCtx).findFromUserName? name).isSome do
        let phrase := (phraseSpelling words).toString (escape := false)
        throwErrorAt citation m!"no hypothesis is called {phrase}: a supposition names one so, \
          `Suppose p, and call this {phrase}`"
      return mkIdentFrom citation name
    if let some name := citedName? citation then
      unless ← namesSomething name.getId do
        throwErrorAt name "no result or hypothesis is named `{name.getId}`"
    let some number := citation.isLit? scientificLitKind | return citation
    -- A display the proof has numbered, `(2.29) Then v = …`, before a result of the book.
    if ((← getLCtx).findFromUserName? (.mkSimple number)).isSome then
      return mkIdent (.mkSimple number)
    let some name ← withRef citation <| resolve? number
      | throwErrorAt citation "no book in scope numbers a result {number}"
    return DeclarationNames.fixedTo name

end Arta.Numbering
