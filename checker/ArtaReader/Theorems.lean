import ArtaReader.ChainLayout
import ArtaReader.SpellingData
import ArtaReader.DeclarationNames
import ArtaReader.Numbering
import ArtaReader.Preamble
import ArtaReader.ProofArguments
import ArtaReader.ProofPartsSyntax
import ArtaReader.JunkValues
import ArtaReader.CitationLinter
import ArtaReader.SkippedKernel

/-!
# Headings

A result is written under a heading: its kind, an optional number, its Lean name, an optional
title, a statement, and a proof:

    Theorem 5.55 diagonalizable_conditions (conditions equivalent to diagonalizability)
      Let T ∈ ℒ(V).
      …
    Proof
      …

The kinds are `Theorem`, `Lemma`, `Proposition` and `Corollary`, which mean the same, `Example`
and `Exercise`, each a Lean `theorem`, and `Conjecture`, a `Prop` definition that results resting
on it suppose. `Definition` is the heading of `arta_definition_body`, whose forms brief B6
declares. The Lean name is always required; the number, as `5.55`, gives the result its
reference, `@[ref 5.55]` (`ArtaReader.Numbering`).

What follows the heading is a form of the category `arta_heading_body`. ArtaReader declares one,
the statement (`ArtaReader.Preamble`); other modules declare more, each with its elaborator
(`@[heading_elab]`). A statement elaborates in two passes: its preamble is elaborated first, only
to decide each parameter's kind (`Preamble.decide`), and then a generated `theorem`, whose
parameters and type are the text's own syntax and whose value is the original `Proof` block, is
elaborated as any theorem is, so that hovers and errors stay on the source and a theorem's proof
still elaborates asynchronously.

The older heading, `Theorem 5.55 name (params) : type` followed by `Proof` or `:= value`
(`numberedTheorem`), is an ordinary Lean signature under a number, and expands to the theorem it
declares. Lean's grammar can take sentences such as `Let n : Nat` and `Then n = n` for binders and a
type; a text that both forms read to the same end is the heading above.

Every command that carries a ArtaReader proof is read through one lowering, `Theorems.lower`:
the elaborator, the validator, the certifier and the reader find a theorem's name and proof
block there and nowhere else.
-/

namespace Arta.Theorems

open Lean Parser Elab

/-- The same block parser as `by`, with its original source positions. A part's heading decides that
the proof is in parts, so that a fault in a part is reported where it is. The proof ends with its last
sentence: what Lean takes after a value, a `where` with helpers of its own among it, is no part of
the text, and is refused there. -/
def proof := leading_parser
  (atomic (lookahead ProofParts.heading) >> node ``Lean.Parser.Term.byTactic
    (pushNone >> node ``Lean.Parser.Tactic.tacticSeq1Indented
      (node nullKind ProofParts.blocks)) <|>
   node ``Lean.Parser.Term.byTactic (nonReservedSymbol "Proof" >> Tactic.tacticSeqIndentGt)) >>
  notFollowedBy (symbol "where" <|> symbol "termination_by" <|> symbol "decreasing_by")
    "`where`, `termination_by` or `decreasing_by`: an Arta proof ends with its last sentence"

/-- Anchor a declaration's indentation at its line's first token, including an outer wrapper,
while preserving any narrower margin already carried on that line in `c.savedPos?` (such as a
wrapped command's margin projected onto the suffix line by `Layout.isCommandAt`). -/
def withLineIndent : Parser → Parser := withFn fun f c s =>
  Layout.withSavedPosFn (Layout.lineMarginPos c s.pos) f c s

/-- A book's reference precedes the Lean name; all ordinary declaration modifiers and
theorem signatures remain available. `Theorem` and `Proof` are not reserved identifiers.

Its priority is low, so that a text which `resultHeading` reads to the same end has that one reading. With
two, the command would be a `choice`, whose kind no rule on a heading asks for: the rule on a formula's
letters would pass over it, and a page would show it as code. -/
@[command_parser low] def numberedTheorem := leading_parser
  withLineIndent (Parser.Command.declModifiers false >>
  nonReservedSymbol "Theorem" (includeIdent := true) >> Numbering.bookNumber >>
  Parser.Command.declId >> ppIndent Parser.Command.declSig >> (Parser.Command.declVal <|> proof))

/-! ## The heading -/

/-- What follows a result's heading: a statement (`ArtaReader.Preamble`), or a form another module
declares. -/
declare_syntax_cat arta_heading_body (behavior := both)
@[term_parser high] def artaHeadingBodyQuot : Parser := Layout.categoryQuot `arta_heading_body

/-- What follows a definition's heading: its forms are brief B6's. -/
declare_syntax_cat arta_definition_body (behavior := both)
@[term_parser high] def artaDefinitionBodyQuot : Parser := Layout.categoryQuot `arta_definition_body

/-- A statement: its preamble, `Let` and `Suppose` sentences and noted facts, then its conclusion. -/
syntax (name := statement) (ppLine arta_preamble_sentence)* ppLine arta_conclusion :
  arta_heading_body

/-- What follows a result's heading, read for every form: no number in it ends with a bare point. -/
@[run_parser_attribute_hooks] def headingBody : Parser :=
  Preamble.withoutBareDecimal (categoryParser `arta_heading_body 0)

/-- What follows a definition's heading, read so too. -/
@[run_parser_attribute_hooks] def definitionBody : Parser :=
  Preamble.withoutBareDecimal (categoryParser `arta_definition_body 0)

/-- The kinds of heading. -/
inductive HeadingKind where
  | theorem | lemma | proposition | corollary | example | exercise | conjecture | definition
  deriving DecidableEq, Repr, Inhabited

/-- The word that writes each kind. -/
def HeadingKind.word : HeadingKind → String
  | .theorem => "Theorem" | .lemma => "Lemma" | .proposition => "Proposition"
  | .corollary => "Corollary" | .example => "Example" | .exercise => "Exercise"
  | .conjecture => "Conjecture" | .definition => "Definition"

/-- Every kind of a result's heading, which `arta_heading_body` follows. -/
def resultKinds : List HeadingKind :=
  [.theorem, .lemma, .proposition, .corollary, .example, .exercise, .conjecture]

/-- The kind a word writes. -/
def HeadingKind.ofWord? (word : String) : Option HeadingKind :=
  (HeadingKind.definition :: resultKinds).find? (·.word == word)

/-- The word of a result's heading, one of `resultKinds`. -/
def resultWord : Parser :=
  nonReservedSymbol "Theorem" (includeIdent := true) <|>
  nonReservedSymbol "Lemma" (includeIdent := true) <|>
  nonReservedSymbol "Proposition" (includeIdent := true) <|>
  nonReservedSymbol "Corollary" (includeIdent := true) <|>
  nonReservedSymbol "Example" (includeIdent := true) <|>
  nonReservedSymbol "Exercise" (includeIdent := true) <|>
  nonReservedSymbol "Conjecture" (includeIdent := true)

/-- Advance past a parenthesized title on the line the heading began, `(…)`, brackets nested, the
title being words, never parsed. -/
def titleTextFn : ParserFn := fun c s =>
  let start := s.pos
  -- A title is on its heading's line: a parenthesis on a later line begins the statement.
  let before := (String.Pos.Raw.extract c.inputString (c.fileMap.lineStart
    (c.fileMap.toPosition start).line) start)
  -- A citation, `(cited: Source, Item)`, is no title: it begins a cited result's body.
  let inner := (String.Pos.Raw.extract c.inputString start
    (c.fileMap.lineStart ((c.fileMap.toPosition start).line + 1))).drop 1 |>.trimAsciiStart
  if c.atEnd start || String.Pos.Raw.get c.inputString start != '(' ||
      before.trimAscii.isEmpty || inner.startsWith "cited:" then
    s.mkErrorAt "a title, `(…)`, on the heading's line" start
  else Id.run do
    let mut depth := 0
    let mut pos := start
    while !c.atEnd pos do
      let ch := String.Pos.Raw.get c.inputString pos
      if ch == '\n' then break
      pos := String.Pos.Raw.next c.inputString pos
      if ch == '(' then depth := depth + 1
      else if ch == ')' then
        depth := depth - 1
        if depth == 0 then return s.setPos pos
    return s.mkErrorAt "a title's closing `)` on the heading's line" start

/-- A result's title, `(Fundamental Theorem of Linear Maps)`: an atom of the text, never
parsed, on the heading's line. -/
def title : Parser :=
  { fn := rawFn titleTextFn (trailingWs := true) }

/-- A title prints as its atom does. -/
@[combinator_formatter title] def title.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous

/-- A title parenthesizes as an atom does. -/
@[combinator_parenthesizer title] def title.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

/-- The prefix shared by a book's declaration and the reader of a frozen theorem. -/
@[run_parser_attribute_hooks] def resultPrefix : Parser :=
  Parser.Command.declModifiers false >> resultWord >> optional Numbering.bookNumber >>
  Parser.Command.declId >> optional title

/--
A result under its heading: `Theorem`, `Lemma`, `Proposition` or `Corollary`, which mean the
same, `Example` or `Exercise`, each a theorem, or `Conjecture`, a proposition; an optional
number, as `5.55`, its reference; the Lean name, always; an optional title, `(…)`, on the
heading's line; the statement, a preamble of `Let` and `Suppose` sentences and a conclusion
`Then q`, each sentence ending by layout; and, for a theorem, `Proof` and the proof. A
preamble variable is an implicit parameter exactly when a later parameter's type mentions it,
and a supposition that is a class is an instance parameter. A theorem's preamble may also note a
fact derived from what precedes it, `By X and h, p, and call this hp` or `Note that p`, its
justification `:= j` on the lines after it: the fact fills the proof arguments of the formulas
after it and is no parameter.
-/
@[command_parser] def resultHeading := leading_parser
  withLineIndent (resultPrefix >> headingBody >> optional proof)

/-- A definition under its heading, as a result's: `Definition`, an optional number, the Lean
name, an optional title, then its defining sentence, and for some forms a proof. -/
@[command_parser] def definitionHeading := leading_parser
  withLineIndent (Parser.Command.declModifiers false >>
  nonReservedSymbol HeadingKind.definition.word (includeIdent := true) >>
  optional Numbering.bookNumber >> Parser.Command.declId >> optional title >>
  definitionBody >> optional proof)

/-- A heading's parts. -/
structure Heading where
  /-- The whole command. -/
  stx : Syntax
  modifiers : Syntax
  kind : HeadingKind
  /-- The kind's word, where errors about the kind are reported. -/
  word : Syntax
  number? : Option Syntax
  declId : Syntax
  title? : Option Syntax
  body : Syntax
  /-- The `Proof` block, of the kind `proof`: a `byTactic` node whose first atom is `Proof`. -/
  proof? : Option Syntax
  deriving Inhabited

/-- Definitions state the obligation they prove; a bare `Proof` cannot name one. -/
def requirePartHeadings (h : Heading) : Command.CommandElabM Unit := do
  if let some proof := h.proof? then
    unless ProofParts.isPartitioned proof do
      throwErrorAt proof[0][0] "a definition's obligation needs part headings; a bare `Proof` is never allowed under a definition"

/-- The identifier of the heading's Lean name. -/
def Heading.name (h : Heading) : Syntax := h.declId[0]

/-- The heading `stx` writes, if it is one. -/
def Heading.ofSyntax? (stx : Syntax) : Option Heading := do
  guard (stx.isOfKind ``resultHeading || stx.isOfKind ``definitionHeading)
  let word := stx[1]
  let kind ← HeadingKind.ofWord? (if word.isAtom then word.getAtomVal else word.getId.toString)
  let number? := stx[2].getOptional?
  let title? := stx[4].getOptional?
  let proof? := stx[6].getOptional?
  return ⟨stx, stx[0], kind, word, number?, stx[3], title?, stx[5], proof?⟩

/-- A heading's first line as its text writes it: the kind, the number, the name and the title. -/
def Heading.firstLine (h : Heading) : String :=
  " ".intercalate <| [h.kind.word] ++ (h.number?.bind Numbering.numberText?).toList ++
    [h.name.getId.eraseMacroScopes.toString] ++ (h.title?.map (·.getAtomVal)).toList

/-- The optional `(docComment?, attributes?)` children of a `declModifiers` node. -/
def modifierParts (modifiers : Syntax) : Option Syntax × Option Syntax :=
  if modifiers.getNumArgs ≥ 2 then
    (modifiers[0].getOptional?, modifiers[1].getOptional?)
  else (none, none)

/-- Each inner attribute syntax node inside a `declModifiers`'s `@[...]` block. -/
def attributeItems (modifiers : Syntax) : Array Syntax := Id.run do
  let (_, attrs?) := modifierParts modifiers
  let some attrsNode := attrs? | return #[]
  if attrsNode.getNumArgs < 2 then return #[]
  let mut out : Array Syntax := #[]
  for inst in attrsNode[1].getSepArgs do
    if inst.isOfKind ``Lean.Parser.Term.attrInstance && inst.getNumArgs ≥ 2 then
      out := out.push inst[1]
  return out

/-- Parts of a `numberedTheorem` command (`Theorem 5.55 name (params) : type ...`). -/
structure NumberedTheoremParts where
  modifiers : Syntax
  word : Syntax
  number : Syntax
  declId : Syntax
  name : Syntax
  declSig : Syntax
  value : Syntax
  deriving Inhabited

/-- Destructure a `numberedTheorem` command into its grammar parts. -/
def numberedTheoremParts? (cmd : Syntax) : Option NumberedTheoremParts := do
  guard (cmd.isOfKind ``numberedTheorem && cmd.getNumArgs ≥ 6)
  let declId := cmd[3]
  let name := if declId.getNumArgs > 0 then declId[0] else declId
  return {
    modifiers := cmd[0]
    word := cmd[1]
    number := cmd[2]
    declId
    name
    declSig := cmd[4]
    value := cmd[5]
  }

/-- The `(preambleSentences, conclusion)` children of an `Arta.Theorems.statement` node. -/
def statementParts? (body : Syntax) : Option (Array Syntax × Syntax) :=
  if body.isOfKind ``statement && body.getNumArgs ≥ 2 then
    some (body[0].getArgs, body[1])
  else none

/-- Parts of a `proof` (`Arta.Theorems.proof`) or `declValSimple` (`:= ...`) node. -/
structure ProofSyntaxParts where
  /-- `(proofKeyword, tacticSeq)` when the proof body is a `Lean.Parser.Term.byTactic` node. -/
  byTactic? : Option (Syntax × Syntax)
  /-- Raw proof body (`proof[0]` or `declValSimple[1]`). -/
  rawBody : Syntax
  /-- The `Termination.suffix` node, which an Arta proof has not. -/
  terminationSuffix : Syntax := mkNullNode
  /-- The `whereDecls` node, which an Arta proof has not. -/
  whereDecls : Syntax := mkNullNode
  deriving Inhabited

/-- Destructure an `Arta.Theorems.proof` or `Lean.Parser.Command.declValSimple` node. -/
def proofSyntaxParts? (proof : Syntax) : Option ProofSyntaxParts :=
  if proof.isOfKind ``proof && proof.getNumArgs ≥ 1 then
    let body := proof[0]
    let byTactic? :=
      if body.isOfKind ``Lean.Parser.Term.byTactic && body.getNumArgs ≥ 2 then
        some (body[0], body[1])
      else none
    some { byTactic?, rawBody := body }
  else if proof.isOfKind ``Lean.Parser.Command.declValSimple && proof.getNumArgs ≥ 4 then
    let body := proof[1]
    let byTactic? :=
      if body.isOfKind ``Lean.Parser.Term.byTactic && body.getNumArgs ≥ 2 then
        some (body[0], body[1])
      else none
    some { byTactic?, rawBody := body, terminationSuffix := proof[2], whereDecls := proof[3] }
  else none

/-- Preamble variable names decided during elaboration (`Preamble.decide`), recorded in the
command's info tree so downstream consumers use what elaboration recorded. -/
structure RecordedPreamble where
  body : Syntax
  varNames : Array Name
  deriving Inhabited, TypeName

/-- Record decided preamble variable names in the current command's info tree. -/
def recordPreamble (body : Syntax) (parameters : Array Preamble.Parameter) :
    Command.CommandElabM Unit := do
  let mut varNames : Array Name := #[]
  for p in parameters do
    if p.isVariable then
      let nm := p.name.getId.eraseMacroScopes
      unless varNames.contains nm do varNames := varNames.push nm
  pushInfoLeaf (.ofCustomInfo { stx := body, value := Dynamic.mk ({ body, varNames } : RecordedPreamble) })

/-- Read all `RecordedPreamble` entries recorded during command elaboration. -/
def recordedPreambles (trees : PersistentArray InfoTree) : Array RecordedPreamble :=
  trees.foldl (init := #[]) fun found tree =>
    tree.foldInfo (init := found) fun _ info found =>
      match info with
      | .ofCustomInfo custom =>
        match custom.value.get? RecordedPreamble with
        | some rec_ => found.push rec_
        | none => found
      | _ => found

/-- Whether this is a declaration whose proof belongs to its own source scope. -/
def isDeclaration (cmd : Syntax) : Bool :=
  cmd.isOfKind ``Lean.Parser.Command.declaration || cmd.isOfKind ``numberedTheorem ||
    cmd.isOfKind ``resultHeading || cmd.isOfKind ``definitionHeading

/-- The reference attribute a heading's complete number gives its declaration. -/
def referenceAttribute (number : Syntax) : Syntax :=
  mkNode ``Lean.Parser.Term.attrInstance #[
    mkNode ``Lean.Parser.Term.attrKind #[mkNullNode #[]],
    mkNode ``Arta.Numbering.ref #[mkAtom "ref", number]]

/-- `modifiers` with the attribute `attr` added. -/
def withAttribute (modifiers : Syntax) (attr : Syntax) : Syntax :=
  let attr := mkNode ``Lean.Parser.Term.attrInstance #[
    mkNode ``Lean.Parser.Term.attrKind #[mkNullNode #[]], attr]
  let old := modifiers[1]
  let attrs : Syntax := if old.getNumArgs == 0 then
    mkNode ``Lean.Parser.Term.attributes #[mkAtom "@[", mkNullNode #[attr], mkAtom "]"]
    else old[0].setArg 1 (mkNullNode (old[0][1].getArgs ++ #[mkAtom ",", attr]))
  modifiers.setArg 1 (mkNullNode #[attrs])

/-- `modifiers` with `@[ref number]` added, as the number of a heading gives it. -/
def withReference (modifiers : Syntax) (number : Syntax) : Syntax :=
  withAttribute modifiers (mkNode ``Arta.Numbering.ref #[mkAtom "ref", number])

/-- `modifiers` with `@[junk_convention "name"]` added for each convention a statement's conclusion
cites (`Preamble.conventionConclusion`), placed at the words that name them, where an unknown name
is reported. -/
def withConventions (modifiers : Syntax) (body : Syntax) : Syntax := Id.run do
  let some (_, conclusion) := statementParts? body | return modifiers
  let some (ref, names) := Preamble.citedConventions? conclusion | return modifiers
  let info := SourceInfo.fromRef ref
  names.foldl (init := modifiers) fun modifiers name =>
    withAttribute modifiers (mkNode ``Arta.Junk.junkConventionAttr
      #[Syntax.atom info "junk_convention", Syntax.mkStrLit name info])

/-- A `Proof` block as the value of a declaration, `:= by …`, its children reused with their
source ranges, `Proof` read as `by`. A proof in parts has no word to read so: its `by` is where
its first heading is, since one without a position sends what is reported at the proof to the
file's first line. -/
def proofValue (proof : Syntax) : Syntax :=
  let block := proof[0].setArg 0 (Syntax.atom proof[0].getHeadInfo "by")
  mkNode ``Lean.Parser.Command.declValSimple #[mkAtom ":=", block,
    mkNode ``Lean.Parser.Termination.suffix #[mkNullNode, mkNullNode], mkNullNode]

/-- Attach the heading's span to the declaration nodes, without changing any authored
token. Lean reconstructs builtin ranges from the modifiers and inner declaration, discarding
the outer command node. Generated attributes can lack a start position, so all three roots
retain the span; their authored children remain unchanged. -/
def declarationWithSource (source modifiers decl : Syntax) : Syntax :=
  let info := SourceInfo.fromRef source (canonical := true)
  let modifiers := modifiers.setInfo info
  let decl := decl.setInfo info
  (mkNode ``Lean.Parser.Command.declaration #[modifiers, decl]).raw.setInfo info

/-- Read a numbered heading as the ordinary declaration it declares. The original proof's
children are reused, including every sentence and justification's source range. -/
def declaration (cmd : Syntax) : Syntax := Id.run do
  let some parts := numberedTheoremParts? cmd | return cmd
  let modifiers := withReference parts.modifiers parts.number
  let value : Syntax := if parts.value.isOfKind ``proof then proofValue parts.value else parts.value
  let keyword := Syntax.atom parts.word.getHeadInfo "theorem"
  let decl := mkNode ``Lean.Parser.Command.theorem #[keyword, parts.declId, parts.declSig, value]
  return declarationWithSource cmd modifiers decl

@[macro numberedTheorem] def expandNumberedTheorem : Macro := fun cmd =>
  pure (declaration cmd)

/-! ## The one lowering -/

/-- What a lowered declaration is for: the heading's own result, or a declaration generated
beside it, as the auxiliary theorem of an instance theorem. -/
inductive Role where
  | result
  | auxiliary
  deriving DecidableEq, Repr, Inhabited

/-- A declaration a command declares that may carry a ArtaReader proof: the identifier of its name,
its value (a `declVal`, or a `Proof` block), the sentence block of its proof if the value is a
tactic block, and its role. -/
structure Lowered where
  name : Syntax
  value : Syntax
  block? : Option Syntax
  role : Role := .result
  deriving Inhabited

/-- How a form of `arta_heading_body` or `arta_definition_body`, or a conclusion's formula,
lowers: the declarations a heading with it declares that may carry a proof. Registered with
`@[heading_lowering kind]`; it must be pure, since every reader of a proof calls it. -/
abbrev HeadingLowering := Heading → Array Lowered

/-- `@[heading_lowering kind]`: how a heading whose body, or whose conclusion's formula, is of the
syntax kind `kind` lowers (`HeadingLowering`), in place of the default, its name and its `Proof`. -/
initialize headingLoweringAttribute : KeyedDeclsAttribute HeadingLowering ←
  unsafe KeyedDeclsAttribute.init {
    name := `heading_lowering
    descr := "how a ArtaReader heading's body, or its conclusion's formula, lowers to its declarations"
    valueTypeName := ``HeadingLowering
    evalKey := fun _ stx => syntaxNodeKindOfAttrParam `Arta stx
  }

/-- The block of a declaration value, if it is a tactic block, `:= by …`. -/
def blockOf? (value : Syntax) : Option Syntax := do
  guard (value.getKind == ``Lean.Parser.Command.declValSimple)
  let parts ← proofSyntaxParts? value
  return (← parts.byTactic?).2

/-- What a heading declares by default: its result, if it has a proof. -/
def defaultLowering (h : Heading) : Array Lowered :=
  match h.proof? with
  | some proof => #[{ name := h.name, value := proof, block? := some proof[0][1] }]
  | none => #[]

/-- The syntax kinds whose lowering a heading consults, most specific last: its body's, and for a
statement, its conclusion's formula's. -/
def loweringKeys (h : Heading) : Array SyntaxNodeKind :=
  if h.body.getKind == ``statement then
    let formula := Preamble.conclusionBody h.body[1]
    #[h.body.getKind, formula.getKind]
  else #[h.body.getKind]

/-- The declarations `cmd` declares that may carry a ArtaReader proof, each with its name, value,
block and role, the lowering `custom` gives a syntax kind consulted first: an ordinary `theorem`,
a named `instance` of a class of propositions (which Lean declares as a theorem), a numbered
`Theorem` heading, or a heading. -/
def lowerWith (custom : SyntaxNodeKind → Option HeadingLowering) (cmd : Syntax) : Array Lowered :=
  if let some h := Heading.ofSyntax? cmd then
    match (loweringKeys h).reverse.findSome? custom with
    | some lowering => lowering h
    | none => defaultLowering h
  else Id.run do
    let cmd := declaration cmd
    unless cmd.getKind == ``Lean.Parser.Command.declaration do return #[]
    let decl := cmd[1]
    let found : Option (Syntax × Syntax) := match decl.getKind with
      | ``Lean.Parser.Command.theorem => some (decl[1][0], decl[3])
      | ``Lean.Parser.Command.instance =>
        if decl[3].getNumArgs == 0 then none else some (decl[3][0][0], decl[5])
      | _ => none
    match found with
    | some (name, value) => #[{ name, value, block? := blockOf? value }]
    | none => #[]

/-- The declarations `cmd` declares that may carry a ArtaReader proof, by the lowerings registered in
`env` (`lowerWith`). The elaborator, the validator, the certifier and the reader all read a
command's proofs through this function. -/
def lower (env : Environment) (cmd : Syntax) : Array Lowered :=
  lowerWith (fun kind => (headingLoweringAttribute.getValues env kind).head?) cmd

/-! ## Hooks -/

/-- How a conditional binder joins a theorem. -/
inductive BinderMode where
  /-- Included where the statement uses everything the binder depends on, as a standing
  supposition is, emitted as `include h in`. -/
  | includeIfDependenciesUsed
  /-- Included in every theorem, then pruned from those whose proof does not use it, as a cited
  class is: an instance-implicit section variable, which Lean includes in every
  theorem, omitted where it is unused (`elabPruning`). -/
  | includeThenPruneIfUnused
  deriving DecidableEq, Repr, Inhabited

/-- A binder that some theorems take and others do not: a section variable, by its name, the
section variables it depends on, and how it joins a theorem. -/
structure ConditionalBinder where
  binder : Name
  dependencies : Array Name := #[]
  mode : BinderMode
  deriving Inhabited, Repr

/-- The conditional binders in scope, local to their section, as `variable` is. -/
initialize conditionalBinders :
    SimpleScopedEnvExtension ConditionalBinder (Array ConditionalBinder) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun binders binder => binders.push binder
    initial := #[]
  }

/-- Register a conditional binder, to the end of the current section. -/
def addConditionalBinder {m : Type → Type} [Monad m] [MonadEnv m] (binder : ConditionalBinder) : m Unit :=
  modifyEnv (conditionalBinders.addLocalEntry · binder)

/-- The conditional binders in scope. -/
def conditionalBindersIn (env : Environment) : Array ConditionalBinder :=
  conditionalBinders.getState env

/-- Whether `stx` mentions the identifier `name`. -/
def mentions (stx : Syntax) (name : Name) : Bool :=
  (stx.find? fun s => s.isIdent && s.getId.eraseMacroScopes == name).isSome

/-- Whether a binder of the mode `includeIfDependenciesUsed` joins a theorem: when the theorem
uses every section variable it depends on, `used?` being the section variables the elaborated
statement uses (`sectionVariablesUsed`), as Lean includes an instance. Where the
statement did not elaborate, every dependency must occur as an identifier in its syntax,
`statement`, and the theorem's own elaboration reports the error. -/
def dependenciesUsed (b : ConditionalBinder) (statement : Array Syntax)
    (used? : Option NameSet) : Bool :=
  match used? with
  | some used => b.dependencies.all used.contains
  | none => b.dependencies.all fun dep => statement.any (mentions · dep)

/-- The conditional binders a theorem whose statement is `statement` includes: one included if
its dependencies are used when the statement uses them all (`dependenciesUsed`, `used?` the
section variables the elaborated statement uses); one included then pruned is an instance-implicit variable, which Lean includes by itself, and
`elabPruning` prunes. -/
def includedBinders (env : Environment) (statement : Array Syntax)
    (used? : Option NameSet := none) : Array Name :=
  (conditionalBindersIn env).filterMap fun b =>
    match b.mode with
    | .includeIfDependenciesUsed =>
      if dependenciesUsed b statement used? then some b.binder else none
    | .includeThenPruneIfUnused => none

/-! ### Include, then prune

A binder in this mode, a cited result's instance parameter, is in scope for every theorem, and a
theorem keeps it exactly when its statement or proof uses it. So the theorem is elaborated twice
(R12's recommendation, mechanism (a)). Pass 1 elaborates it synchronously with every such binder,
reads which of them its value and type use, and restores the whole command state: environment,
messages, info trees and snapshot tasks, so that nothing of it is reported or kept. Pass 2 is
`omit unused… in` the command, elaborated as usual, asynchronously where the theorem allows.
Inclusion propagates through instance synthesis: a theorem that uses another one's cited result
takes the binder too, since its proof applies the other theorem to it.

A binder that global instances provide from the other binders is omitted before pass 1, so that a
discharge (an adaptor line's instance) declared after the citation is used in its place, since Lean
prefers a local instance to a global one; a partial discharge, an instance that needs other cited
results, then brings those in through instance synthesis (`providedBinders`).

Process-wide state is not part of the command state. Pass 1 runs with `arta.costLog`,
`arta.draftLog` and `arta.cache` off, so that it records no cost, draft or cache result for
pass 2 to find, and `unjustifiedObligations` is saved and restored around it. Lean's own
`deprecated.oldSectionVars` would prune in one pass, but it is deprecated, forced synchronous, and
applies to every section variable, so that a standing variable only the proof mentions would join
the statement. -/

/-- Pass 1's options: synchronous, so that the value can be read, and without the process-wide
records pass 2 makes. -/
def firstPassOptions (opts : Options) : Options :=
  let opts := Elab.async.set opts false
  let opts := arta.costLog.set opts ""
  let opts := arta.draftLog.set opts ""
  arta.cache.set opts ""

/- Internal header node: infer only a cited instance's open universes from its use in the
proof, before Lean turns the header's universes into independent parameters. There is no new
surface syntax. -/
run_cmd modifyEnv (addSyntaxNodeKind · `Arta.Theorems.citationUniverses)

@[term_elab citationUniverses] def elabCitationUniverses : Term.TermElab := fun stx _ => do
  let type ← Term.elabType stx[0]
  Term.synthesizeSyntheticMVarsNoPostponing
  let locals := (← getLCtx).decls.toArray.filterMap id
  let cited ← locals.filterM fun decl => do
    return (← Cited.citedClass? (← instantiateMVars decl.type)).isSome
  -- A universe already shared with an ordinary parameter is that parameter's, even if an
  -- explicit `include` brings it in only through a citation. Never infer it from the proof.
  let mut parameterLevels := collectLevelMVars {} (← instantiateMVars type)
  for decl in locals do
    unless cited.any (·.fvarId == decl.fvarId) do
      parameterLevels := collectLevelMVars parameterLevels (← instantiateMVars decl.type)
  let levels ← cited.mapM fun decl => do
    return (collectLevelMVars {} (← instantiateMVars decl.type)).result.filter
      (!parameterLevels.result.contains ·)
  if levels.all (·.isEmpty) then return type
  -- The proof may determine the citation's universe, never specialize a type that the text
  -- leaves general. Fix the statement and every other local's universes first.
  let sections := (← read).sectionFVars
  let mut used := (collectFVars {} type).fvarSet
  for decl in locals.reverse do
    let sectionVar := sections.any fun _ x => x.isFVar && x.fvarId! == decl.fvarId
    if !sectionVar || used.contains decl.fvarId then
      used := (collectFVars { fvarSet := used } decl.type).fvarSet
    unless cited.any (·.fvarId == decl.fvarId) || (sectionVar && !used.contains decl.fvarId) do
      discard <| Term.levelMVarToParam (← instantiateMVars decl.type)
  discard <| Term.levelMVarToParam (← instantiateMVars type)
  let saved ← Term.saveState
  let obligations ← unjustifiedObligations.get
  let assignments ← try
      withOptions firstPassOptions <| Term.withoutErrToSorry do
        let proof ← Term.elabTermEnsuringType stx[1] type
        Term.synthesizeSyntheticMVarsNoPostponing
        let proof ← instantiateMVars proof
        let mut assignments := #[]
        for decl in cited, ids in levels do
          for id in ids do
            let level ← instantiateLevelMVars (.mvar id)
            if level.hasMVar then
              if proof.containsFVar decl.fvarId then
                throwErrorAt stx[1] m!"cannot infer the universe of cited result \
                  {decl.type}: its use must determine the type it concerns"
            else assignments := assignments.push (id, level)
        pure assignments
    finally unjustifiedObligations.set obligations
  -- Keep only the universe equations. The actual proof is elaborated normally, with its own
  -- messages, auxiliaries and info trees. On failure, preserve the probe's original errors.
  saved.restore (restoreInfo := true)
  for (id, level) in assignments do assignLevelMVar id level
  return ← instantiateMVars type

/-- The include-then-prune binders in scope, by name. -/
def prunableBinders (env : Environment) : Array Name :=
  (conditionalBindersIn env).filterMap fun b =>
    if b.mode == .includeThenPruneIfUnused then some b.binder else none

/-- Of the section variables `binders`, those the declaration `info` takes as parameters but
neither states nor proves with. -/
def unusedBinders (info : ConstantInfo) (binders : Array Name) : MetaM (Array Name) := do
  let some value := info.value? (allowOpaque := true) | return #[]
  -- Recovery can erase a citation the source still uses. The ordinary pass
  -- needs that instance to diagnose the original proof at its source.
  if info.type.hasSyntheticSorry || value.hasSyntheticSorry then return #[]
  Meta.lambdaTelescope value fun xs body => do
    let types ← xs.mapM Meta.inferType
    let conclusion ← instantiateMVars (← Meta.inferType body)
    let mut unused := #[]
    for x in xs, i in [0:xs.size] do
      let decl ← x.fvarId!.getDecl
      unless binders.contains decl.userName do continue
      let later := types.extract (i + 1) types.size
      unless body.containsFVar x.fvarId! || conclusion.containsFVar x.fvarId! ||
          later.any (·.containsFVar x.fvarId!) do
        unused := unused.push decl.userName
    return unused

/-- Whether instance synthesis finds `type` without the local instances `without`. -/
def synthesizedWithout (without : Array FVarId) (type : Expr) : MetaM Bool :=
  withReader (fun ctx => { ctx with
      localInstances := ctx.localInstances.filter (!without.contains ·.fvar.fvarId!) }) do
    try pure (← Meta.synthInstance? type).isSome catch _ => pure false

open Command in
/-- Of the section variables `binders`, those that global instances provide from the others, as a
discharge does (`ArtaReader.Theories`): each is checked without itself or those found before it among
the local instances, so that two discharges from each other remove one binder, not both. Only a
proposition is provided so: a notion's instance stays where the theorem uses it. -/
def providedBinders (binders : Array Name) : CommandElabM (Array Name) :=
  runTermElabM fun vars => do
    let mut removed : Array FVarId := #[]
    let mut found := #[]
    for x in vars do
      let decl ← x.fvarId!.getDecl
      unless binders.contains decl.userName do continue
      -- A notion's instance is data that a statement may mention, which Lean's header then takes
      -- from the local instance: it is kept, and an importer of the discharge gets it from there.
      unless ← Meta.isProp decl.type do continue
      let without := removed.push decl.fvarId
      let provided ← synthesizedWithout without decl.type
      if provided then
        removed := without
        found := found.push decl.userName
    return found

/-- `cmd` with the section variables `names` omitted. -/
def omitting (names : Array Name) (cmd : Syntax) : MacroM Syntax := do
  if names.isEmpty then return cmd
  let ids : Array (TSyntax [`ident, ``Lean.Parser.Term.instBinder]) :=
    names.map fun n => ⟨(Lean.mkIdent n).raw⟩
  return (← `(command| omit $ids* in $(⟨cmd⟩))).raw

open Command in
/-- The theorem `id` names, declared by a command just elaborated, with Lean's root
qualification, visibility and macro scopes. -/
def declaredTheorem? (id : Syntax) : CommandElabM (Option ConstantInfo) := do
  let some name ← DeclarationNames.declarationName? id | return none
  return (← getEnv).find? name

open Command in
/-- Elaborate `cmd`, which declares the theorem `id`, keeping of the include-then-prune binders
in scope exactly those it uses and no global instance provides, in two passes. -/
def elabPruning (id : Syntax) (cmd : Syntax) : CommandElabM Unit := do
  let binders := prunableBinders (← getEnv)
  if binders.isEmpty then return ← elabCommand cmd
  let provided ← providedBinders binders
  let first ← liftMacroM <| omitting provided cmd
  let saved ← get
  let obligations ← unjustifiedObligations.get
  let unused ← try
      withScope (fun sc => { sc with opts := firstPassOptions sc.opts }) (elabCommand first)
      match ← declaredTheorem? id with
      | some info => liftTermElabM (unusedBinders info binders)
      | none => pure #[]
    finally
      set saved
      unjustifiedObligations.set obligations
  elabCommand (← liftMacroM <| omitting (provided ++ unused) cmd)

/-- A statement as the heading elaborator is about to declare it: its heading, its decided
parameters, and the proposition its conclusion states. -/
structure Statement where
  heading : Heading
  parameters : Array Preamble.Parameter
  conclusion : Term
  deriving Inhabited

/-- A hook on a statement whose conclusion's formula is of a registered syntax kind, as a
structure phrase is: it declares what the heading declares instead of the theorem,
which `@[heading_lowering]` must then lower the same. -/
abbrev ConclusionHook := Statement → Command.CommandElabM Unit

/-- `@[conclusion_hook kind]`: how a statement whose conclusion's formula is of the syntax kind
`kind` elaborates (`ConclusionHook`). -/
initialize conclusionHookAttribute : KeyedDeclsAttribute ConclusionHook ←
  unsafe KeyedDeclsAttribute.init {
    name := `conclusion_hook
    descr := "how a ArtaReader statement whose conclusion is of this kind elaborates"
    valueTypeName := ``ConclusionHook
    evalKey := fun _ stx => syntaxNodeKindOfAttrParam `Arta stx
  }

/-- How a heading whose body is of a registered syntax kind elaborates, as a definition's
 or a cited theorem's. -/
abbrev HeadingElab := Heading → Command.CommandElabM Unit

/-- `@[heading_elab kind]`: how a heading whose body is of the syntax kind `kind` elaborates
(`HeadingElab`). -/
initialize headingElabAttribute : KeyedDeclsAttribute HeadingElab ←
  unsafe KeyedDeclsAttribute.init {
    name := `heading_elab
    descr := "how a ArtaReader heading whose body is of this kind elaborates"
    valueTypeName := ``HeadingElab
    evalKey := fun _ stx => syntaxNodeKindOfAttrParam `Arta stx
  }

/-! ## Elaborating a statement -/

open Command

/-- The heading's modifiers, with its number's reference if it has one, and the conventions its
statement cites (`withConventions`). -/
def Heading.modifiersWithReference (h : Heading) : Syntax :=
  let modifiers := withConventions h.modifiers h.body
  match h.number? with
  | some number => withReference modifiers number
  | none => modifiers

/-- The command declaring `decl`, an ordinary declaration's body, with the heading's modifiers
and source range. The shared constructor retains declaration and modifier ranges without
changing an authored RHS (including the first RHS of a mutual definition). -/
def Heading.declare (h : Heading) (decl : Syntax) : Syntax :=
  declarationWithSource h.stx h.modifiersWithReference decl

/-- The items of a statement's preamble. -/
def preambleItems (body : Syntax) : CommandElabM (Array Preamble.Item) := do
  let sentences := body[0].getArgs
  liftTermElabM do
    let items ← sentences.mapM fun s => Preamble.sentenceItems s
    return items.flatten

/-- The section variables, by the names their binders give them, that the statement with the
decided `parameters` and the proposition `conclusion` uses once elaborated, with every section
variable the type of a used one mentions: Lean's own rule for the section variables a theorem
takes, which sees what a fixed name or notation brings in. `none` where no binder
depends on it, and where the statement does not elaborate; its own elaboration reports why. -/
def sectionVariablesUsed (parameters : Array Preamble.Parameter) (conclusion : Term) :
    CommandElabM (Option NameSet) := do
  if (conditionalBindersIn (← getEnv)).all (·.mode != .includeIfDependenciesUsed) then
    return none
  let scope ← getScope
  let ids ← scope.varDecls.flatMapM getBracketedBinderIds
  runTermElabM fun _ => do
    let saved ← saveState
    let ctx ← read
    try
      let sections := (ids.zip scope.varUIds).filterMap fun (id, uid) =>
        (ctx.sectionFVars.find? uid).map (id, ·)
      let binders ← parameters.mapM fun p => liftMacroM p.binder
      let prop : Term ← if binders.isEmpty then pure conclusion
        else `(∀ $binders*, $conclusion)
      let e ← Term.withoutErrToSorry do
        let e ← Term.elabType prop
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      let mut used := (collectFVars {} e).fvarSet
      for (_, x) in sections.reverse do
        if used.contains x.fvarId! then
          let type ← instantiateMVars (← Meta.inferType x)
          used := (collectFVars { fvarSet := used } type).fvarSet
      return some <| sections.foldl (init := {}) fun found (id, x) =>
        if used.contains x.fvarId! then found.insert id else found
    catch _ => return none
    finally saved.restore (restoreInfo := true)

/-- Declare the statement under its heading: a theorem with the decided parameters and the
conclusion's proposition, its value the `Proof` block; or, for a conjecture, the proposition as a
definition. The conditional binders the statement includes are included (`includedBinders`). -/
def declareStatement (s : Statement) : CommandElabM Unit := do
  let h := s.heading
  let binders ← liftMacroM <| s.parameters.mapM (·.binder)
  let binderStx : Array Syntax := binders.map (·.raw)
  let typeStx : Syntax := s.conclusion
  let decl : Syntax ← if h.kind == .conjecture then do
      if let some proof := h.proof? then
        throwErrorAt proof[0][0] "a conjecture has no proof: state it as a Theorem to prove it"
      let prop : Term ← if binders.isEmpty then pure s.conclusion
        else `(∀ $binders*, $(s.conclusion))
      let declId : TSyntax ``Lean.Parser.Command.declId := ⟨h.declId⟩
      let generated ← `(command| def $declId:declId : Prop := $prop)
      pure generated.raw[1]
    else do
      let some proof := h.proof?
        | throwErrorAt h.word m!"{h.kind.word} {h.name.getId} needs its proof: write `Proof` \
            on the line after the statement, then the proof"
      let value := proofValue proof
      let proofTerm ← liftMacroM <| Term.expandWhereDeclsOpt value[3] value[1]
      let type := mkNode `Arta.Theorems.citationUniverses #[typeStx, proofTerm]
      let sig := mkNode ``Lean.Parser.Command.declSig #[mkNullNode binderStx,
        mkNode ``Lean.Parser.Term.typeSpec #[mkAtom ":", type]]
      pure (mkNode ``Lean.Parser.Command.theorem #[Syntax.atom h.word.getHeadInfo "theorem",
        h.declId, sig, value]).raw
  let cmd := h.declare decl
  let used? ← sectionVariablesUsed s.parameters s.conclusion
  let included := includedBinders (← getEnv) (binderStx.push typeStx) used?
  let cmd ← if included.isEmpty then pure cmd
    else
      let ids := included.map Lean.mkIdent
      let cmd ← `(command| include $ids* in $(⟨cmd⟩))
      -- A standing supposition joins every theorem that uses its variables, whether or not the
      -- proof uses it, so Lean's advice to omit it does not apply.
      if (conditionalBindersIn (← getEnv)).any fun b =>
          b.mode == .includeIfDependenciesUsed && included.contains b.binder then
        pure (← `(command| set_option linter.unusedSectionVars false in $cmd)).raw
      else pure cmd.raw
  withMacroExpansion h.stx cmd do
    if h.kind == .conjecture then elabCommand cmd else elabPruning h.name cmd

/-- Refuse a proof written in the statement (`ProofArguments`, under `arta.formula.proofs`):
the statement, its decided parameters and its conclusion, is elaborated once more as one
proposition, only to read what its identifiers refer to, and forgotten; an error there is left to
the theorem's own elaboration, but not a limit, which that one may not reach. -/
def refuseProofsInStatement (h : Heading) (parameters : Array Preamble.Parameter)
    (conclusion : Term) : CommandElabM Unit := do
  unless ← ProofArguments.enabled do return
  let found? ← runTermElabM fun _ => do
    let saved ← saveState
    let found? ← Unanswered.trial? do
      let binders ← parameters.mapM fun p => liftMacroM p.binder
      let prop : Term ← if binders.isEmpty then pure conclusion
        else `(∀ $binders*, $conclusion)
      let (_, found?) ← ProofArguments.withRefusal h.body do
        discard <| Term.elabType prop
        Term.synthesizeSyntheticMVarsNoPostponing
      return found?
    saved.restore (restoreInfo := true)
    return found?.join
  if let some (ref, why) := found? then
    logErrorAt ref m!"{why}\n\n{ProofArguments.advice}"

/-- A statement, whether proved here or cited, never starts with `Then`, and after a preamble its
conclusion always does (`Preamble.missingThen?`). -/
def refuseThenOpening (body : Syntax) : CommandElabM Unit := do
  if let some (ref, why) := Preamble.openingProblem? (← getFileMap).source body then
    throwErrorAt ref why

/-- Elaborate a heading whose body is a statement: decide its parameters (`Preamble.decide`),
refuse proofs written in it (`refuseProofsInStatement`), then hand it to the conclusion hook its
formula's kind has, or declare it (`declareStatement`). -/
def elabStatementHeading (h : Heading) : CommandElabM Unit := do
  refuseThenOpening h.body
  -- A statement cites its conventions in its words, where a reader sees them.
  if let some attr := h.modifiers.find? (·.isOfKind ``Arta.Junk.junkConventionAttr) then
    throwErrorAt attr "a statement cites a convention in its conclusion, where a reader sees it: \
      write `Then, under <convention>, q`, not `@[junk_convention …]`"
  let items ← preambleItems h.body
  let parameters ← runTermElabM fun _ => Preamble.decide items
  recordPreamble h.body parameters
  -- After a noted fact, the conclusion is written in its scope, as each later parameter's type is
  -- (`Preamble.parametersAndNoted`).
  let conclusion ← liftMacroM do
    Preamble.notedConclusion items (← Preamble.conclusionTerm h.body[1])
  refuseProofsInStatement h parameters conclusion
  let s := { heading := h, parameters, conclusion }
  let formula := Preamble.conclusionBody h.body[1]
  match conclusionHookAttribute.getValues (← getEnv) formula.getKind with
  | hook :: _ => hook s
  | [] => declareStatement s

/-- Elaborate a heading: by the elaborator its body's kind has (`@[heading_elab]`), a statement
by `elabStatementHeading`. -/
@[command_elab resultHeading, command_elab definitionHeading]
def elabHeading : CommandElab := fun stx => do
  let some h := Heading.ofSyntax? stx | throwUnsupportedSyntax
  withRef h.word refuseSkippedKernel
  if h.kind == .exercise && h.proof?.isNone then
    throwErrorAt h.word "an exercise is written with its proof"
  match headingElabAttribute.getValues (← getEnv) h.body.getKind with
  | elaborator :: _ => elaborator h
  | [] =>
    if h.body.getKind == ``statement then elabStatementHeading h
    else throwErrorAt h.body m!"no elaborator is registered for {h.body.getKind}"
  if stx.isOfKind ``resultHeading then DeclarationNames.indexIdentification stx

initialize CitationLinter.install (fun stx => (Heading.ofSyntax? stx).isSome) Cited.isCitedClass

end Arta.Theorems
