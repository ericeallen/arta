import ArtaReader.Applications
import ArtaReader.Counterparts
import ArtaReader.Meaning
import ArtaReader.ReadText

/-!
# What a book's Lean setup may do

A corpus file is definitions, theorems and proofs, and besides them Lean setup: imports, plumbing
`variable`s and options, which the renderer folds away (the specification, §1). Since the reader never
sees it, the setup of an ArtaReader book or chunk may hold nothing that changes what the text says:

- **No hidden premise.** `include` makes a variable a parameter of every theorem after it,
  which no statement shows; it is refused for any variable that is not an instance. What a
  theorem may take from the setup otherwise is checked with its statement
  (`ArtaReader.StatementCheck`, `ArtaReader.Plumbing`).
- **Only what the lists name.** A book writes the commands of `setupCommands` and the attributes of
  `setupAttributes`, and no other. So it changes no syntax, runs no code while it is elaborated,
  registers nothing that a justification would use unnamed, and does not stop before its end,
  with a command that nobody thought of either. New notation comes from a definition's left side,
  a structure's `written` clause or the Almanac, and a fact that a justification uses is named in it,
  `by simp [foo]`. A draft may write any other that does not change how formulas are read
  (`rereadsFormulas`). The options that a book or a draft may set are those of `setupOptions`, so that none
  makes Lean read a formula in another way.
- **One meaning for each symbol.** What already has a meaning is not given another, whatever the
  command, and no formula uses it in another (`ArtaReader.Meaning`). An instance of a class that no book
  defines is about a notion of a book. All but the last holds in a draft too.
- **No Lean helper (D2(a)).** A book declares no result proved in Lean rather than in ArtaReader,
  above its `arta_book` or below: no `theorem` or `lemma`, and no `def`, `abbrev`, `instance` or
  `opaque` whose type is a proposition, unless its proof is ArtaReader text. A Lean term proves its
  statement out of the reader's sight, a case split as `| 0 => … | n + 1 => …` or an induction as
  a recursion, and only its axioms would be checked. Data may need a proof, as an instance of a class
  with laws does; the verdict names each that holds one (`dataProvedIn`). And an ArtaReader proof ends
  with its last sentence, with no Lean `where` after it.
- **Everything in its place.** A result stands below the `arta_book` of its file, in the namespace
  that it declares, and the file closes every scope that it opens, so that no part of a book is read
  as something else, and none is cut off without a word.

`Known.after` reads one command, in its scope, and adds each refusal with the modules it applies
to (`Applies`): what a chunk may do that a book may not. The linter `linter` reports them in a
book or chunk, for every command of the file, what stands above its `arta_book` or `arta_chunk` too, so
that such a file is not built. `arta-lean check` reads them again from the parse tree, so that no option
or `#guard_msgs` hides one from the reader.
-/

namespace Arta.Setup

open Lean Elab Command Meta

/-- The files a refusal applies to. -/
inductive Applies where
  /-- Every file: a book, a chunk and a draft. -/
  | file
  /-- Every ArtaReader book and every Almanac chunk. -/
  | library
  /-- A book and a draft, not a chunk: what the symbols of a text mean. The Almanac adapts
  Mathlib, and so may do what a book may not. -/
  | text
  /-- A book alone. -/
  | book
  deriving BEq, Inhabited, Repr

/-- One refusal of a command of the setup: where, why with what to write instead, and the
files it applies to. -/
structure Refusal where
  ref : Syntax
  message : String
  applies : Applies
  /-- The instance that gives a second meaning, if the refusal is for that. -/
  gift? : Option Name := none
  /-- Why the check could not tell, if it could not. The file then has no verdict. -/
  unanswered : Option Unanswered := none
  deriving Inhabited

/-- `refusal` as a diagnostic, which says whether it is an answer. -/
def Refusal.messageData (refusal : Refusal) : MessageData :=
  refusal.unanswered.elim refusal.message (·.tagMessage refusal.message)

/-- Whether `refusal` applies in a file recorded as `kind`, a draft if it is none. An external chunk has no
setup checks (`includeRefusals` among them): v0.4.3 asks its reader's consent instead. -/
def Refusal.appliesTo (refusal : Refusal) : Option Prerequisites.LibraryKind → Bool
  | some .book => true
  | some .chunk => refusal.applies == .file || refusal.applies == .library
  | some .externalChunk => false
  | none => refusal.applies == .file || refusal.applies == .text

/-! ## No hidden premise -/

/-- The refusals of `include x …`: each named variable that is not an instance, whose type is
then a premise of every theorem after it that no statement shows. -/
def includeRefusals (cmd : Syntax) : CommandElabM (Array Refusal) := do
  unless cmd.isOfKind ``Lean.Parser.Command.include do return #[]
  let names := cmd[1].getArgs
  runTermElabM fun xs => do
    let mut found := #[]
    for name in names do
      let some x ← xs.findM? fun x => return (← x.fvarId!.getUserName).eraseMacroScopes ==
          name.getId.eraseMacroScopes
        | continue
      let type ← instantiateMVars (← inferType x)
      if (← isClass? type).isSome then continue
      let shown := (← ppExpr type).pretty 1000
      found := found.push {
        ref := name, applies := .library
        message := s!"`include {name.getId}` makes `{name.getId} : {shown}` a premise of every \
          theorem after it, which the reader never sees: state it, `Suppose {shown}` in a \
          statement or `Throughout, suppose {shown}`, and write no `include`; only an instance \
          variable may be included" }
    return found

/-! ## What a book's setup may write -/

/-- The commands that a book may write: its own sentences, and the setup that Lean needs. It is a list
of what is allowed, so that a command nobody thought of is refused. Some are judged further by
what they do: an `instance`, by what it gives a meaning (`meaningRefusals`); a `theorem`, by its proof
(`helperRefusals`); an `axiom`, by the axioms that each proof rests on; an `include`, by its variable
(`includeRefusals`); an option, by its own list (`setupOptions`); and a `universe`, which no book needs, by
the check of its spelling. -/
def setupCommands : List SyntaxNodeKind := [
  -- The book and its sentences.
  ``Prerequisites.artaBook, ``Theorems.resultHeading, ``Theorems.definitionHeading,
  ``Theorems.numberedTheorem, ``Standing.throughout, ``Theories.adaptorLine,
  ``Counterparts.artaCounterparts, ``Application.declareApplication, ``Application.adoptApplication,
  ``Identification.adoptIdentification,
  -- Declarations: `def`, `abbrev`, `structure`, `class`, `inductive`, `instance`, `opaque`, `theorem`.
  ``Lean.Parser.Command.declaration,
  -- The reader's own directives: the results of a library that no text transcribes, and Lean's theorem about the
  -- cases of a definition.
  ``Transcription.transcriptionsComplete, ``realizeCases,
  -- Names and variables in scope.
  ``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
  ``Lean.Parser.Command.open, ``Lean.Parser.Command.export, ``Lean.Parser.Command.variable,
  ``Lean.Parser.Command.include, ``Lean.Parser.Command.omit, ``Lean.Parser.Command.universe,
  ``Lean.Parser.Command.set_option, ``Lean.Parser.Command.attribute,
  -- What a reader of the file sees and Lean does not.
  ``Lean.Parser.Command.moduleDoc, ``Lean.Parser.Command.check, ``Lean.Parser.Command.eoi]

/-- The attributes that a book may write, a list of what is allowed as `setupCommands` is. Each has the word
that the text has for it (`attributeName`). -/
def setupAttributes : List Name := [
  -- How a notion is written, cited or numbered.
  `phrase, `ref, `case_name, `premise_name, `operation, `application_domain, `transcribes,
  -- What the checks of a book ask of it.
  `junk_condition, `junk_ok, `degenerate_witness, `fills_proofs,
  -- An instance, judged by what it gives a meaning; how far Lean unfolds a definition; and the
  -- equations that a definition by a property has.
  `instance, `inherits_structure, `instance_reducible, `reducible, `eqns]

/-- The options that a text may set, each with those whose names begin with it: a list of what is allowed, as
`setupCommands` is. They can make Lean stop, or change only what it prints or adds beside the text. With any
other, Lean could read a formula in another way. The verdict names each `arta.…` that turns a check off. -/
def setupOptions : List Name := [
  `maxHeartbeats, `maxRecDepth, `synthInstance.maxHeartbeats, `synthInstance.checkSynthOrder, `genCtorIdx,
  `linter, `pp, `trace, `profiler, `diagnostics, `arta]

/-- The limits among them that a text may raise above Lean's defaults, and not lower: an overloaded sign whose
first reading stops at one of them takes its second. -/
def raisedLimits : List BudgetFloor :=
  [maxRecDepth, synthInstance.maxHeartbeats].map ({ option := ·, zeroIsUnlimited := true })

/-- The first keyword of the command `cmd`, after its documentation, attributes, modifiers and
`local` or `scoped`: `macro_rules`, `notation`, `instance`. -/
partial def leadingKeyword (cmd : Syntax) : Option String :=
  if cmd.isOfKind ``Lean.Parser.Command.docComment || cmd.isOfKind ``Lean.Parser.Term.attributes ||
      cmd.isOfKind ``Lean.Parser.Term.attrKind ||
      cmd.isOfKind ``Lean.Parser.Command.declModifiers then none
  else if cmd.isAtom then some cmd.getAtomVal.trimAscii.toString
  else cmd.getArgs.findSome? leadingKeyword

/-- The word by which a text gives the attribute `attr`: `application_domain`, though Lean calls that
attribute `applicationDomainAttr`. -/
def attributeName (attr : Syntax) : Name :=
  if attr.isOfKind ``Lean.Parser.Attr.simple then attr[0].getId.eraseMacroScopes
  else .mkSimple ((leadingKeyword attr).getD attr.getKind.toString)

/-- An attribute that a command gives or removes: where, its name, and whether it is removed
(`attribute [-simp] foo`). -/
structure AttributeUse where
  ref : Syntax
  name : Name
  erased : Bool
  deriving Inhabited

/-- The attributes that the command `cmd` gives or removes, in `attribute [a, -b] x` and in every
`@[a]` of a declaration. -/
partial def attributeUses (cmd : Syntax) : Array AttributeUse :=
  if cmd.isOfKind ``Lean.Parser.Command.eraseAttr then
    #[{ ref := cmd, name := cmd[1].getId.eraseMacroScopes, erased := true }]
  else if cmd.isOfKind ``Lean.Parser.Term.attrInstance then
    #[{ ref := cmd, name := attributeName cmd[1], erased := false }]
  else cmd.getArgs.flatMap attributeUses

/-- The declared name of a declaration command `decl`, its `declId`'s identifier, if it has one. -/
def declaredIdent? (decl : Syntax) : Option Syntax :=
  (decl.find? (·.isOfKind ``Lean.Parser.Command.declId)).map (·[0])

/-- Parts of an ordinary `Lean.Parser.Command.declaration`: its `declModifiers`, inner
declaration body, leading keyword (`def`, `theorem`, `instance`, ...), and optional declared
identifier. -/
def declarationHeader? (cmd : Syntax) : Option (Syntax × Syntax × String × Option Syntax) := do
  guard (cmd.isOfKind ``Lean.Parser.Command.declaration && cmd.getNumArgs ≥ 2)
  let modifiers := cmd[0]
  let declBody := cmd[1]
  let fallbackKw := match declBody.getKind with | .str _ s => s | _ => "decl"
  let keyword := (leadingKeyword declBody).getD fallbackKw
  let name? :=
    if declBody.getNumArgs ≥ 2 && declBody[1].isOfKind ``Lean.Parser.Command.declId &&
        declBody[1].getNumArgs > 0 && declBody[1][0].isIdent then
      some declBody[1][0]
    else if declBody.isOfKind ``Lean.Parser.Command.instance then
      if declBody.getNumArgs ≥ 4 && declBody[3].getNumArgs > 0 &&
          declBody[3][0].isOfKind ``Lean.Parser.Command.declId &&
          declBody[3][0].getNumArgs > 0 && declBody[3][0][0].isIdent then
        some declBody[3][0][0]
      else none
    else declaredIdent? declBody
  return (modifiers, declBody, keyword, name?)

/-- The declared namespace identifier of a `Lean.Parser.Command.namespace` command. -/
def namespaceName? (cmd : Syntax) : Option Name :=
  if cmd.isOfKind ``Lean.Parser.Command.namespace && cmd.getNumArgs ≥ 2 && cmd[1].isIdent then
    some cmd[1].getId
  else none

/-! ## No Lean helper (D2(a)) -/

/-- The first tactic of a tactic block, past its sequence nodes. -/
private partial def firstTactic? (stx : Syntax) : Option Syntax :=
  if stx.isAtom || stx.isMissing then none
  else if #[nullKind, ``Lean.Parser.Tactic.tacticSeq, ``Lean.Parser.Tactic.tacticSeq1Indented,
      ``Lean.Parser.Tactic.tacticSeqBracketed].contains stx.getKind then
    stx.getArgs.findSome? firstTactic?
  else some stx

/-- Whether the proof of `lowered` is ArtaReader text: it begins with a sentence. -/
def isArtaProof (env : Environment) (lowered : Theorems.Lowered) : Bool :=
  lowered.block?.any fun block => (firstTactic? block).any (isSentenceSyntax env)

/-- The refusal of the `where`, `termination_by` or `decreasing_by` that Lean takes after the value of a
declaration, where the value is an ArtaReader proof: the proof ends with its last sentence, as the
grammar has it for the proof under a heading (`Theorems.proof`). -/
def suffixRefusals (cmd : Syntax) : CommandElabM (Array Refusal) := do
  let env ← getEnv
  return (Theorems.lower env cmd).filterMap fun lowered => do
    guard (isArtaProof env lowered)
    let parts ← Theorems.proofSyntaxParts? lowered.value
    let suffix ← #[parts.terminationSuffix, parts.whereDecls].find? (·.getPos?.isSome)
    return { ref := suffix, applies := .file
             message := "an Arta proof ends with its last sentence, so no `where`, `termination_by` or \
               `decreasing_by` may follow it. State a helper before this result, as a `Lemma` with its \
               proof in ArtaReader sentences" }

/-- The Lean declaration commands that may declare a result: `theorem`, Mathlib's `lemma` and
`alias`, and `def`, `abbrev`, `instance` and `opaque`, which declare one when their type is a
proposition. -/
def declaresResults (cmd : Syntax) : Bool :=
  cmd.isOfKind `lemma || leadingKeyword cmd == some "alias" ||
    let decl := Theorems.declaration cmd
    decl.isOfKind ``Lean.Parser.Command.declaration &&
      #[``Lean.Parser.Command.theorem, ``Lean.Parser.Command.definition,
        ``Lean.Parser.Command.abbrev, ``Lean.Parser.Command.instance,
        ``Lean.Parser.Command.opaque].contains decl[1].getKind

/-- The constants that the command `cmd` declares by its own text, in the order of their names: those
whose declaration lies in it. `before` is the environment that it was read in. -/
def declaredBy (before : Environment) (cmd : Syntax) : CommandElabM (Array ConstantInfo) := do
  let (some start, some stop) := (cmd.getPos?, cmd.getTailPos?) | return #[]
  let fileMap ← getFileMap
  let (start, stop) := (fileMap.toPosition start, fileMap.toPosition stop)
  let le (a b : Position) : Bool := a.line < b.line || (a.line == b.line && a.column ≤ b.column)
  let mut found := #[]
  for (name, info) in (← getEnv).constants.map₂.toList do
    if before.constants.map₂.contains name then continue
    let some ranges ← findDeclarationRanges? name | continue
    if le start ranges.range.pos && le ranges.range.endPos stop then found := found.push info
  return found.qsort (·.name.toString < ·.name.toString)

/-- The results that a book declares and does not prove in ArtaReader text (see the module's
description), judged for each constant the command declares: a `where` helper of a theorem
proved in ArtaReader is a result of its own. `before` is the environment that `cmd` was read in. -/
def leanResults (before : Environment) (cmd : Syntax) : CommandElabM (Array Name) := do
  let env ← getEnv
  -- Above its `arta_book` a file has not yet said what it is.
  let kind := Prerequisites.libraryKindOf env
  unless declaresResults cmd && (kind.isNone || kind == some .book) do return #[]
  let fileMap ← getFileMap
  -- Where the names of the declarations the command proves in ArtaReader are written.
  let inArta := (Theorems.lower env cmd).filterMap fun lowered =>
    if isArtaProof env lowered then lowered.name.getPos?.map fileMap.toPosition else none
  (← declaredBy before cmd).filterMapM fun info => do
    unless ← liftTermElabM (Prerequisites.provesResult info) do return none
    let some ranges ← findDeclarationRanges? info.name | return some info.name
    return if inArta.contains ranges.selectionRange.pos then none else some info.name

/-- The refusals of a book's results with a proof in Lean (`leanResults`). -/
def helperRefusals (before : Environment) (cmd : Syntax) : CommandElabM (Array Refusal) := do
  return (← leanResults before cmd).map fun name =>
    { ref := (declaredIdent? cmd).getD cmd, applies := .book
      message := s!"a book holds no result proved in Lean: `{privateToUserName name.eraseMacroScopes}` is not \
        proved by ArtaReader text, so its proof's steps, a case split or an induction among them, \
        are out of the reader's sight, and only its axioms would be checked. Write it as a \
        `Lemma` with its proof in ArtaReader sentences" }

/-- The data that the command `cmd` declares in Lean whose value holds a proof, as an instance of a class
with laws does. A step may take the proof out of it, and the text does not show it: so the verdict
names each. -/
def dataProvedIn (before : Environment) (cmd : Syntax) : CommandElabM (Array Name) := do
  unless declaresResults cmd do return #[]
  (← declaredBy before cmd).filterMapM fun info => liftTermElabM do
    unless (← Prerequisites.kindOf info.name) == .proofData do return none
    return if ← Prerequisites.holdsProof info then some info.name else none

/-! ## Everything in its place -/

/-- The refusal of a result that is not in its book. A result stands below `arta_book` or `arta_chunk`, and
its name is in the namespace that the line declares. What Lean declares above the line is setup, and
below it a book's own too. -/
def placeRefusals (cmd : Syntax) : CommandElabM (Array Refusal) := do
  unless Theorems.isDeclaration cmd do return #[]
  let env ← getEnv
  let isLean := cmd.isOfKind ``Lean.Parser.Command.declaration
  if isLean && (Prerequisites.libraryKindOf env).isNone then return #[]
  let here ← getCurrNamespace
  -- A declaration without a name of its own, as an instance, is named in the namespace at hand.
  let name := match declaredIdent? cmd with
    | some ident =>
      let name := ident.getId.eraseMacroScopes
      if (`_root_).isPrefixOf name then name.replacePrefix `_root_ .anonymous else here ++ name
    | none => here
  if Prerequisites.inBookNamespace env name then return #[]
  return #[{ ref := (declaredIdent? cmd).getD cmd, applies := if isLean then .book else .library
             message := s!"`{name}` is not in the book: what a book states stands below its `arta_book`, in \
               the namespace where that line is. Move it there, or move `arta_book` above it" }]

/-- The refusal of a scope that is open where the file ends: a file closes each one that it opens, so
that a book which was cut off does not pass for a whole one. -/
def scopeRefusals (cmd : Syntax) : CommandElabM (Array Refusal) := do
  unless cmd.isOfKind ``Lean.Parser.Command.eoi do return #[]
  let inner :: outer :: _ := (← get).scopes | return #[]
  let (kind, name) := if inner.currNamespace != outer.currNamespace then
      ("namespace", s!" {inner.currNamespace}") else
      ("section", if inner.header.isEmpty then "" else s!" {inner.header}")
  return #[{ ref := cmd, applies := .library
             message := s!"the file ends inside `{kind}{name}`: a book closes every scope that it opens. Write \
               `end{name}` after its last result, or restore what is missing" }]

/-! ## Only what the lists name -/

/-- The kinds of syntax that a formula may have in `env`. -/
def formulaKinds (env : Environment) : NameSet :=
  [`term, `binderPred].foldl (init := {}) fun kinds category =>
    match Parser.getParserCategory? env category with
    | some category => category.kinds.foldl (fun kinds kind _ => kinds.insert kind) kinds
    | none => kinds

/-- Whether formulas are read in another way in `after` than in `before`: they have a new form, or a form
that they had is given another macro or elaborator, as `local macro_rules` gives `<`, or loses one; or an instance,
which said what a sign means, is taken away; or a numeral of no stated type is given another. -/
def rereadsFormulas (before after : Environment) : Bool :=
  let known := formulaKinds before
  let changes {γ : Type} (readings : KeyedDeclsAttribute γ) : Bool :=
    known.any fun kind => (readings.getEntries before kind).length != (readings.getEntries after kind).length
  let found (env : Environment) := (instanceExtension.getState env).instanceNames
  (formulaKinds after).any (!known.contains ·) || changes macroAttribute || changes Term.termElabAttribute ||
    (defaultInstanceExtension.getEntries before).length != (defaultInstanceExtension.getEntries after).length ||
    (found before).foldl (init := false) fun lost name _ => lost || !(found after).contains name

/-- What a text writes instead of a command that begins with `keyword` and is not on the list, and why it may not have
the command, if that is not what it is for most of them. `rereads` tells whether the command changes how formulas are
read. -/
def commandAdvice (keyword : String) (rereads : Bool) : Option String × String :=
  if keyword == "#exit" then (some "Lean reads nothing after it", "Delete the line")
  else if keyword.startsWith "#" then (none, "Delete the line, or try it in a draft")
  else (none, if rereads then "New notation comes from a definition's left side, as `E(a, T)` or `T is diagonalizable`, \
    from a structure's `written` clause, or from the Almanac" else "Delete the line")

/-- What a text writes instead of the attribute `use` of the command `cmd`, which is not on the list. -/
def attributeAdvice (cmd : Syntax) (use : AttributeUse) : String :=
  let without := if use.erased then s!"Delete `{(Binders.written? cmd).getD s!"attribute [-{use.name}]"}`" else "Leave it out"
  if use.name != `simp then without
  else s!"{without}, and name what each reason uses, as `by {if use.erased then "simp only" else "simp"} [foo]` does"

/-- The refusals of a command or an attribute that is not on the lists (`setupCommands`,
`setupAttributes`): in a book, and in a draft too where it changes how formulas are read. A command
that declares a result is `helperRefusals`' to judge. -/
def listRefusals (before : Environment) (cmd : Syntax) : CommandElabM (Array Refusal) := do
  let rereads := rereadsFormulas before (← getEnv)
  let (applies, who, does) := if rereads then
      (Applies.text, "a text", "it changes how formulas are read, without a word in the text") else
      (Applies.book, "a book", "it could change what the text says, or what a proof uses, without a word in the text")
  let command := if setupCommands.contains cmd.getKind || declaresResults cmd then #[] else
    let keyword := (leadingKeyword cmd).getD cmd.getKind.toString
    let (why?, advice) := commandAdvice keyword rereads
    -- What a command that begins with `#` prints is no part of the text.
    let why := if keyword.startsWith "#" then why?.elim "" (s!": {·}") else s!": {does}"
    #[(cmd, s!"write `{keyword}`{why}. {advice}")]
  let attributes := (attributeUses cmd).filterMap fun use =>
    if !use.erased && setupAttributes.contains use.name then none else
    let what := if use.erased then "take away" else "give"
    some (use.ref, s!"{what} the attribute `{use.name}`: {does}. {attributeAdvice cmd use}")
  return (command ++ attributes).map fun (ref, message) => { ref, applies, message := s!"{who} may not {message}" }

/-- An option that a text sets: where, its name, its value if that is a number, whether it is set inside a
formula, and all that is written to set it, without an `in` and what follows that. -/
structure OptionUse where
  ref : Syntax
  name : Name
  number? : Option Nat
  inFormula : Bool
  written : Syntax
  deriving Inhabited

/-- The tactics that set an option for the steps after their `in`: Lean's, and that of a `grind` or `sym` block. -/
def optionTactics : List SyntaxNodeKind := [``Lean.Parser.Tactic.set_option, ``Lean.Parser.Tactic.Grind.setOption]

/-- The option that `stx` sets: as a command, for the term or tactic after its `in`, or with Mathlib's
`sudo set_option`. -/
def optionUse? (stx : Syntax) : Option OptionUse := do
  let parts := stx.getArgs
  let isWord (word : String) (part : Syntax) : Bool := part.isAtom && part.getAtomVal.trimAscii.toString == word
  let ref ← parts[(← parts.findIdx? (isWord "set_option")) + 1]?
  return { ref, name := ref.getId.eraseMacroScopes, number? := parts.findSome? (·.isNatLit?)
           inFormula := parts.any (isWord "in") && !optionTactics.contains stx.getKind
           written := mkNullNode (parts.takeWhile (!isWord "in" ·)) }

/-- Why a text may not set the option `use`, if it may not. -/
def OptionUse.refusal? (use : OptionUse) : Option String := do
  unless setupOptions.any (·.isPrefixOf use.name) do
    return s!"a text may not set the option `{use.name}`: it could change how formulas are read, without a word in \
      the text. A text may set how far Lean goes, as `maxHeartbeats` does, and what it prints, as `pp.…` does"
  if use.inFormula then
    return s!"a formula may not set an option, as `set_option {use.name} … in` does here: a reader would take it for \
      a part of what the formula says. Set it before the sentence or the command"
  let limit ← raisedLimits.find? (·.option.name == use.name)
  guard !(use.number?.any limit.admits)
  return s!"a text may not set `{use.name}` below {limit.least}: where a sign has two readings and Lean stops at \
    this limit before it has tried the first, it takes the second. Raise the limit, or leave it as it is"

/-! ## One meaning for each symbol -/

/-- The forms that define a notion in a sentence, for the reader to see. -/
def definingForms : List SyntaxNodeKind := [``Theorems.definitionHeading, ``Theorems.resultHeading]

/-- Where the command `cmd` gives an instance: its `instance`, or the attribute that does. -/
def givingPlace (cmd : Syntax) : Syntax :=
  (cmd.find? (·.isOfKind ``Lean.Parser.Command.instance)).orElse (fun _ =>
    (attributeUses cmd)[0]?.map (·.ref)) |>.getD cmd

/-- The refusal at `ref` of what a command or a formula does, which `says` tells, where the error `why` stopped the
check: that is no answer, and the refusal says so (`Refusal.unanswered`). -/
def stoppedRefusal (ref : Syntax) (says : CommandElabM String) (why : Exception) : CommandElabM Refusal := do
  let says ← try says catch _ => pure "this gives a symbol a meaning"
  return { ref, applies := .text, unanswered := some (.ofException why)
           message := s!"{says}, and the check cannot tell whether that is a second meaning: \
             {← why.toMessageData.toString}" }

/-- `answer`, the refusal at `ref` of what a command does, if there is one, unless an error stops the check. -/
def unlessStopped (ref : Syntax) (says : CommandElabM String) (answer : CommandElabM (Option Refusal)) :
    CommandElabM (Option Refusal) := do
  try answer catch why => return some (← stoppedRefusal ref says why)

/-- The refusals of the instances `gifts` of the command `cmd`, whatever its form: in a book or a draft, one that
gives a second meaning at the type that it is for (`Meaning.History.secondBy?`), or one of the library, which was
there before `cmd`, with another priority; and in a book one whose meaning would end with its section, or one that
says something of no notion of the book. A definition states its meaning in the text, so it may give a sign its first
meaning at any type. So may a `Throughout` that names a structure of the library, by the adaptors that the library
registers for it (`Standing.installAdaptors`), to the end of the section. What an `open` brings is another text's or
the library's, and is asked about in the formulas that use it. -/
def meaningRefusals (before : Environment) (history : Meaning.History) (gifts : Array InstanceEntry) (cmd : Syntax) :
    CommandElabM (Array Refusal) := do
  let env ← getEnv
  if cmd.isOfKind ``Lean.Parser.Command.open || cmd.isOfKind ``Lean.Parser.Command.namespace then return #[]
  let ref := givingPlace cmd
  let facts ← leanResults before cmd
  gifts.filterMapM fun entry => do
    let some gift := entry.globalName? | return none
    unlessStopped ref (liftTermElabM (Meaning.whatItSays gift)) <| liftTermElabM do
      let type := (← getConstInfo gift).type
      -- What did not elaborate is reported as such.
      if type.hasSorry then return none
      let some cls ← Prerequisites.classOfInstanceType type | return none
      if Meaning.isUnnamed env cls then return none
      if let some second ← history.secondBy? gift then
        return some { ref, applies := .text, message := second.message, gift? := second.gift }
      if let some message ← Meaning.tooWide? gift then return some { ref, applies := .text, message }
      if !Meaning.isOfText env gift && (instanceExtension.getState before).instanceNames.contains gift then
        return some { ref, applies := .text, message := s!"a text may not give `{gift}`, an instance of the library, \
          another priority: a sign could then mean something else, without a word in the text" }
      if definingForms.contains cmd.getKind then return none
      if cmd.isOfKind ``Standing.throughout && Standing.isAdaptor env gift && !Meaning.isOfBook env gift then
        return none
      unless ← Meaning.isAboutOwnNotion gift do
        -- An instance of a property states a fact, and is refused as one (`helperRefusals`).
        if facts.contains gift then return none
        return some { ref, applies := .book, message := ← Meaning.notOwnMessage gift }
      if entry.attrKind == .local then
        return some { ref, applies := .book, message := s!"`local` gives {Meaning.nameOf (mkConst cls)} this meaning \
          only to the end of the section. Leave `local` out" }
      return none

/-- The refusals of a type that the command `cmd` makes another name for its value, with
`attribute [reducible]`, when an operation on it has a meaning already that the value does not give. -/
def reducibleRefusals (before : Environment) (cmd : Syntax) : CommandElabM (Array Refusal) := do
  unless cmd.isOfKind ``Lean.Parser.Command.attribute do return #[]
  let some use := (attributeUses cmd).find? (·.name == `reducible) | return #[]
  let targets ← cmd[4].getArgs.filterMapM fun target => liftCoreM <|
    try some <$> realizeGlobalConstNoOverload target catch _ => pure none
  let refusal? ← unlessStopped use.ref (return "this makes a type another name for its value") <| liftTermElabM do
    let words := ((Binders.written? cmd).map (s!"`{·}`")).getD "this"
    return (← Meaning.changedBy? before targets).map fun does =>
      { ref := use.ref, applies := .text, message := s!"{words} {does}" }
  return refusal?.toArray

/-- The refusals of the formulas in which a sign has a second meaning (`Meaning.History.secondIn?`), among the terms
`terms` of one command, and the history with what they asked. The Almanac adapts Mathlib, and an external chunk has
no setup checks (`Refusal.appliesTo`): neither is asked. -/
def formulaRefusals (history : Meaning.History) (terms : Array Spelling.Elaborated) :
    CommandElabM (Array Refusal × Meaning.History) := do
  let env ← getEnv
  if Prerequisites.libraryKindOf env matches some .chunk | some .externalChunk then return (#[], history)
  let uses := Meaning.usesOf terms
  let history := history.nextAfterUse (uses.map (·.2))
  let toAsk := uses.filter fun (_, inst) => history.hasPlaced env inst
  toAsk.foldlM (init := (#[], history)) fun (found, history) (term, inst) => do
    -- Inside a proof Lean records an environment in which the table of instances may not be changed.
    let there {α : Type} (k : MetaM α) : CommandElabM α := Meaning.inScope { term.ctx with env } term.info.lctx k
    let ref := term.info.stx
    let stopped (why : Exception) : CommandElabM Refusal := stoppedRefusal ref (there (Meaning.whatItUses inst)) why
    let use ← try there (Meaning.givenBy inst) catch why => return (found.push (← stopped why), history)
    if ← there (history.isAsked use) then return (found, history)
    try
      let (second?, history) ← there (history.secondIn? use)
      let refusals := second?.toArray.map fun second => {
        ref, applies := .text, message := second.message, gift? := second.gift }
      return (found ++ refusals, ← there (history.withAsked use))
    catch why => return (found.push (← stopped why), ← there (history.withAsked use))

/-- The refusals of what the text of `cmd` itself writes, wherever it stands there: the letters at the head of a
notation that it gives to a variable of which a reader could take the notation to speak
(`Meaning.sharedLetters`), the options that no text may set, and the formulas in which a sign has a second meaning;
and `history` with what was asked. No formula of the text is read in a justification: what may stand there is for its
own check to say. -/
def textRefusals (history : Meaning.History) (cmd : Syntax) : CommandElabM (Array Refusal × Meaning.History) := do
  let trees := (← IO.wait (← getInfoState).substituteLazy).trees
  let texts := (← ReadText.textsOf cmd trees).map (·.stx)
  let terms := Meaning.termsOf texts trees
  let letters ← (← Meaning.sharedLetters texts terms).mapM fun shared => return {
    ref := shared.variable?.getD shared.notation_, applies := .file, message := ← shared.message
    unanswered := shared.reading.unanswered? }
  let uses := texts.foldl (init := #[]) fun found text => Meaning.foldText text found fun found part =>
    match optionUse? part with
    | some use => if found.any (·.ref.getPos? == use.ref.getPos?) then found else found.push use
    | none => found
  let options := uses.filterMap fun use =>
    use.refusal?.map ({ ref := use.ref, applies := .text, message := · })
  let (formulas, history) ← formulaRefusals history terms
  return (letters ++ options ++ formulas, history)

/-! ## Reading a command -/

/-- Each command of `stx` (`Validate.commandsIn`) with the environments before and after it. What `a` gives in
`a in b` ends with `b`, so that the environment after both does not show it; Lean keeps the one after
each command in the information that it records. -/
def stepsOf (before : Environment) (stx : Syntax) :
    CommandElabM (Array (Syntax × Environment × Environment)) := do
  let commands := Validate.commandsIn stx
  let after ← getEnv
  if commands.size ≤ 1 then return commands.map (·, before, after)
  let trees := (← IO.wait (← getInfoState).substituteLazy).trees
  let recorded := trees.foldl (init := #[]) fun found tree => tree.foldInfo (init := found) fun ctx info found =>
    match info with
    | .ofCommandInfo info => found.push (info.stx, ctx.env)
    | _ => found
  let mut steps := #[]
  let mut previous := before
  for command in commands do
    let own? := recorded.find? fun (stx, _) =>
      stx.getKind == command.getKind && stx.getPos? == command.getPos?
    let next := (own?.map (·.2)).getD after
    steps := steps.push (command, previous, next)
    previous := next
  return steps

/-- What the check knows from the commands of a file so far. -/
structure Known where
  /-- The instances that they gave, and those in their formulas that were asked about. -/
  history : Meaning.History
  /-- Why they are refused. -/
  refusals : Array Refusal := #[]
  deriving Inhabited

/-- What is known at the start of a file whose imports give the environment `env`. -/
def Known.start (env : Environment) : Known := { history := .start env }

/-- `known` with the refusals `found`. An instance that gives a second meaning is refused once, and not again in each
formula that uses it. -/
def Known.refuse (known : Known) (found : Array Refusal) : Known :=
  { known with refusals := found.foldl (init := known.refusals) fun refusals refusal =>
      if refusal.gift?.any fun gift => refusals.any (·.gift? == some gift) then refusals else refusals.push refusal }

/-- What is known after the command `stx`, read after it in its scope. `before` is the environment that the command
was read in. -/
def Known.after (known : Known) (before : Environment) (stx : Syntax) : CommandElabM Known := do
  let mut known := known
  for (cmd, before, after) in ← stepsOf before stx do
    let gifts := Meaning.instancesGiven before after
    let history := if gifts.isEmpty then known.history else known.history.next gifts
    let found ← withoutModifyingEnv do
      setEnv after
      return (← listRefusals before cmd) ++ (← meaningRefusals before history gifts cmd) ++
        (← reducibleRefusals before cmd)
    known := Known.refuse { known with history } ((← includeRefusals cmd) ++ (← suffixRefusals cmd) ++
      (← helperRefusals before cmd) ++ (← placeRefusals cmd) ++ (← scopeRefusals cmd) ++ found)
  let (found, history) ← textRefusals known.history stx
  return Known.refuse { known with history } found

/-- The environment that a file's imports give, for the linter. Lean runs it after a command, so that after the first
command of a file nothing else shows what that command changed. Lean sets the states of its extensions in the order in
which they were registered, and this one is given the environment so far: with every constant of the imports, and with
the states that this module asks for, all of extensions that were there before it. -/
initialize imported : PersistentEnvExtension Unit Unit (Option Environment) ← registerPersistentEnvExtension {
  mkInitial := return none
  addImportedFn := fun _ => return some (← read).env
  addEntryFn := fun env _ => env
  exportEntriesFn := fun _ => #[] }

/-- What the linter keeps after a command: the environment, which is the one before the next command, what is known
of the file, and how many of its refusals it has reported. -/
structure Asked where
  env : Environment
  known : Known
  reported : Nat := 0

/-- In a book or chunk, each refusal of a command of its setup, as an error where it is (`Known.after`). What stands
above `arta_book` or `arta_chunk` is refused at that line, which makes the file one: so no module that
`arta-lean check` refuses for its setup is built, for another to rest on. -/
initialize linter : StatefulLinter (Option Asked) Unit ←
  registerStatefulLinter none (post := fun stx previous _ _ _ => do
    let env ← getEnv
    let asked := previous.getD <|
      let start := (imported.getState env).getD env
      { env := start, known := .start start }
    let known ← asked.known.after asked.env stx
    let some kind := Prerequisites.libraryKindOf env | return some { asked with env, known }
    for refusal in known.refusals.extract asked.reported known.refusals.size do
      if refusal.appliesTo kind then logErrorAt refusal.ref refusal.messageData
    return some { env, known, reported := known.refusals.size })

end Arta.Setup
