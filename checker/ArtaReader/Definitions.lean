import ArtaReader.Words
import ArtaReader.Theorems
import ArtaReader.Phrases
import ArtaReader.Standing
import ArtaReader.LabelledLists
import ArtaReader.DefinitionSyntax
import ArtaReader.Spelling
import ArtaReader.FunctionConstruction
import ArtaReader.IdentificationRegistry

/-!
# Definitions

A definition is written under a heading, with the same preamble as a statement, and then one
defining sentence:

    Definition 5.52 eigenspace (eigenspace)
      Let T : Module.End F V and a ∈ F.
      Define E(a, T) = LinearMap.ker (T - a • 1).

The defining sentence's left side is written the way the defined thing is written later, so it
declares its notation or phrase. It is read as written, before Lean parses it, and classified by
`Pattern.classify`:
- a name applied to holes, `U ℓ`: the name is the constant's (an identifier head names its own
  constant);
- notation Lean owns, `-v`, `w - v`: the constant is the heading's Lean name, and an instance of
  the notation's class makes the notation mean it;
- delimited notation, `E(a, T)`: the constant is the heading's Lean name, and the notation is
  declared for it;
- a phrase, `T is diagonalizable`: the constant is the heading's Lean name, and the phrase is
  declared for it (`Phrases.declare`);
- an infix operator of a new symbol, `v ⊗ w, grouping as ⋅ does,`: the constant is the heading's
  Lean name, and the notation is declared for it, grouping as the operator named does (see "Infix
  operators" below).

The holes of a left side are the preamble's variables. There are six defining sentences:

- explicit: `Define <left side> = e.`;
- by its action: `Define f xs : T by f xs v = e.`, directly constructing the function and
  proving the registered constructor's property fields under their own proof headings;
- property: `<left side> iff p.` (or `if and only if`; a bare `if` is refused);
- recursion by equations: `Define U and V by U 0 = L and V 0 = 0, U (ℓ + 1) = … and V (ℓ + 1)
  = ….`;
- inductive: `The n ∈ ℕ such that <left side> form the smallest set such that (base) …; (step)
  if …, then ….`;
- characterised by a property: `Define <left side> to be the unique y ∈ T such that p.`, then a
  `Proof`.

**Equations.** A definition's equations are Lean's own equation lemmas (`getEqnsFor?`): `simp
[eigenspace]` and `rw [eigenspace]` use them. A numbered definition carries its number,
`@[ref 5.52]`, so that `By 5.52` cites it, and a justification that uses the definition or any
of its equations uses the citation (`definitionEquationsFor`). `By definition` unfolds it. A
definition characterised by a property has the generated equations `f_spec` and `f_unique`,
registered as its equations (`Numbering.addGeneratedEquations`). A recursion whose heading's name
is none of the functions it defines gets that name as a theorem, the conjunction of every
function's equations, numbered with the heading's number: the label that cites the group.

**Refusal.** A defining sentence whose left side already means something, because it elaborates,
is refused: "already defined: state this as a theorem". That keeps a misplaced `iff` theorem
from becoming a definition.

**Fixed parameters.** After each defined constant, `suppressFixed` is called with the standing
variables it takes. Brief B5 owns that mechanism (`Standing.suppressFixed`); until it is merged,
`suppressFixed` below is a stub that does nothing.
-/

namespace Arta.Definitions

open Lean Parser Elab Command Meta

/-! ## Reading a left side as written

The readers of text as written are `ArtaReader.AsWritten`'s, which the labelled lists' items share
(`ArtaReader.LabelledLists`); they keep their names here. -/

export AsWritten (Stop isNameChar opening closing stopsAt findStop trimmedEnd textUntilFn textUntil)

/-- The left side of `… iff p`, read up to `iff` or `if`, or a plural note (`pluralNote`). -/
def propertyLeft : Parser :=
  textUntil [{ text := "iff" }, { text := "if" }, { text := "(plural" }] false
    "the left side of a definition"

/-- The left side of `The n ∈ ℕ such that … form the smallest set …`. -/
def inductiveLeft : Parser :=
  textUntil [{ text := "form" }, { text := "(plural" }] false
    "the left side of an inductive definition"

/-- A left side prints as its atom does. -/
@[combinator_formatter propertyLeft] def propertyLeft.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous
/-- A left side parenthesizes as an atom does. -/
@[combinator_parenthesizer propertyLeft] def propertyLeft.parenthesizer :
    PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken
/-- A left side prints as its atom does. -/
@[combinator_formatter inductiveLeft] def inductiveLeft.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous
/-- A left side parenthesizes as an atom does. -/
@[combinator_parenthesizer inductiveLeft] def inductiveLeft.parenthesizer :
    PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

attribute [run_parser_attribute_hooks] propertyLeft inductiveLeft

/-! ## The grammar -/

/-- A definition's defining sentence, the last of its body. -/
declare_syntax_cat arta_defining_sentence (behavior := both)

/-- A definition's body: the preamble of a statement, `Let` and `Suppose` sentences, then one
defining sentence (arta_defining_sentence), each ending with a period. -/
syntax (name := definition) (ppLine arta_preamble_sentence)* ppLine arta_defining_sentence :
  arta_definition_body

/-- `Define E(a, T) = e.`: the left side, a name applied to the preamble's variables or notation
for them, is `e`. A left side may introduce an infix operator for the constant it defines, `Define
v ⊗ w, grouping as ⋅ does, = e.`: a new symbol between the two explicit parameters, in order,
grouping as the operator named does. -/
syntax (name := explicitSentence) withPosition(&"Define" defineLeft " = "
  Arta.Preamble.sentenceTerm Arta.Preamble.period) : arta_defining_sentence

/-- A function or a function-with-properties value, constructed by its displayed action. The
names before the colon are its explicit parameters; the formula's remaining names are arguments
of the constructed function. A proof establishes the registered constructor's properties. -/
syntax (name := formulaSentence) withPosition(&"Define" ident ident* " : " term " by "
  Arta.Preamble.sentenceTerm Arta.Preamble.period) : arta_defining_sentence

/-- The word of a property definition: `iff`, or `if and only if`. A bare `if` is read so that it
can be refused with a suggestion. -/
syntax iffWord := &"iff" <|> atomic("if" &"and" &"only" "if") <|> "if"

/-- The plural of a phrase's noun, where it is not the noun with `s` added: `v is a basis of V
(plural bases)`. -/
syntax pluralNote := "(" &"plural" ident ")"

/-- `T is diagonalizable iff p.`: the left side, a phrase or a name applied to the preamble's
variables, is a proposition, which holds exactly when `p` does. A phrase `x is a N` may give its
noun's plural, `(plural Ns)`, when it is not the noun with `s` added. -/
syntax (name := propertySentence) withPosition(propertyLeft (pluralNote)? iffWord
  Arta.Preamble.sentenceTerm Arta.Preamble.period) : arta_defining_sentence

/-- `Define -v to be the unique u ∈ V such that v + u = 0.`, then a `Proof` that there is
exactly one: the left side is that one. Its left side may introduce an infix operator, `Define
v ⊗ w, grouping as ⋅ does, to be the unique t ∈ T such that p.` -/
syntax (name := uniqueSentence) withPosition(&"Define" defineLeft uniqueBinding Arta.Preamble.sentenceTerm
  Arta.Preamble.period) : arta_defining_sentence

/-- `Define U and V by U 0 = L and V 0 = 0, U (ℓ + 1) = … and V (ℓ + 1) = ….`: functions defined
together by equations, which pattern-match on their arguments. -/
syntax (name := recursionSentence) withPosition(&"Define"
  sepBy1(Arta.Preamble.bindingName, ", ", Arta.Preamble.listSep) "by"
  ppIndent(sepBy1(Arta.Preamble.statementTerm, ", ", Arta.Preamble.listSep))
  Arta.Preamble.period) : arta_defining_sentence

/-! ### Labelled lists

The labelled list, `(base) …; (step) …`, is the shared grammar of production G4
(`ArtaReader.LabelledLists`); its names stay
here, for the inductive sentence below and for structures' axioms (`ArtaReader.Structures`). -/

export Arta (labelWord)
export LabelledLists (itemText itemLabel labelledItem labelledSep labelledList itemLabelWords
  itemLabelName labelledItems)

/-! ### Inductive definitions -/

/-- `The n ∈ ℕ such that n is greedy form the smallest set such that (base) …; (step) if …,
then ….`: the left side holds of exactly what the items, read as rules, derive. -/
syntax (name := inductiveSentence) withPosition(&"The" Arta.Preamble.rangeBindings &"such"
  &"that" inductiveLeft (pluralNote)? &"form" &"the" &"smallest" &"set" &"such" &"that"
  ppIndent(labelledList) Arta.Preamble.period) : arta_defining_sentence

/-! ## Scope -/

/-- How a definition's notation, phrase, noun and instance are scoped: to the namespace, where
there is one, as a book's numbers are; otherwise globally. -/
def scopeKind : CommandElabM AttributeKind := do
  return if (← getCurrNamespace).isAnonymous then .global else .scoped

/-! ## Noun phrases and plurals

A phrase `x is a N`, as `v is a basis of V`, also gives the noun phrase `a N`, `a basis of V`
, and its plural, `bases of V`, for binders such as
`Let v and w be bases of V`. The plural is the noun with `s` added, unless the
definition gives it: `v is a basis of V (plural bases) iff …`. There is no grammar of plurals: the
noun is one word of the phrase, and its plural one word declared beside it. Noun phrases are
registered here, scoped as their phrases are, for the binders that will read them. -/

/-- A noun phrase a phrase `x is a N` gives. -/
structure Noun where
  /-- The constant the phrase means. -/
  constant : Name
  /-- The phrase's subject hole. -/
  subject : Name
  /-- `a` or `an`. -/
  article : String
  /-- The noun phrase after its article, `basis of V`: words and holes. -/
  parts : Array Pattern.PhrasePart
  /-- Where the noun is in `parts`. -/
  noun : Nat
  /-- The noun's plural, `bases`. -/
  plural : String
  deriving Inhabited, BEq, Repr

/-- The text of words and holes. -/
def partsText (parts : Array Pattern.PhrasePart) : String :=
  " ".intercalate <| parts.toList.map fun
    | .word w => w
    | .hole name => name.toString

/-- The noun phrase, `a basis of V`. -/
def Noun.singular (n : Noun) : String :=
  s!"{n.article} {partsText n.parts}"

/-- The plural noun phrase's words and holes, `bases of V`. -/
def Noun.pluralParts (n : Noun) : Array Pattern.PhrasePart :=
  n.parts.set! n.noun (.word n.plural)

/-- The plural noun phrase, `bases of V`. -/
def Noun.pluralText (n : Noun) : String :=
  partsText n.pluralParts

/-- The noun of a noun phrase's words and holes after its article: the last word before the words
that lead into its first hole, as `basis` in `basis of V` and `space` in `vector space over F`, or
its last word if it has no hole, as `matrix` in `diagonal matrix`. -/
def nounIndex? (parts : Array Pattern.PhrasePart) : Option Nat := do
  let isHole : Pattern.PhrasePart → Bool
    | .hole _ => true
    | .word _ => false
  let firstHole := (parts.findIdx? isHole).getD parts.size
  let index : Nat ← if firstHole == parts.size then some (parts.size - 1)
    else if firstHole ≥ 2 then some (firstHole - 2) else if firstHole == 1 then some 0 else none
  match parts[index]? with
  | some (Pattern.PhrasePart.word _) => some index
  | _ => none

/-- The noun phrase a phrase gives, if it is `x is a N` or `x is an N`, with the plural `plural?`
declared for its noun, otherwise the noun with `s` added. -/
def nounOf? (constant subject : Name) (parts : Array Pattern.PhrasePart)
    (plural? : Option String) : Option Noun := do
  let .word "is" := (← parts[0]?) | none
  let .word article := (← parts[1]?) | none
  guard (article == "a" || article == "an")
  let rest := parts.extract 2 parts.size
  let noun ← nounIndex? rest
  let .word word := (← rest[noun]?) | none
  return { constant, subject, article, parts := rest, noun, plural := plural?.getD (word ++ "s") }

/-- The noun phrases declared, global, scoped to a namespace, or local, as phrases are. -/
initialize nounExtension : ScopedEnvExtension Noun Noun (Array Noun) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ noun => pure noun
    toOLeanEntry := id
    addEntry := Array.push }

/-- The noun phrases in scope, for the binders that read them: `a N`, and its plural. -/
def nounsIn (env : Environment) : Array Noun :=
  nounExtension.getState env

/-- The noun phrase of the phrase `left` declares for `constant`, if it is `x is a N`, with its
plural. Read after the constant is declared, so its standing arguments are holes too. -/
def nounFor (left : Syntax) (constant : Name) (shape : Pattern.Shape)
    (pluralNote? : Option Syntax) : CommandElabM (Option Noun) := do
  let shape ← match shape with
    | .phrase .. => runTermElabM fun _ => do
      let arguments ← Pattern.constantArguments constant
      Pattern.classify left.getAtomVal (arguments.toList.map (·.1))
    | _ => pure shape
  let plural? := pluralNote?.map fun note => note[2].getId.toString
  let noun? := match shape with
    | .phrase subject parts => nounOf? constant subject parts plural?
    | _ => none
  if let (none, some note) := (noun?, pluralNote?) then
    throwErrorAt note m!"only a phrase `x is a N`, whose noun phrase is `a N`, has a plural; \
      {left.getAtomVal} is not one"
  return noun?

/-- Register a noun phrase, scoped as its phrase is. -/
def declareNoun (noun? : Option Noun) : CommandElabM Unit := do
  if let some noun := noun? then
    runTermElabM fun _ => do
      Pattern.checkFixedArguments noun.constant noun.parts
      Pattern.checkFixedArguments noun.constant noun.pluralParts
      Pattern.checkArgumentWords noun.constant s!"noun phrase {noun.singular}" none noun.parts
      Pattern.checkArgumentWords noun.constant s!"noun phrase {noun.pluralText}" none
        noun.pluralParts
    let kind ← scopeKind
    liftCoreM <| nounExtension.add noun kind

/-! ## Fixed parameters

A definition made under standing variables takes them as parameters, which the text does not
write: `U ℓ`, not `Useq ε L ℓ`. Brief B5 builds the mechanism, `Standing.suppressFixed (decl)
(fixed)`, which declares the notation that suppresses them. -/

/-- Suppress the standing variables `fixed` that `decl` takes, where the text writes `decl`'s
own name: inside the scope `U ℓ` stands for `Useq ε L ℓ`.
Nothing is suppressed for a definition that takes no standing variable. -/
def suppressFixed (decl : Name) (fixed : Array Name) : CommandElabM Unit := do
  -- Only an explicit standing variable is written at a use; implicit and instance ones (the
  -- `F V` of `variable {F V : Type*} [Field F]`) are found by Lean, so nothing is suppressed.
  let some info := (← getEnv).find? decl | return
  let rec explicitFixed (type : Expr) : Bool :=
    match type with
    | .forallE n _ body bi => (bi.isExplicit && fixed.contains n) || explicitFixed body
    | _ => false
  unless explicitFixed info.type do return
  match decl with
  | .str _ short => Standing.suppressFixed decl (.mkSimple short)
  | _ => pure ()

/-- The standing variables `decl` takes: its leading parameters that are the scope's variables,
in order. -/
def fixedOf (decl : Name) : CommandElabM (Array Name) := do
  let some info := (← getEnv).find? decl | return #[]
  let variables ← runTermElabM fun xs => xs.mapM fun x => do
    return (← x.fvarId!.getUserName).eraseMacroScopes
  let rec leading (type : Expr) (out : Array Name) : Array Name :=
    match type with
    | .forallE name _ body _ =>
      if variables.contains name.eraseMacroScopes then leading body (out.push name) else out
    | _ => out
  return leading info.type #[]

/-! ## Reading text again at elaboration -/

/-- The position-only syntax at `pos`, where an error about the text there is reported. -/
def atPosition (pos : String.Pos.Raw) : Syntax :=
  .atom (.synthetic pos pos) ""

/-- Parse the source from `start` to `stop` with `p` as the command's scope reads it, in `env`:
used where the text could not be parsed before elaboration, because it uses a phrase the command
itself declares. The syntax keeps its source positions. The text is ArtaReader text the linter saw
only as one atom, so its refused spellings are reported here (`Spelling.refusalsInRead`). -/
def parseSource (env : Environment) (p : Parser) (start stop : String.Pos.Raw) :
    CommandElabM Syntax := do
  let fileMap ← getFileMap
  let input := fileMap.source
  let scope ← getScope
  let fileName ← getFileName
  let some ictx := (if valid : stop ≤ input.rawEndPos then
      some ({ inputString := input, fileName, fileMap, endPos := stop, endPos_valid := valid } :
        InputContext)
    else none)
    | throwErrorAt (atPosition start) "the text to read is not in this file"
  let pmctx : ParserModuleContext :=
    { env, options := scope.opts, currNamespace := scope.currNamespace,
      openDecls := scope.openDecls }
  let s := (andthenFn whitespace p.fn).run ictx pmctx (getTokenTable env)
    ((mkParserState input).setPos start)
  if let some error := s.errorMsg then
    throwErrorAt (atPosition s.pos) "{error}"
  let rest := String.Pos.Raw.extract input s.pos stop
  unless rest.trimAscii.isEmpty do
    throwErrorAt (atPosition s.pos) "unexpected text: a formula ends here"
  let stx := s.stxStack.back
  Spelling.recordReadText stx
  for (ref, message) in ← Spelling.refusalsInRead stx do logErrorAt ref message
  return stx

/-- The source range of an atom read as written. -/
def rangeOf (stx : Syntax) : CommandElabM (String.Pos.Raw × String.Pos.Raw) := do
  let some start := stx.getPos? | throwErrorAt stx "this text has no position in the source"
  let some stop := stx.getTailPos? | throwErrorAt stx "this text has no position in the source"
  return (start, stop)

/-! ## What a left side declares -/

/-- The binders of decided parameters. -/
def bindersOf (parameters : Array Preamble.Parameter) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :=
  liftMacroM <| parameters.mapM (·.binder)

/-- The names of the preamble's variables, the holes a left side may have. -/
def holesOf (parameters : Array Preamble.Parameter) : List Name :=
  (parameters.filter (·.isVariable)).toList.map (·.name.getId)

/-- The names of the explicit parameters, in order. -/
def explicitOf (parameters : Array Preamble.Parameter) : List Name :=
  (parameters.filter (·.kind == .explicit)).toList.map (·.name.getId)

/-- The shape of the left side `left`, its holes `holes`. -/
def shapeOf (left : Syntax) (holes : List Name) : CommandElabM Pattern.Shape :=
  withRef left <| runTermElabM fun _ => Pattern.classify left.getAtomVal holes

/-- Refuse a left side that already means something: one that elaborates, its holes bound by
`binders`. Defining it again would state a fact about it, which is a theorem. -/
def refuseDefined (left : Syntax) (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :
    CommandElabM Unit := do
  let (start, stop) ← rangeOf left
  let stx? ← try some <$> parseSource (← getEnv) termParser start stop catch _ => pure none
  let some stx := stx? | return
  let defined ← runTermElabM fun _ => do
    let saved ← saveState
    try
      Term.withoutErrToSorry <| Term.elabBinders binders fun _ => do
        discard <| Term.elabTerm stx none
        Term.synthesizeSyntheticMVarsNoPostponing
      pure true
    catch _ => pure false
    finally saved.restore (restoreInfo := true)
  if defined then
    throwErrorAt left m!"already defined: `{left.getAtomVal}` already means something here, so \
      this sentence would state a fact about it rather than define it; state this as a theorem"

/-- The identifier a constant named in the left side `left` is declared under, at its source. -/
def declIdAt (left : Syntax) (name : Name) : Syntax :=
  mkNode ``Lean.Parser.Command.declId #[mkIdentFrom left name, mkNullNode]

/-- Run `x` as in a `noncomputable section`: what cannot be compiled is marked noncomputable,
what can is compiled. -/
def asNoncomputableSection {α : Type} (x : CommandElabM α) : CommandElabM α := do
  let was := (← getScope).isNoncomputable
  modifyScope ({ · with isNoncomputable := true })
  try x finally modifyScope ({ · with isNoncomputable := was })

/-- Give `decl`, a declaration generated beside the heading rather than declared by it, the
heading's documentation and number. -/
def describe (h : Theorems.Heading) (decl : Name) : CommandElabM Unit := do
  if let some doc := h.modifiers[0].getOptional? then
    addDocStringCore decl (← getDocStringText ⟨doc⟩)
  addDeclarationRangesFromSyntax decl h.stx h.name
  if let some number := h.number? then
    let attr : TSyntax ``Lean.Parser.Term.attrInstance := ⟨Theorems.referenceAttribute number⟩
    elabCommand (← `(command| attribute [$attr] $(mkIdentFrom h.name decl):ident))

/-- The text of a notation item: a quoted symbol, or a hole's name. -/
def notationItems (parts : Array Pattern.Part) : Array String := Id.run do
  let mut items : Array String := #[]
  let mut previousFixed := false
  for part in parts do
    match part with
    | .hole name =>
      items := items.push (toString name)
      previousFixed := false
    | .fixed text _ spaced =>
      if previousFixed && !spaced then
        -- `E` and `(` written together, as `E(`, are one symbol.
        let last := items.back!
        items := items.pop.push ((last.dropEnd 1).toString ++ text ++ "\"")
      else
        items := items.push (text.quote)
      previousFixed := true
  return items

/-- Declare the delimited notation `parts` for `constant`, applied to its explicit parameters,
each a hole of the notation or a standing variable, which the scope supplies. -/
def declareNotation (left : Syntax) (constant : Name) (parts : Array Pattern.Part) :
    CommandElabM Unit := do
  let fixed ← fixedOf constant
  let holes := parts.filterMap fun | .hole name => some name | .fixed .. => none
  -- The explicit parameters, read off the type without unfolding it (a value of type `Matrix …`
  -- is not a function to the notation), up to the last the notation or the scope supplies.
  let some info := (← getEnv).find? constant | return
  let rec explicitOf (type : Expr) (out : Array Name) : Array Name :=
    match type with
    | .forallE n _ body bi =>
      explicitOf body (if bi.isExplicit then out.push n.eraseMacroScopes else out)
    | _ => out
  let supplied (name : Name) : Bool := holes.contains name || fixed.contains name
  let explicit := ((explicitOf info.type #[]).toList.reverse.dropWhile (!supplied ·)).reverse
  for name in explicit do
    unless supplied name do
      throwErrorAt left m!"the notation {left.getAtomVal} does not write `{name}`, which \
        `{MessageData.ofConstName constant}` takes: each explicit parameter is a hole of the \
        notation"
  let kind := if (← scopeKind) == .scoped then "scoped " else ""
  let arguments := " ".intercalate (explicit.map toString)
  let text := s!"{kind}notation:max {" ".intercalate (notationItems parts).toList} => \
    _root_.{constant} {arguments}"
  match Parser.runParserCategory (← getEnv) `command text "<notation>" with
  | .ok cmd => withRef left <| elabCommand cmd
  | .error why => throwErrorAt left m!"cannot declare the notation {left.getAtomVal}: {why}"

/-- Make the notation Lean owns, the operation `operation` of the class `owner`, mean `constant`
applied to the holes `holes`, written in this order, by an instance of the class: `-v` is
`Neg.neg v`, so `instance : Neg V := ⟨neg⟩`. The class is found by applying the operation to the
holes, and must have the operation as its one field. -/
def declareInstance (left : Syntax) (constant owner operation : Name) (holes : List Name) :
    CommandElabM Unit := do
  let kind ← scopeKind
  let name := constant ++ `instance
  liftTermElabM do
    let info ← getConstInfo constant
    -- The parameters up to the last hole: those a use of the notation supplies.
    let rec count (type : Expr) (i last : Nat) : Nat :=
      match type with
      | .forallE n _ body bi =>
        let last := if bi.isExplicit && holes.contains n.eraseMacroScopes then i + 1 else last
        count body (i + 1) last
      | _ => last
    let levels := info.levelParams.map mkLevelParam
    forallBoundedTelescope info.type (some (count info.type 0 0)) fun xs body => do
      -- The holes in the order the notation writes them, as its operation takes them.
      let mut holeVars := #[]
      for hole in holes do
        for x in xs do
          let decl ← x.fvarId!.getDecl
          if decl.binderInfo.isExplicit && decl.userName.eraseMacroScopes == hole then
            holeVars := holeVars.push x
      let others := xs.filter (!holeVars.contains ·)
      let op ← mkConstWithFreshMVarLevels operation
      let (args, infos, result) ← forallMetaTelescopeReducing (← inferType op)
      let explicitArgs := (args.zip infos).filter (·.2.isExplicit) |>.map (·.1)
      unless explicitArgs.size == holeVars.size do
        throwErrorAt left m!"{left.getAtomVal} applies {MessageData.ofConstName operation} to \
          {holeVars.size} holes, but it takes {explicitArgs.size} arguments"
      for (arg, x) in explicitArgs.zip holeVars do
        unless ← isDefEq arg x do
          throwErrorAt left m!"cannot read {left.getAtomVal} as \
            {MessageData.ofConstName operation}"
      unless ← isDefEq result body do
        throwErrorAt left m!"{left.getAtomVal} is {MessageData.ofConstName operation}, whose \
          value has another type than {body}"
      let some instArg := (args.zip infos).find? (·.2.isInstImplicit) |>.map (·.1)
        | throwErrorAt left m!"{MessageData.ofConstName operation} is not the operation of a class"
      let classType ← instantiateMVars (← inferType instArg)
      if classType.hasMVar then
        throwErrorAt left m!"cannot decide the class {left.getAtomVal} is an instance of: \
          {classType}"
      let env ← getEnv
      unless isStructure env owner do
        throwErrorAt left m!"{MessageData.ofConstName owner} is not a structure"
      let ctor := getStructureCtor env owner
      unless (getStructureFields env owner).size == 1 do
        throwErrorAt left m!"{MessageData.ofConstName owner} has several fields; only notation \
          whose class has the one operation is defined by a definition"
      let field ← mkLambdaFVars holeVars (mkAppN (mkConst constant levels) xs)
      let value := mkAppN (mkConst ctor.name classType.getAppFn.constLevels!)
        (classType.getAppArgs.push field)
      let type ← mkForallFVars others classType
      let value ← mkLambdaFVars others value
      let decl := Declaration.defnDecl
        { name := name, levelParams := info.levelParams, type := type, value := value,
          hints := .abbrev, safety := .safe }
      addDecl decl
      enableRealizationsForConst name
      setReducibilityStatus name .reducible
      if isNoncomputable (← getEnv) constant then modifyEnv (addNoncomputable · name)
      else
        try compileDecl decl (logErrors := false)
        catch _ => modifyEnv (addNoncomputable · name)
      addInstance name kind (eval_prio default)

/-! ## Infix operators

A definition's left side may introduce an infix operator for the constant it defines, though a book never writes `notation` or `infix`:

    Define v ⊗ w, grouping as ⋅ does, to be the unique t ∈ T such that ….

ArtaReader declares the notation. The symbol is a new token: none Lean reads in this scope, none the
spelling table refuses, and no existing token begins it. A scoped notation of a namespace not
open here is not a token here, and does not count: opening that namespace later makes `v ⊗ w` read
two ways, which Lean refuses unless only one reading elaborates, so it never changes silently what
the text says. The operands are the definition's explicit parameters, both and in order, so the
notation is pure notation for the application, `tensor v w`, which it is defined for alone. Its
precedence and associativity are copied from the operator the clause names, `grouping as ⋅ does`,
`as + does`, `as ∘ does`, read from that operator's declaration (`syntax:p term:l op term:r`);
the clause is required, and it writes no numbers. The notation is scoped as the definition's other
notation is (`scopeKind`), so the book and its importers read it, as a structure's `written`
notation; and the symbol becomes the constant's one spelling (`Spelling.infixSpellings`). Only
`Define` introduces one: the explicit and unique-value forms. -/

/-- The infix operator a left side introduces: its operands, its symbol, the operator whose
grouping it copies, as written, and that grouping, `syntax:prec term:lhs symbol term:rhs`. -/
structure InfixOperator where
  left : Name
  symbol : String
  right : Name
  model : String
  prec : Nat
  lhs : Nat
  rhs : Nat
  deriving Inhabited

/-- A left side read for its grouping clause: the pattern before it, and the operator the clause
names, if it has one, `v ⊗ w, grouping as ⋅ does,` giving `v ⊗ w` and `⋅`. -/
def groupingOf (text : String) : Except String (String × Option String) := do
  match text.splitOn ", grouping" with
  | [pattern] => return (pattern, none)
  | [pattern, clause] =>
    let clause := clause.trimAscii.toString
    let clause := (if clause.endsWith "," then clause.dropEnd 1 else clause).trimAscii.toString
    let words := (clause.splitOn " ").filter (!·.isEmpty)
    match words with
    | ["as", model, "does"] => return (pattern.trimAscii.toString, some model)
    | _ => throw "an infix operator's grouping is written `, grouping as ⋅ does`, naming the \
        operator whose precedence and associativity it has"
  | _ => throw "a left side has one grouping clause"

/-- The natural number a parser description writes, `OfNat.ofNat n` or a literal. -/
def natOf? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.appFn!.appArg! with
      | .lit (.natVal n) => some n
      | _ => none
    else none

/-- The grouping of the existing infix operator `model`: Lean reads `a model b` by a declared
`syntax:prec term:lhs model term:rhs`, whose three numbers are read from the declaration. `none`
where `model` is no infix operator Lean reads so. -/
def groupingAs (model : String) : CommandElabM (Option (Nat × Nat × Nat)) := do
  let env ← getEnv
  let .ok stx := Parser.runParserCategory env `term s!"artaLeft {model} artaRight"
    | return none
  unless stx.getNumArgs == 3 && stx[1].isAtom && stx[1].getAtomVal.trimAscii.toString == model do
    return none
  let some value := (env.find? stx.getKind).bind (·.value?) | return none
  unless value.isAppOfArity ``ParserDescr.trailingNode 4 do return none
  let args := value.getAppArgs
  let some prec := natOf? args[1]! | return none
  let some lhs := natOf? args[2]! | return none
  let body := args[3]!
  unless body.isAppOfArity ``ParserDescr.binary 3 do return none
  let operand := body.getAppArgs[2]!
  unless operand.isAppOfArity ``ParserDescr.cat 2 do return none
  let some rhs := natOf? operand.getAppArgs[1]! | return none
  return some (prec, lhs, rhs)

/-- An attached index marker is read without reserving an underscore-prefixed token. -/
def rawUnderscore : Parser := { fn := chFn '_' }
@[combinator_formatter rawUnderscore]
def rawUnderscore.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous
@[combinator_parenthesizer rawUnderscore]
def rawUnderscore.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken
attribute [run_parser_attribute_hooks] rawUnderscore

/-- An existing non-trailing symbol followed by an attached index marker. -/
def indexedSymbolBase? (symbol : String) : Option String := do
  guard (symbol.endsWith "_")
  let base := (symbol.dropEnd 1).toString
  guard (!base.isEmpty && !base.any (fun c => c.isAlphanum || c.isWhitespace || c == '_'))
  return base

/-- Why `symbol` cannot be a new operator's symbol here, if it cannot: a token Lean already reads,
one an existing token begins, a spelling the table refuses, or not a symbol. -/
def oldSymbol? (symbol : String) : CommandElabM (Option String) := do
  let env ← getEnv
  if let some base := indexedSymbolBase? symbol then
    if (getTokenTable env |>.find? symbol).isSome then
      return some s!"`{symbol}` is a token Lean already reads here"
    unless (getTokenTable env |>.find? base).isSome do
      return some s!"the indexed marker `{symbol}` must extend an existing symbol"
    if let some category := Parser.getParserCategory? env `term then
      if (category.tables.trailingTable.get? base.toName).isSome then
        return some s!"`{base}` already continues a term; an indexed marker cannot change that reading"
    return none
  if symbol.any (fun c => c.isAlphanum || c.isWhitespace || c == '_') ||
      Pattern.brackets.any (fun (o, c) => symbol.contains o.front || symbol.contains c.front) then
    return some s!"`{symbol}` is not a symbol: an infix operator is one new symbol, with no \
      letters, digits or brackets"
  let table := getTokenTable env
  if (table.find? symbol).isSome then
    return some s!"`{symbol}` is a token Lean already reads here, an existing operator's or \
      notation's: an infix operator's symbol is new"
  if let some found := table.matchPrefix symbol 0 then
    return some s!"`{symbol}` begins with `{found}`, a token Lean already reads here: an infix \
      operator's symbol is new"
  if Spelling.table.any (·.refused == symbol) then
    return some s!"`{symbol}` is a spelling ArtaReader refuses: an infix operator's symbol is new"
  return none

/-- The left side `left`, its grouping clause split off, as an atom at its source, and the infix
operator it introduces, if it names a grouping. A left side with a grouping is an infix operator,
its symbol new; one shaped as an infix of a new symbol with no grouping is refused. -/
def readLeft (left : Syntax) (holes explicit : List Name) :
    CommandElabM (Syntax × Option InfixOperator) := do
  let text := left.getAtomVal
  let (pattern, model?) ← match groupingOf text with
    | .ok found => pure found
    | .error why => throwErrorAt left why
  let patternAtom := Syntax.atom left.getHeadInfo pattern
  let words := (pattern.splitOn " ").filter (!·.isEmpty)
  let infixShaped := match words with
    | [a, symbol, b] => holes.contains a.toName && holes.contains b.toName &&
        !symbol.any Char.isAlphanum
    | _ => false
  let some model := model? | do
    if infixShaped then
      if let [_, symbol, _] := words then
        if (← oldSymbol? symbol).isNone then
          throwErrorAt left m!"`{pattern}` introduces the operator `{symbol}`: say how it \
            groups, `{pattern}, grouping as ⋅ does,` naming the operator whose precedence and \
            associativity it has"
    return (patternAtom, none)
  let [a, symbol, b] := words | throwErrorAt left m!"an infix operator is written between its two \
    operands, `v ⊗ w, grouping as {model} does`, not as `{pattern}`"
  unless holes.contains a.toName && holes.contains b.toName do
    throwErrorAt left m!"the operands of `{pattern}` are the definition's variables, as `v ⊗ w` \
      after `Let v ∈ V and w ∈ W`"
  if let some why ← oldSymbol? symbol then throwErrorAt left why
  unless (indexedSymbolBase? symbol).isSome || explicit == [a.toName, b.toName] do
    throwErrorAt left m!"the operands of `{pattern}` are the definition's explicit parameters, \
      both and in order, which are {", ".intercalate (explicit.map toString)}: the operator is \
      notation for its application"
  let some (prec, lhs, rhs) ← groupingAs model
    | throwErrorAt left m!"`{model}` is no infix operator Lean reads here, `a {model} b`: name \
      one whose grouping the operator copies, as `⋅`, `+` or `∘`"
  return (patternAtom, some { left := a.toName, symbol, right := b.toName, model, prec, lhs, rhs })

/-- Refuse a grouping clause in the left side of a defining sentence that does not introduce an
infix operator: only `Define` does. -/
def refuseGrouping (left : Syntax) : CommandElabM Unit := do
  if (left.getAtomVal.splitOn ", grouping").length > 1 then
    throwErrorAt left "an infix operator is introduced by `Define`, `Define v ⊗ w, grouping as \
      ⋅ does, = …` or `… to be the unique …`"

/-- Make the written operands explicit while retaining each checked default proof parameter. -/
def declareOperandAdapter (left : Syntax) (constant : Name) (operands : List Name)
    (fixed : Array Name) : CommandElabM (Name × Array String) := do
  let adapter := constant ++ `infixOperator
  let arguments ← liftTermElabM do
    let info ← getConstInfo constant
    forallTelescope info.type fun xs _ => do
      let written ← xs.filterM fun x => return operands.contains (← x.fvarId!.getUserName).eraseMacroScopes
      unless (← written.toList.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes) == operands do
        throwErrorAt left "the operator writes its operands in declaration order"
      let mut arguments : Array String := #[]
      let mut skippedProof := false
      for x in xs do
        let decl ← x.fvarId!.getDecl
        let name := decl.userName.eraseMacroScopes
        if operands.contains name || (decl.binderInfo.isExplicit && fixed.contains name) then
          if skippedProof then throwErrorAt left "a written operand follows an omitted proof parameter"
          arguments := arguments.push name.toString
        else if decl.binderInfo.isExplicit then
          unless ← isProp decl.type do
            throwErrorAt left "the operator must write every non-proof explicit parameter"
          skippedProof := true
      let rec explicitOperands : Expr → Expr
        | .lam name domain body bi => .lam name domain (explicitOperands body)
            (if operands.contains name.eraseMacroScopes then .default else bi)
        | body => body
      let value := explicitOperands (← mkLambdaFVars xs
        (mkAppN (mkConst constant (info.levelParams.map mkLevelParam)) xs))
      let decl := Declaration.defnDecl {
        name := adapter, levelParams := info.levelParams,
        type := ← inferType value, value, hints := .abbrev, safety := .safe }
      addDecl decl
      enableRealizationsForConst adapter
      setReducibilityStatus adapter .reducible
      if isNoncomputable (← getEnv) constant then modifyEnv (addNoncomputable · adapter)
      else
        try compileDecl decl (logErrors := false)
        catch _ => modifyEnv (addNoncomputable · adapter)
      return (arguments, skippedProof)
  let (arguments, needsProofs) := arguments
  if needsProofs then
    let filled := adapter ++ `filled
    liftTermElabM <| ProofArguments.declareWrapper adapter filled
    return (filled, arguments)
  return (adapter, arguments)

/-- Declare the infix operator `op` for `constant`: notation at the grouping it copies, meaning
`constant` applied to its explicit parameters, which are the operator's operands, in order, and
standing variables the scope supplies; and the symbol, the constant's one spelling. -/
def declareInfix (left : Syntax) (constant : Name) (op : InfixOperator) : CommandElabM Unit := do
  let fixed ← fixedOf constant
  if let some base := indexedSymbolBase? op.symbol then
    let (adapter, arguments) ← declareOperandAdapter left constant [op.left, op.right] fixed
    let kind ← scopeKind
    let scopeWord := if kind == .scoped then "scoped " else ""
    let syntaxText := s!"{scopeWord}syntax:{op.prec} term:{op.lhs} atomic({base.quote} noWs Arta.Definitions.rawUnderscore) term:{op.rhs} : term"
    let macroText := s!"{scopeWord}macro_rules | `(${op.left}:term{op.symbol}${op.right}:term) => `(_root_.{adapter} {" ".intercalate (arguments.toList.map ("$" ++ ·))})"
    for text in [syntaxText, macroText] do
      match Parser.runParserCategory (← getEnv) `command text "<indexed notation>" with
      | .ok cmd => withRef left <| elabCommand cmd
      | .error why => throwErrorAt left "cannot declare the indexed operator: {why}"
    Spelling.addInfixSpelling constant op.symbol kind
    suppressFixed constant fixed
    return
  let some info := (← getEnv).find? constant | return
  let rec explicitOf (type : Expr) (out : Array Name) : Array Name :=
    match type with
    | .forallE n _ body bi =>
      explicitOf body (if bi.isExplicit then out.push n.eraseMacroScopes else out)
    | _ => out
  let explicit := (explicitOf info.type #[]).toList
  let operands := explicit.filter (!fixed.contains ·)
  unless operands == [op.left, op.right] do
    let names := ", ".intercalate (operands.map toString)
    throwErrorAt left m!"the operands of `{op.left} {op.symbol} {op.right}` are \
      `{MessageData.ofConstName constant}`'s explicit parameters, both and in order, which are \
      {names}: the operator is notation for its application"
  let kind ← scopeKind
  let scopeWord := if kind == .scoped then "scoped " else ""
  let arguments := " ".intercalate (explicit.map toString)
  let text := s!"{scopeWord}notation:{op.prec} {op.left}:{op.lhs} {(" " ++ op.symbol ++ " ").quote} \
    {op.right}:{op.rhs} => _root_.{constant} {arguments}"
  match Parser.runParserCategory (← getEnv) `command text "<notation>" with
  | .ok cmd => withRef left <| elabCommand cmd
  | .error why => throwErrorAt left m!"cannot declare the operator {op.symbol}: {why}"
  Spelling.addInfixSpelling constant op.symbol kind
  suppressFixed constant fixed

/-- An existing binary symbol whose second operand depends on the first cannot be
represented by a homogeneous operation class. Declare checked dependent application
notation instead, retaining the existing symbol's precedence and overload resolution. -/
def declareDependentOperator (left : Syntax) (constant : Name) (holes : List Name) :
    CommandElabM Bool := do
  let [a, symbol, b] := (left.getAtomVal.splitOn " ").filter (!·.isEmpty) | return false
  unless holes == [a.toName, b.toName] do return false
  let fixed ← fixedOf constant
  let operatorName := constant ++ `dependentOperator
  let arguments? ← liftTermElabM do
    let info ← getConstInfo constant
    forallTelescope info.type fun xs _ => do
      let some first ← xs.findM? fun x => return (← x.fvarId!.getUserName).eraseMacroScopes == a.toName
        | return none
      let some second ← xs.findM? fun x => return (← x.fvarId!.getUserName).eraseMacroScopes == b.toName
        | return none
      unless (← inferType second).containsFVar first.fvarId! do return none
      let mut arguments : Array String := #[]
      for x in xs do
        let decl ← x.fvarId!.getDecl
        let name := decl.userName.eraseMacroScopes
        if holes.contains name then
          arguments := arguments.push (toString name)
        else if decl.binderInfo.isExplicit then
          unless fixed.contains name do
            throwErrorAt left "the dependent operator must write every explicit parameter"
          arguments := arguments.push (toString name)
      -- A notation variable also substitutes an identically named argument label.
      -- Give the checked adapter explicit operands so `W / U` substitutes only
      -- values, never the `V` in a generated `(V := W)` argument.
      let rec explicitOperands : Expr → Expr
        | .lam name domain body bi => .lam name domain (explicitOperands body)
            (if holes.contains name.eraseMacroScopes then .default else bi)
        | body => body
      let value := explicitOperands (← mkLambdaFVars xs
        (mkAppN (mkConst constant (info.levelParams.map mkLevelParam)) xs))
      let decl := Declaration.defnDecl {
        name := operatorName, levelParams := info.levelParams,
        type := ← inferType value, value, hints := .abbrev, safety := .safe }
      addDecl decl
      enableRealizationsForConst operatorName
      setReducibilityStatus operatorName .reducible
      if isNoncomputable (← getEnv) constant then modifyEnv (addNoncomputable · operatorName)
      else
        try compileDecl decl (logErrors := false)
        catch _ => modifyEnv (addNoncomputable · operatorName)
      return some arguments
  let some arguments := arguments? | return false
  let some (prec, lhs, rhs) ← groupingAs symbol | return false
  let kind ← scopeKind
  let scopeWord := if kind == .scoped then "scoped " else ""
  let text := s!"{scopeWord}notation:{prec} {a}:{lhs} {(" " ++ symbol ++ " ").quote} \
    {b}:{rhs} => _root_.{operatorName} {" ".intercalate arguments.toList}"
  match Parser.runParserCategory (← getEnv) `command text "<dependent notation>" with
  | .ok cmd => withRef left <| elabCommand cmd
  | .error why => throwErrorAt left "cannot declare the dependent operator: {why}"
  Spelling.addInfixSpelling constant symbol kind
  return true

/-- Declare what the left side `left`, of the shape `shape`, writes for `constant`, which has just
been declared: its notation, instance or phrase; then suppress its standing variables. -/
def declareLeftSide (left : Syntax) (constant : Name) (shape : Pattern.Shape) (holes : List Name) :
    CommandElabM Unit := do
  match shape with
  | .application .. => pure ()
  | .phrase .. =>
    let kind ← scopeKind
    withRef left <| liftCoreM <| Phrases.declare constant left.getAtomVal kind
  | .delimited parts => declareNotation left constant parts
  | .owned owner operation =>
    -- The holes as the notation writes them, `w - v` taking `w` first.
    let tokens ← ofExcept (Pattern.tokens (← getEnv) left.getAtomVal)
    let written := (Pattern.parts holes tokens).toList.filterMap fun
      | .hole name => some name
      | .fixed .. => none
    unless ← declareDependentOperator left constant written do
      declareInstance left constant owner operation written
  suppressFixed constant (← fixedOf constant)

/-- The constant a left side of shape `shape` defines: an identifier head's own name, otherwise
the heading's Lean name. -/
def constantOf (h : Theorems.Heading) (left : Syntax) (shape : Pattern.Shape) :
    CommandElabM (Syntax × Name) := do
  let ns ← getCurrNamespace
  match shape with
  | .application head _ => return (declIdAt left head, DeclarationNames.qualify ns head)
  | _ => return (h.declId, DeclarationNames.qualify ns h.name.getId)

/-- Check that an application `head args` writes the explicit parameters, in order. -/
def checkApplication (left : Syntax) (head : Name) (args : Array Name)
    (parameters : Array Preamble.Parameter) : CommandElabM Unit := do
  let explicit := explicitOf parameters
  unless args.toList == explicit do
    let names (xs : List Name) := ", ".intercalate (xs.map toString)
    throwErrorAt left m!"{left.getAtomVal} applies {head} to {names args.toList}, but its \
      explicit parameters are {names explicit}: write each, once, in the preamble's order"

/-- Declare a definition `def declId binders (: type)? := value` under the heading's modifiers. -/
def declareDef (h : Theorems.Heading) (declId : Syntax)
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) (type? : Option Term)
    (value : Term) : CommandElabM Unit := do
  let declId : TSyntax ``Lean.Parser.Command.declId := ⟨declId⟩
  let cmd ← match type? with
    | some type => `(command| def $declId:declId $binders* : $type := $value)
    | none => `(command| def $declId:declId $binders* := $value)
  asNoncomputableSection <| elabCommand (h.declare cmd.raw[1])

/-- Refuse a `Proof` under a definition whose kind has nothing to prove. -/
def refuseProof (h : Theorems.Heading) : CommandElabM Unit := do
  if let some proof := h.proof? then
    throwErrorAt proof[0][0] "this definition has nothing to prove: remove its proof; \
      `Define … to be the unique …` takes `Proof of existence and uniqueness`, and a recursion \
      takes `Proof of termination`"

/-! ## Explicit definitions -/

/-- `Define <left side> = e.` -/
def elabExplicit (h : Theorems.Heading) (parameters : Array Preamble.Parameter)
    (sentence : Syntax) : CommandElabM Unit := do
  refuseProof h
  let value : Term := ⟨sentence[3]⟩
  let holes := holesOf parameters
  let binders ← bindersOf parameters
  let (left, infix?) ← readLeft sentence[1] holes (explicitOf parameters)
  if let some op := infix? then
    declareDef h h.declId binders none value
    return ← declareInfix left (DeclarationNames.qualify (← getCurrNamespace) h.name.getId) op
  let shape ← shapeOf left holes
  if let .phrase .. := shape then
    throwErrorAt left m!"{left.getAtomVal} is a phrase, a proposition: define it with `iff`, \
      `{left.getAtomVal} iff p`"
  refuseDefined left binders
  if let .application head args := shape then checkApplication left head args parameters
  let (declId, constant) ← constantOf h left shape
  declareDef h declId binders none value
  declareLeftSide left constant shape holes

/-! ## Direct definitions by a formula -/

/- Internal term nodes share the constructor selection with local `Define`. They have no
surface spelling: every reader retains the displayed defining equation. -/
run_cmd modifyEnv (addSyntaxNodeKind · `Arta.Definitions.formulaRequirements)
run_cmd modifyEnv (addSyntaxNodeKind · `Arta.Definitions.formulaValue)
run_cmd modifyEnv (addSyntaxNodeKind · `Arta.Definitions.formulaEquation)

def constructionOf (stx : Syntax) : Term.TermElabM FunctionConstruction := do
  let type ← instantiateMVars (← Term.elabType stx[1])
  functionConstruction stx ⟨stx[0]⟩ stx[2] type

@[term_elab formulaRequirements]
def elabFormulaRequirements : Term.TermElab := fun stx _ => do
  (← constructionOf stx).requirements

@[term_elab formulaValue]
def elabFormulaValue : Term.TermElab := fun stx _ => do
  let construction ← constructionOf stx
  let proof? ← if construction.properties.isEmpty then pure none else do
    some <$> Term.elabTermEnsuringType stx[3] (← construction.requirements)
  Term.synthesizeSyntheticMVarsNoPostponing
  construction.finish proof?

/-- Read the defining equation with the declared result type already known. In particular,
the arguments of an identity map acquire their types before its scalar instances are inferred. -/
@[term_elab formulaEquation]
def elabFormulaEquation : Term.TermElab := fun stx _ => do
  let type ← instantiateMVars (← Term.elabType stx[1])
  let function := mkIdent (← mkFreshUserName `definedFunction)
  let (arguments, action) ← formulaParts ⟨stx[0]⟩ stx[2]
  let formula ← `($function $arguments* = $action)
  let spec ← formulaSpec function stx[1] formula
  let value ← Term.elabTermEnsuringType stx[3] type
  Term.synthesizeSyntheticMVarsNoPostponing
  return (mkApp spec (← instantiateMVars value)).headBeta

/-- The theorem a displayed action's property proof establishes. -/
def propertiesName (h : Theorems.Heading) : Name := h.name.getId ++ `properties

/-- Drop the definition's explicit parameters from its formula, leaving the function's own
arguments. The parameters still occur freely in the displayed value. -/
def functionFormula (sentence : Syntax) (parameters : Array Preamble.Parameter) :
    CommandElabM Term := do
  let x : Ident := ⟨sentence[1]⟩
  let explicit := sentence[2].getArgs.map (·.getId)
  unless explicit.toList == explicitOf parameters do
    throwErrorAt sentence[2] "a definition by a formula writes each explicit parameter, once, \
      in the preamble's order"
  let formula := sentence[6]
  let (args, value) ← liftTermElabM <| formulaParts x formula
  unless (args.take explicit.size).map (·.getId) == explicit do
    throwErrorAt formula "the formula first applies the defined name to its explicit parameters, \
      in the preamble's order"
  let arguments := args.extract explicit.size args.size
  if arguments.isEmpty then
    throwErrorAt formula "a definition by a formula gives at least one argument of its function"
  `($x $arguments* = $value)

/-- Construct a value directly from its displayed function and checked property fields. The
proof is an ordinary ArtaReader theorem, lowered and read by all the existing proof readers. -/
def elabFormula (h : Theorems.Heading) (parameters : Array Preamble.Parameter)
    (sentence : Syntax) : CommandElabM Unit := do
  let x : Ident := ⟨sentence[1]⟩
  let constant := DeclarationNames.qualify (← getCurrNamespace) x.getId
  if (← getEnv).contains constant then
    throwErrorAt x "already defined: state this as a theorem"
  let binders ← bindersOf parameters
  let formula ← functionFormula sentence parameters
  let node := #[x.raw, sentence[4], formula.raw]
  let labels ← runTermElabM fun _ => do
    let (labels, refusal?) ← ProofArguments.withRefusal h.body do
      Term.elabBinders binders fun _ => do
        let construction ← constructionOf (mkNode `Arta.Definitions.formulaRequirements node)
        construction.properties.mapM fun property => do
          return (← property.mvarId!.getDecl).userName.eraseMacroScopes.toString.splitOn "_"
    if ← ProofArguments.enabled then
      if let some (ref, why) := refusal? then
        throwErrorAt ref m!"{why}\n\n{ProofArguments.advice}"
    return labels
  let requirements : Term := ⟨mkNode `Arta.Definitions.formulaRequirements node⟩
  let proof : Term ← if labels.isEmpty then do
      refuseProof h
      `(True.intro)
    else do
      let some written := h.proof?
        | throwErrorAt h.word "a definition by a formula needs a proof of its constructor's \
          properties: write `Proof of` followed by their names"
      Theorems.requirePartHeadings h
      let auxName := propertiesName h
      Numbering.addLabelledStatement {
        decl := DeclarationNames.qualify (← getCurrNamespace) auxName, labels, site := .conjunction,
        parameters := parameters.size,
        proofStart := (written.getPos?.getD 0).byteIdx,
        proofStop := (written.getTailPos?.getD 0).byteIdx }
      for words in labels do Numbering.addWordLabel words
      let modifiers := (h.modifiers.setArg 0 mkNullNode).setArg 1 mkNullNode
      let auxDeclId := declIdAt h.name auxName
      let auxHeading := { h with declId := auxDeclId, number? := none, kind := .theorem, modifiers }
      Theorems.declareStatement { heading := auxHeading, parameters, conclusion := requirements }
      `(by apply $(mkIdent (DeclarationNames.qualify (← getCurrNamespace) auxName)):ident <;> assumption)
  let value : Term := ⟨mkNode `Arta.Definitions.formulaValue (node.push proof.raw)⟩
  declareDef h (declIdAt x x.getId) binders (some ⟨sentence[4]⟩) value
  unless (← getEnv).contains constant do return
  suppressFixed constant (← fixedOf constant)
  let head := mkNode `Arta.IdentSlot.fixedName #[x.raw]
  let applied := Syntax.mkApp ⟨head⟩ (sentence[2].getArgs.map (⟨·⟩))
  let spec : Term := ⟨mkNode `Arta.Definitions.formulaEquation (node.push applied)⟩
  let specName := x.getId.appendAfter "_apply"
  elabCommand (← `(command| theorem $(mkIdentFrom x specName):ident $binders* : $spec := by intros; rfl))
  Numbering.addGeneratedEquations constant #[DeclarationNames.qualify (← getCurrNamespace) specName]

/-! ## Property definitions -/

/-- The atoms and identifiers of `stx`, as written. -/
partial def wordsOf (stx : Syntax) : List String :=
  match stx with
  | .atom _ val => [val]
  | .ident _ raw _ _ => [raw.toString]
  | .node _ _ args => args.toList.flatMap wordsOf
  | .missing => []

/-- `<left side> iff p.` A bare `if` is refused: a definition says `iff`. -/
def elabProperty (h : Theorems.Heading) (parameters : Array Preamble.Parameter)
    (sentence : Syntax) : CommandElabM Unit := do
  refuseProof h
  let left := sentence[0]
  refuseGrouping left
  let pluralNote? := sentence[1].getOptional?
  let word := sentence[2]
  if wordsOf word == ["if"] then
    throwErrorAt word "a definition holds exactly when its condition does: write `iff` (or `if \
      and only if`), not the textbook's definitional `if`"
  let value : Term := ⟨sentence[3]⟩
  let holes := holesOf parameters
  let shape ← shapeOf left holes
  -- An identification phrase writes its source and target even though the final map's
  -- type determines them. Keep those holes explicit for the `… via f` relation form;
  -- ordinary property definitions retain their existing inferred argument convention.
  let parameters := match shape with
    | .phrase subject parts =>
      if parts.size ≥ 2 && parts[parts.size - 2]! == .word "via" then
        let written := parts.foldl (init := [subject]) fun names part =>
          match part with
          | .hole name => name :: names
          | .word _ => names
        parameters.map fun p =>
          if p.isVariable && written.contains p.name.getId then { p with kind := .explicit } else p
      else parameters
    | _ => parameters
  let binders ← bindersOf parameters
  refuseDefined left binders
  if let .application head args := shape then checkApplication left head args parameters
  let (declId, constant) ← constantOf h left shape
  declareDef h declId binders (some (← `(Prop))) value
  let noun? ← nounFor left constant shape pluralNote?
  modifyEnv (Identification.propertyDefinitions.tag · constant)
  declareLeftSide left constant shape holes
  declareNoun noun?

/-! ## Definitions characterised by a property -/

/-- `stx` with every identifier named `old` renamed `new`. -/
partial def renameIdent (old new : Name) (stx : Syntax) : Syntax :=
  match stx with
  | .ident info _ name _ =>
    if name == old then mkIdentFrom (.ident info default name []) new else stx
  | .node info kind args => .node info kind (args.map (renameIdent old new))
  | _ => stx

/-- The proposition of `Define f x to be the unique y … such that p`: that exactly one value
satisfies it, `∃ y, A y ∧ ∀ y', A y' → y' = y`, where `A y` is `p` for `y : τ` or `y` in a type
`T`, and `y ∈ S ∧ p` for `y` in a set `S`, read as a statement's binding is. It is Mathlib's
`∃! y, A y` unfolded, which ArtaReader, depending on Lean's core alone, states itself. -/
def uniqueProposition (binding : Syntax) (condition : Term)
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) : CommandElabM Term := do
  let (names, stated?) := Preamble.bindingParts binding
  let #[y] := names
    | throwErrorAt binding "a definition characterises one value: write one name here"
  let other := mkIdent (y.getId.appendAfter "'")
  let condition' : Term := ⟨renameIdent y.getId other.getId condition⟩
  let typed (type : Term) : CommandElabM Term :=
    `(∃ $y:ident : $type, $condition ∧ ∀ $other:ident : $type, $condition' → $other = $y)
  match stated? with
  | none => `(∃ $y:ident, $condition ∧ ∀ $other:ident, $condition' → $other = $y)
  | some stated =>
    if stated.getKind == ``Preamble.typeBinding then typed ⟨stated[1]⟩
    else
      match Preamble.boundedBy? stated[0] with
      | some ("∈", set) =>
        let isType ← runTermElabM fun _ =>
          Term.elabBinders binders fun _ => Preamble.isType set
        if isType then typed set
        else `(∃ $y:ident, ($y ∈ $set ∧ $condition) ∧
          ∀ $other:ident, ($other ∈ $set ∧ $condition') → $other = $y)
      | _ => throwErrorAt stated "a definition characterises a value of a type, `y : T` or \
          `y ∈ T`, or of a set, `y ∈ S`"

/-- Declare the constant a definition characterised by a property defines, from the auxiliary
theorem `aux`, `∀ xs, ∃ y, A y ∧ ∀ y', A y' → y' = y`: `constant xs = Classical.choose …`, with
`constant_spec : ∀ xs, A (constant xs)` and `constant_unique : ∀ xs y', A y' → y' = constant xs`,
registered as its equations (`Numbering.addGeneratedEquations`). -/
def declareChosen (h : Theorems.Heading) (aux constant : Name) : CommandElabM Unit := do
  let specName := constant.appendAfter "_spec"
  let uniqueName := constant.appendAfter "_unique"
  liftTermElabM do
    let info ← getConstInfo aux
    let levels := info.levelParams.map mkLevelParam
    forallTelescope info.type fun xs body => do
      let body ← whnfR body
      let malformed : MetaM Unit :=
        throwError "the auxiliary theorem {aux} does not state that exactly one value satisfies \
          the property"
      unless body.isAppOfArity ``Exists 2 do malformed
      let .lam n t inner bi := body.appArg! | malformed; return
      unless inner.isAppOfArity ``And 2 do malformed
      let property := Expr.lam n t inner.appFn!.appArg! bi
      let uniqueness := Expr.lam n t inner.appArg! bi
      let auxProof := mkAppN (mkConst aux levels) xs
      let chosen ← mkAppM ``Classical.choose #[auxProof]
      let type ← mkForallFVars xs (← inferType chosen)
      let value ← mkLambdaFVars xs chosen
      let height := getMaxHeight (← getEnv) value + 1
      addDecl <| .defnDecl
        { name := constant, levelParams := info.levelParams, type := type, value := value,
          hints := .regular height, safety := .safe }
      enableRealizationsForConst constant
      modifyEnv (addNoncomputable · constant)
      let applied := mkAppN (mkConst constant levels) xs
      let both ← mkAppM ``Classical.choose_spec #[auxProof]
      let specType ← mkForallFVars xs (property.beta #[applied]).headBeta
      let specValue ← mkLambdaFVars xs (← mkAppM ``And.left #[both])
      addDecl <| .thmDecl
        { name := specName, levelParams := info.levelParams, type := specType, value := specValue }
      let uniqueType ← mkForallFVars xs (uniqueness.beta #[applied]).headBeta
      let uniqueValue ← mkLambdaFVars xs (← mkAppM ``And.right #[both])
      addDecl <| .thmDecl
        { name := uniqueName, levelParams := info.levelParams, type := uniqueType,
          value := uniqueValue }
  Numbering.addGeneratedEquations constant #[specName, uniqueName]
  describe h constant

/-- The name of the auxiliary theorem that there is exactly one value, `name.exists_unique` for
the heading's Lean name: the theorem the `Proof` proves, which the lowering names. -/
def existsUniqueName (h : Theorems.Heading) : Name :=
  h.name.getId ++ `exists_unique

/-- `Define <left side> to be the unique y ∈ T such that p.`, then a `Proof` that there is exactly
one: the proof is the auxiliary theorem `existsUniqueName`, a statement with the preamble's
parameters, and the constant is the value it chooses (`declareChosen`). -/
def elabUnique (h : Theorems.Heading) (parameters : Array Preamble.Parameter)
    (sentence : Syntax) : CommandElabM Unit := do
  let binding := sentence[2][4]
  let condition : Term := ⟨sentence[3]⟩
  let holes := holesOf parameters
  let binders ← bindersOf parameters
  let (left, infix?) ← readLeft sentence[1] holes (explicitOf parameters)
  let shape? ← if infix?.isSome then pure none else some <$> shapeOf left holes
  if let some shape := shape? then
    if let .phrase .. := shape then
      throwErrorAt left m!"{left.getAtomVal} is a phrase, a proposition, not a value: define it \
        with `iff`"
    refuseDefined left binders
    if let .application head args := shape then checkApplication left head args parameters
  if h.proof?.isNone then
    throwErrorAt h.word m!"a definition by a unique value needs its proof that there is exactly \
      one: write `Proof of existence and uniqueness` on the line after the definition, then the proof"
  let constant ← match shape? with
    | some shape => pure (← constantOf h left shape).2
    | none => pure (DeclarationNames.qualify (← getCurrNamespace) h.name.getId)
  let conclusion ← uniqueProposition binding condition binders
  Theorems.requirePartHeadings h
  let auxName := existsUniqueName h
  let auxDeclId := mkNode ``Lean.Parser.Command.declId #[mkIdentFrom h.name auxName, mkNullNode]
  -- The auxiliary theorem is a statement under the heading: its parameters are the preamble's,
  -- its proof the `Proof` block. It has neither the heading's documentation nor its number.
  let modifiers := (h.modifiers.setArg 0 mkNullNode).setArg 1 mkNullNode
  let auxHeading := { h with declId := auxDeclId, number? := none, kind := .theorem, modifiers }
  Theorems.refuseProofsInStatement auxHeading parameters conclusion
  Theorems.declareStatement { heading := auxHeading, parameters, conclusion }
  let aux := DeclarationNames.qualify (← getCurrNamespace) auxName
  unless (← getEnv).contains aux do return
  declareChosen h aux constant
  match shape?, infix? with
  | some shape, _ => declareLeftSide left constant shape holes
  | none, some op => declareInfix left constant op
  | none, none => pure ()

/-! ## Recursion by equations -/

/-- One equation of a recursion: the function it defines, its argument patterns, and its value. -/
structure Equation where
  function : Ident
  patterns : Array Term
  value : Term
  /-- The pattern variables, the names the patterns bind. -/
  variables : Array Ident := #[]
  deriving Inhabited

/-- The identifiers of `stx` that name nothing here: a pattern's variables. -/
partial def unboundIdents (stx : Syntax) : TermElabM (Array Ident) := do
  match stx with
  | .ident _ _ name _ =>
    if !name.isAtomic then return #[]
    if ((← getLCtx).findFromUserName? name).isSome then return #[]
    if !(← resolveGlobalName name).isEmpty then return #[]
    return #[⟨stx⟩]
  | .node _ _ args =>
    let found ← args.mapM unboundIdents
    return found.foldl (init := #[]) fun out ids =>
      ids.foldl (init := out) fun out id =>
        if out.any (·.getId == id.getId) then out else out.push id
  | _ => return #[]

/-- Read `stx` as an equation `f p₁ … pₖ = e` of one of `functions`. -/
def equationOf (functions : Array Ident) (stx : Syntax) : CommandElabM Equation := do
  let explain := m!"an equation of the recursion is `f p₁ … pₖ = e`, where f is one of the \
    functions it defines, {", ".intercalate (functions.toList.map (toString ·.getId))}, and \
    p₁ … pₖ are patterns"
  unless stx.getKind == ``«term_=_» do throwErrorAt stx explain
  let lhs := stx[0]
  unless lhs.getKind == ``Lean.Parser.Term.app && lhs[0].isIdent do throwErrorAt lhs explain
  let some function := functions.find? (·.getId == lhs[0].getId) | throwErrorAt lhs[0] explain
  return { function, patterns := lhs[1].getArgs.map (⟨·⟩), value := ⟨stx[2]⟩ }

/-- The type of each function of a recursion, inferred as a reader infers it from the equations:
the equations, their pattern variables bound, are elaborated as one proposition about the functions,
each of a type with as many arrows as it has arguments, and the types solved for read off. -/
def inferredTypes (functions : Array Ident) (arities : Array Nat) (equations : Array Equation)
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :
    CommandElabM (Array Term) := runTermElabM fun _ => do
  -- The probe's scope too leaves no information: a preamble variable that only types the
  -- equations, which the probe's patterns bind anew, would be a binder no one references.
  withEnableInfoTree false <| Term.elabBinders binders fun _ => do
    let mut stated : Array Term := #[]
    for e in equations do
      let equation ← `($(Syntax.mkApp e.function e.patterns) = $e.value)
      stated := stated.push (← if e.variables.isEmpty then pure equation
        else `(∀ $(e.variables)*, $equation))
    let mut proposition ← `(True)
    for e in stated.reverse do proposition ← `($e ∧ $proposition)
    let mut probe := proposition
    for (f, arity) in (functions.zip arities).reverse do
      let mut type ← `(_)
      for _ in [0:arity] do type ← `(_ → $type)
      probe ← `(fun ($f : $type) => $probe)
    -- The probe is elaborated only to read the types, and forgotten, its information too.
    let saved ← saveState
    try
      let e ← Term.withoutErrToSorry do
        let e ← Term.elabTerm probe none
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      lambdaBoundedTelescope e functions.size fun fs _ => fs.mapM fun f => do
        let type ← instantiateMVars (← inferType f)
        if type.hasMVar then
          throwErrorAt (functions[fs.idxOf f]!) m!"cannot tell the type of \
            {(← f.fvarId!.getUserName)} from its equations: {type}"
        PrettyPrinter.delab type
    finally saved.restore (restoreInfo := true)

/-- `Define U and V by U 0 = L and V 0 = 0, U (ℓ + 1) = … and V (ℓ + 1) = ….`: the functions, each
defined by its equations as pattern-matching alternatives, mutually where there are several. The
preamble's variables are fixed throughout, as standing variables are. Lean's equation lemmas are
the equations; if the heading's Lean name is none of the functions, it names their conjunction,
the label that cites the group. A `Proof` discharges termination where it is not evident. -/
def elabRecursion (h : Theorems.Heading) (parameters : Array Preamble.Parameter)
    (sentence : Syntax) : CommandElabM Unit := do
  let functions : Array Ident := sentence[1].getSepArgs.map fun name => ⟨name[0]⟩
  for f in functions do
    let resolved ← try some <$> liftCoreM (realizeGlobalConstNoOverload f) catch _ => pure none
    if let some constant := resolved then
      throwErrorAt f m!"already defined: `{f.getId}` is `{MessageData.ofConstName constant}`; \
        state its equations as a theorem, or choose another name"
  let binders ← bindersOf parameters
  let mut equations ← sentence[3].getSepArgs.mapM (equationOf functions)
  -- The pattern variables, which name nothing in the preamble's scope. The scope is elaborated
  -- only to look names up, so it leaves no information: a preamble variable the equations do not
  -- fix would otherwise be a binder no one references.
  equations ← runTermElabM fun _ => withEnableInfoTree false <| Term.elabBinders binders fun _ =>
    equations.mapM fun e => do
      let variables ← e.patterns.foldlM (init := #[]) fun out p => do
        let found ← unboundIdents p
        return found.foldl (init := out) fun out id =>
          if out.any (·.getId == id.getId) then out else out.push id
      return { e with variables }
  let mut arities : Array Nat := #[]
  for f in functions do
    let own := equations.filter (·.function.getId == f.getId)
    let some first := own[0]? | throwErrorAt f m!"no equation defines {f.getId}"
    for e in own do
      unless e.patterns.size == first.patterns.size do
        throwErrorAt e.function m!"{f.getId} is applied to {first.patterns.size} arguments in its \
          first equation and to {e.patterns.size} here"
    arities := arities.push first.patterns.size
  let types ← inferredTypes functions arities equations binders
  let ns ← getCurrNamespace
  let labelled := functions.any (·.getId == h.name.getId)
  Theorems.requirePartHeadings h
  if let some proof := h.proof? then ProofParts.declareWhole proof "termination"
  let decreasing? ← h.proof?.mapM fun proof =>
    `(Lean.Parser.Termination.suffix| decreasing_by $(⟨proof[0][1]⟩))
  let mut defs : Array Syntax := #[]
  for f in functions, type in types do
    let alternatives ← (equations.filter (·.function.getId == f.getId)).mapM fun e =>
      `(Lean.Parser.Term.matchAltExpr| | $(e.patterns),* => $(e.value))
    let cmd ← match decreasing? with
      | some suffix => `(command| def $f:ident : $type $alternatives:matchAlt* $suffix:suffix)
      | none => `(command| def $f:ident : $type $alternatives:matchAlt*)
    -- The heading's documentation and number go on the function it names, if it names one.
    defs := defs.push (if f.getId == h.name.getId then h.declare cmd.raw[1] else cmd.raw)
  let block ← if defs.size == 1 then pure defs[0]! else
    pure (← `(command| mutual $(defs.map (⟨·⟩))* end)).raw
  -- The preamble's variables are fixed in the equations, as section variables are; a variable
  -- that only types them, as `z` of `Let z ∈ ℂ.` before `Define Re by Re z = z.re`, whose
  -- pattern `z` each equation binds anew, is none, since no equation would use it.
  let mentions (stx : Syntax) (x : Name) : Bool :=
    (stx.find? fun t => t.isIdent && t.getId == x).isSome
  let used (x : Name) : Bool :=
    equations.any (fun e => mentions e.value x && !e.patterns.any (mentions ·.raw x)) ||
      types.any (mentions ·.raw x) ||
      parameters.any fun q => q.name.getId != x && mentions q.type x
  let fixed := parameters.filter fun p => !p.isVariable || used p.name.getId
  let fixedBinders ← bindersOf fixed
  let errorsBefore := (← get).messages.toList.filter (·.severity == .error) |>.length
  if fixed.isEmpty then asNoncomputableSection <| elabCommand block
  else
    elabCommand (← `(command| section))
    try
      elabCommand (← `(command| variable $fixedBinders*))
      asNoncomputableSection <| elabCommand block
    finally elabCommand (← `(command| end))
  let errors := (← get).messages.toList.filter (·.severity == .error)
  if errors.length > errorsBefore then
    let termination ← errors.anyM fun m =>
      return (← m.data.toString).startsWith "fail to show termination"
    if termination && h.proof?.isNone then
      logErrorAt sentence m!"the recursion's termination is not evident, so it is an obligation: \
        write `Proof of termination` on the line after the definition and prove that each recursive call \
        decreases; its goal is that decrease"
    return
  let constants := functions.map (DeclarationNames.qualify ns ·.getId)
  unless constants.all (← getEnv).contains do return
  if let some proof := h.proof? then
    unless ProofParts.hasTerminationObligation (← getEnv) constants do
      throwErrorAt proof "this definition has nothing to prove: its equations are not recursive"
  unless labelled do declareGroup h constants
  for constant in constants do suppressFixed constant (← fixedOf constant)
where
  /-- Name the conjunction of the functions' equations with the heading's Lean name: the label
  that cites the group, `simp [comparison_sequences]`, numbered with the heading's number. -/
  declareGroup (h : Theorems.Heading) (constants : Array Name) : CommandElabM Unit := do
    let label := DeclarationNames.qualify (← getCurrNamespace) h.name.getId
    liftTermElabM do
      let mut equations : Array Name := #[]
      for constant in constants do
        let own ← match ← getEqnsFor? constant with
          | some own => pure own
          | none => pure ((← getUnfoldEqnFor? constant).toArray)
        equations := equations ++ own
      let env ← getEnv
      let levelsOf (equation : Name) : List Name :=
        ((env.find? equation).map (·.levelParams)).getD []
      let levelParams := equations.foldl (init := ([] : List Name)) fun names equation =>
        names ++ (levelsOf equation).filter (!names.contains ·)
      let proofs := equations.map fun equation =>
        mkConst equation ((levelsOf equation).map mkLevelParam)
      let some last := proofs.back? | throwError "the recursion has no equations"
      let mut proof := last
      for p in proofs.pop.reverse do proof ← mkAppM ``And.intro #[p, proof]
      let type ← instantiateMVars (← inferType proof)
      addDecl <| .thmDecl
        { name := label, levelParams := levelParams, type := type, value := proof }
    describe h label

/-! ## Inductive definitions -/

/-- A clause's formula, as written: `if p, then q`, a rule with a premise, or `q`. -/
def ifClause : Parser :=
  leading_parser "if " >> termParser >> ", " >> "then " >> termParser

/-- A clause's formula: `if p, then q` or `q`. -/
def clauseFormula : Parser :=
  ifClause <|> termParser

/-- `stx` with each phrase meaning `constant` written as the application of `name` to the
phrase's subject and holes. Inside the inductive declaration, the predicate being declared is a
local named `name`; the phrase's own expansion names the constant, which does not exist yet. -/
partial def unfoldPhrases (constant name : Name) (stx : Syntax) : Syntax :=
  match stx with
  | .node info kind args =>
    let args := args.map (unfoldPhrases constant name)
    if kind == ``Phrases.phrase && args[1]!.getKind == constant &&
        !Phrases.isMisplaced args[2]! && (Phrases.ambiguityMessage? args[2]!).isNone then
      let holes := (#[args[0]!] ++ args[3]!.getArgs.filter (!·.isAtom)).map (⟨·⟩)
      match Pattern.namedArguments (args[1]!.getArgs.map Syntax.getKind) holes with
      | some arguments =>
        -- An application binds more tightly than a phrase, so it stands wherever the phrase did.
        let application := Syntax.mkApp (mkIdentFrom (.node info kind args) name) arguments
        -- A negative reading binds by name as a positive one does.
        if Phrases.isNegated args[2]! then Syntax.mkApp (mkCIdentFrom stx ``Not) #[⟨application⟩]
        else application
      | none => Pattern.lostArguments (.node info kind args) "an inductive clause's phrase"
    else .node info kind args
  | _ => stx

/- An internal node with no surface spelling: a phrase whose fixed words name standing variables
(`guardStandingWords`). -/
run_cmd modifyEnv (addSyntaxNodeKind · `Arta.Definitions.standingWords)

/-- `stx` with each phrase meaning `constant` that writes a word of `standing`, the standing
variables its pattern fixes as words, wrapped in a check of those words (`elabStandingWords`).
The inductive predicate takes the standing variables as fixed parameters, so its phrase's `V` is
always the standing `V`; a clause binding a `V` of its own around the phrase would be checked
about the standing one while its text, as a reader reads it, is about its own. -/
partial def guardStandingWords (constant : Name) (standing : Array Name) (stx : Syntax) : Syntax :=
  match stx with
  | .node info kind args =>
    let node := Syntax.node info kind (args.map (guardStandingWords constant standing))
    if kind == ``Phrases.phrase && args[1]!.getKind == constant then
      let words := args[3]!.getArgs.filter fun part =>
        part.isAtom && standing.contains part.getAtomVal.toName
      if words.isEmpty then node
      else .node .none `Arta.Definitions.standingWords #[mkNullNode words, node]
    else node
  | _ => stx

/-- A phrase whose fixed words name standing variables (`guardStandingWords`) is refused where
the clause binds a variable of the same name around it, naming both; otherwise it is the phrase. -/
@[term_elab standingWords] def elabStandingWords : Term.TermElab := fun stx expected? => do
  for word in stx[0].getArgs do
    let name := word.getAtomVal.toName
    let some standing ← (← read).sectionFVars.valuesArray.findM? fun x =>
        return x.isFVar && (← x.fvarId!.getUserName) == name
      | continue
    let some bound := (← getLCtx).findFromUserName? name | continue
    if bound.toExpr != standing then
      throwErrorAt word m!"`{name}` in this phrase is the standing variable `{name}`, which the \
        definition is about, but this clause binds its own `{name} : {bound.type}` around the \
        phrase, so that the text's `{name}` would be the clause's while the checked one is the \
        standing variable: rename the clause's `{name}`"
  Term.elabTerm stx[1] expected?

/-- The rule a clause states: `p → q` for `if p, then q`, else `q`. -/
def ruleOf (formula : Syntax) : CommandElabM Term :=
  if formula.getKind == ``ifClause then `($(⟨formula[1]⟩) → $(⟨formula[4]⟩))
  else pure ⟨formula⟩

/-- The binders of an inductive definition's indices, `n ∈ ℕ` or `n : ℕ`: each in a type. -/
def indexBinders (bindings : Array Syntax) :
    CommandElabM (Array (Ident × Term)) := do
  let mut out := #[]
  for binding in bindings do
    let (names, stated?) := Preamble.bindingParts binding
    let type : Term ← match stated? with
      | some stated =>
        if stated.getKind == ``Preamble.typeBinding then pure ⟨stated[1]⟩
        else match Preamble.boundedBy? stated[0] with
          | some ("∈", type) => pure type
          | _ => throwErrorAt stated "what the smallest set is a set of is a type: write \
              `n ∈ T` or `n : T`"
      | none => throwErrorAt binding "say what the smallest set is a set of: `n ∈ T` or `n : T`"
    for name in names do out := out.push (name, type)
  return out

/-- `The n ∈ ℕ such that <left side> form the smallest set such that (base) …; (step) if …, then
….`: an inductive predicate whose rules are the clauses, named by their labels, so that `Case
base` names a rule. The clauses use the phrase the left side declares, so they are read once the
phrase is known, in this elaboration; the names a clause leaves unbound are its rule's implicit
parameters. -/
def elabInductive (h : Theorems.Heading) (parameters : Array Preamble.Parameter)
    (sentence : Syntax) : CommandElabM Unit := do
  refuseProof h
  let indices ← indexBinders sentence[1][0].getSepArgs
  let left := sentence[4]
  refuseGrouping left
  let holes := holesOf parameters ++ indices.toList.map (·.1.getId)
  let shape ← shapeOf left holes
  let binders ← bindersOf parameters
  let indexBinders ← indices.mapM fun (x, type) =>
    `(Lean.Parser.Term.bracketedBinderF| ($x : $type))
  refuseDefined left (binders ++ indexBinders)
  let (declId, constant) ← constantOf h left shape
  -- The clauses are read with the phrase the definition declares, which they use.
  let env ← getEnv
  let reading ← match shape with
    | .phrase subject parts =>
      let phrase : Phrases.Phrase := { constant, subject, parts }
      pure <| Phrases.addFirstWords (Phrases.phraseExtension.addLocalEntry env phrase) phrase
    | .application .. => pure env
    | _ => throwErrorAt left m!"an inductive definition defines a phrase, `n is greedy`, or a \
        name applied to its holes, `G n`; {left.getAtomVal} is neither"
  -- The phrase's words naming standing variables, which a clause must not bind around it.
  let variables ← runTermElabM fun xs => xs.mapM (·.fvarId!.getUserName)
  let standing := match shape with
    | .phrase _ parts => parts.filterMap fun
      | .word w => if variables.contains w.toName then some w.toName else none
      | .hole _ => none
    | _ => #[]
  let mut constructors : Array Ident := #[]
  let mut rules : Array Term := #[]
  for clause in labelledItems sentence[12] do
    let label := clause[0]
    constructors := constructors.push (mkIdentFrom label[1] (itemLabelName label))
    let (start, stop) ← rangeOf clause[1]
    let formula ← parseSource reading clauseFormula start stop
    let guarded := if standing.isEmpty then formula
      else guardStandingWords constant standing formula
    rules := rules.push (← ruleOf (unfoldPhrases constant h.name.getId guarded))
  -- The indices are named, as the phrase's holes are the predicate's explicit arguments.
  let mut type ← `(Prop)
  for (x, index) in indices.reverse do type ← `(∀ ($x : $index), $type)
  let declId : TSyntax ``Lean.Parser.Command.declId := ⟨declId⟩
  let cmd ← `(command| inductive $declId:declId $binders* : $type where
    $[| $constructors:ident : $rules]*)
  -- A clause's unbound names, `m` in `if m is greedy, then …`, are its rule's parameters.
  let declared := h.declare cmd.raw[1]
  -- The index names are not used in the type, which only names them.
  elabCommand (← `(command| set_option autoImplicit true in
    set_option relaxedAutoImplicit true in set_option linter.unusedVariables false in
    $(⟨declared⟩)))
  unless (← getEnv).contains constant do return
  let noun? ← nounFor left constant shape sentence[5].getOptional?
  declareLeftSide left constant shape holes
  declareNoun noun?

/-- A definition by a unique value lowers to its auxiliary theorem, the one declaration of the
heading that carries a ArtaReader proof (`Theorems.lower`). -/
@[heading_lowering definition]
def lowerDefinition : Theorems.HeadingLowering := fun h =>
  let name? := if h.body[1].getKind == ``uniqueSentence then some (existsUniqueName h)
    else if h.body[1].getKind == ``formulaSentence then some (propertiesName h)
    else none
  match name?, h.proof? with
  | some name, some proof =>
    #[{ name := mkIdentFrom h.name name, value := proof, block? := some proof[0][1],
        role := .auxiliary }]
  | _, _ => #[]

/-! ## Elaborating a definition -/

/-- Elaborate a definition's heading: decide its preamble's parameters, then its defining
sentence by its kind. -/
@[heading_elab definition]
def elabDefinition : Theorems.HeadingElab := fun h => do
  let items ← Theorems.preambleItems h.body
  liftTermElabM <| Preamble.refuseNoted items "a definition"
  -- With the instances its structures determine (`Scalars V F`), so that its explicit arguments
  -- determine every variable it is about (`Standing.withDeterminedParameters`).
  let parameters ← runTermElabM fun _ => do
    Standing.withDeterminedParameters (← Preamble.decide items)
  let sentence := h.body[1]
  match sentence.getKind with
  | ``explicitSentence => elabExplicit h parameters sentence
  | ``formulaSentence => elabFormula h parameters sentence
  | ``propertySentence => elabProperty h parameters sentence
  | ``uniqueSentence => elabUnique h parameters sentence
  | ``recursionSentence => elabRecursion h parameters sentence
  | ``inductiveSentence => elabInductive h parameters sentence
  | kind => throwErrorAt sentence m!"no elaborator for the defining sentence {kind}"

end Arta.Definitions
